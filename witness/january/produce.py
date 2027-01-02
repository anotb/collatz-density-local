"""Rebuild the January input rows offline, using one C worker at a time."""
from pathlib import Path
from tempfile import TemporaryDirectory
from contextlib import contextmanager
import argparse
import hashlib
import io
import os
import shutil
import subprocess
import sys
import time
import zlib

HERE = Path(__file__).resolve().parent
TABLES = HERE.parents[1] / ".lake/build/tables"
sys.path.insert(0, str(HERE))
import parameters as params

MANIFEST = "fbfef20fe92231adab097e979f3807b834cc3d202ecdd85f954e4e9a2685d4a5"
RESIDUAL = "ff43f8000b931eb2d575ff04a17953c25b78167377eb23d95900e102db74013b"
COLD = [(1, 0), (1, 1), (2, 0), (3, 0), (3, 1)]
PLANES = {"tide": 13, "scale": 12, **{k: 14 for k in params.RANK}}
PAGES = [f"SeedRise/pages/c{i:04d}.dat" for i in range(243) if i % 3]
JOBS = [("Tide17", k, (s,), 16 if k == 1 else 13) for k, s in COLD]
JOBS += [(g, k, (0, 1), d) for g, d in [("Twin", 16), ("TwinQuad", 13)] for k in (0, 1)]
PAGE_BYTES = 81*6562*3


def tape(group, k, s, t):
    return f"{group}/p{k}s{s}t{t:02d}.bin"


def inventory():
    sizes = {p: PAGE_BYTES for p in PAGES}
    for k, s in COLD:
        sizes[f"FanVector/Tide10k{k}s{s}.bin"] = 163*729*5
    for name, d in PLANES.items():
        sizes[f"Plane/{name}.bin"] = 8*3**(d-1)
    for group, k, signs, d in JOBS:
        for t in range(1, 72):
            for s in signs:
                sizes[tape(group, k, s, t)] = 8*3**(d-2)
    raw = (HERE/"SHA256SUMS").read_bytes()
    if hashlib.sha256(raw).hexdigest() != MANIFEST:
        raise ValueError("unexpected January input manifest")
    digests = {name: h for h, name in (line.split() for line in raw.decode("ascii").splitlines())}
    if digests.keys() != sizes.keys() or len(sizes) != 1096:
        raise ValueError("incomplete January input list")
    return sizes, digests


SIZES, SHA = inventory()


def guard(extra=0):
    """Optionally preserve headroom between passes. The limit is in MiB."""
    if not RESERVE:
        return
    for attempt in range(181):
        if os.name == "nt":
            import ctypes
            v = (ctypes.c_ulonglong * 8)()
            v[0] = 64
            if not ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(v)):
                raise OSError("cannot read memory status")
            avail = min(v[2], v[4]) >> 20
        elif sys.platform.startswith("linux"):
            info = Path("/proc/meminfo").read_text(encoding="ascii")
            avail = next(int(r.split()[1])//1024 for r in info.splitlines()
                         if r.startswith("MemAvailable:"))
        else:
            raise ValueError("--reserve-mib supports Windows and Linux")
        if avail >= RESERVE+extra:
            return
        if not attempt:
            print("waiting for memory headroom", flush=True)
        time.sleep(3)
    raise MemoryError("insufficient memory headroom")


def executable(stage, program):
    exe = stage/(program+(".exe" if os.name == "nt" else ""))
    src = HERE/(program+".c")
    if os.name == "nt":
        cmd = ["cl", "/nologo", "/O2", "/fp:strict", "/D_CRT_SECURE_NO_WARNINGS",
               "/Fe:"+str(exe), "/Fo:"+str(stage/(program+".obj")), str(src)]
    else:
        cmd = ["cc", "-O3", "-std=c11", "-ffp-contract=off", str(src), "-lm", "-o", str(exe)]
    subprocess.run(cmd, cwd=stage, check=True)
    return exe


@contextmanager
def worker(exe, init, memory):
    guard(memory)
    flags = subprocess.BELOW_NORMAL_PRIORITY_CLASS if os.name == "nt" else 0
    with subprocess.Popen([exe], cwd=exe.parent, stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE, creationflags=flags) as p:
        try:
            p.stdin.write(init)
            p.stdin.flush()
            yield p
            if p.stdout.read(1) or p.wait() != 0:
                raise RuntimeError("unexpected output or exit from "+exe.name)
        except BaseException:
            if p.poll() is None:
                p.terminate()
            raise


def step(p):
    if p.stdout.read(1) != b".":
        raise RuntimeError("missing worker checkpoint")
    guard()
    p.stdin.write(b"+")
    p.stdin.flush()


def existing(name):
    path = TABLES/name
    if path.is_symlink() or (path.exists() and not path.is_file()):
        raise ValueError("unexpected file type at "+name)
    if not path.exists():
        return False
    guard()
    with path.open("rb") as stream:
        if path.stat().st_size != SIZES[name] or hashlib.file_digest(stream, "sha256").hexdigest() != SHA[name]:
            raise ValueError("existing file disagrees with the manifest at "+name)
    return True


def receive(stage, name, source, pending):
    """Consume exactly one packet, verify and publish it only on success."""
    path = stage/"packet.tmp"
    h = hashlib.sha256()
    left = SIZES[name]
    with path.open("xb") as out:
        while left:
            chunk = source.read(min(left, 1 << 20))
            if not chunk:
                raise RuntimeError("short packet at "+name)
            h.update(chunk)
            if name in pending:
                out.write(chunk)
            left -= len(chunk)
    if h.hexdigest() != SHA[name]:
        raise RuntimeError("computation mismatch at "+name)
    if name not in pending:
        path.unlink()
        return
    dest = TABLES/name
    dest.parent.mkdir(parents=True, exist_ok=True)
    if dest.exists() or dest.is_symlink():
        raise ValueError("output changed during computation at "+name)
    path.rename(dest)
    pending.remove(name)


def coefficients(stage, pending):
    if pending.isdisjoint(PAGES):
        return
    print("Reconstructing the rounded coefficient pages", flush=True)
    raw = (HERE/"seed.xor.z").read_bytes()
    if hashlib.sha256(raw).hexdigest() != RESIDUAL:
        raise ValueError("unexpected coefficient residual")
    z = zlib.decompressobj()
    with worker(executable(stage, "profile"), b"", 410) as p:
        for _ in range(45):
            step(p)
        for name in PAGES:
            guess = p.stdout.read(PAGE_BYTES)
            delta = z.decompress(raw, PAGE_BYTES)
            raw = z.unconsumed_tail
            if len(guess) != PAGE_BYTES or len(delta) != PAGE_BYTES:
                raise RuntimeError("incomplete coefficient page at "+name)
            corrected = int.from_bytes(guess, "little") ^ int.from_bytes(delta, "little")
            receive(stage, name, io.BytesIO(corrected.to_bytes(PAGE_BYTES, "little")), pending)
    if raw or not z.eof or z.unused_data or z.flush():
        raise ValueError("unexpected residual length")


def small(stage, pending):
    for k, s in COLD:
        name = f"FanVector/Tide10k{k}s{s}.bin"
        if name in pending:
            guard(25)
            receive(stage, name, io.BytesIO(params.vector(k, s)), pending)
    exe = None
    for kind in PLANES:
        name = f"Plane/{kind}.bin"
        if name in pending:
            print("Reconstructing", name, flush=True)
            exe = exe or executable(stage, "planes")
            with worker(exe, params.plane_input(kind), 80) as p:
                step(p)
                receive(stage, name, p.stdout, pending)


def recurrences(stage, pending):
    exe = None
    for group, k, signs, d in JOBS:
        last = max((t for t in range(1, 72) for s in signs
                    if tape(group, k, s, t) in pending), default=0)
        if not last:
            continue
        print("Reconstructing", group, "k", k, "signs", signs, "through", last, flush=True)
        exe = exe or executable(stage, "tapes")
        init = params.tape_input(group, k, signs, 3**d, last)
        with worker(exe, init, 50+8*len(signs)*3**d//(1 << 20)) as p:
            for t in range(1, last+1):
                step(p)
                for s in signs:
                    receive(stage, tape(group, k, s, t), p.stdout, pending)


def prepare(check_only):
    guard(100)
    pending = {key for key in SIZES if not existing(key)}
    if pending and check_only:
        raise FileNotFoundError(f"{len(pending)} missing January inputs, including {min(pending)}")
    if pending:
        TABLES.mkdir(parents=True, exist_ok=True)
        if shutil.disk_usage(TABLES).free < sum(SIZES[k] for k in pending)+(64 << 20):
            raise OSError("insufficient disk space for January inputs")
        with TemporaryDirectory(dir=TABLES) as directory:
            stage = Path(directory)
            small(stage, pending)
            coefficients(stage, pending)
            recurrences(stage, pending)
        if pending:
            raise RuntimeError("missing generated files")
    if not check_only:
        (TABLES/"january.complete").write_bytes((MANIFEST+"\n").encode("ascii"))
    print("Checked", len(SIZES), "files totaling", sum(SIZES.values()), "bytes", flush=True)


RESERVE = 0
if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="only verify existing files")
    parser.add_argument("--reserve-mib", type=int, default=0, help="free RAM to retain between passes")
    args = parser.parse_args()
    if args.reserve_mib < 0:
        parser.error("negative memory reserve")
    RESERVE = args.reserve_mib
    prepare(args.check)
