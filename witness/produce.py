"""Generate the integer proposals for the finite-power argument, locally and offline.
Only the C source, packet lengths and checksums are shipped. Lean checks the
inequalities on the values read from these files during elaboration.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib,json,os,shutil,subprocess,sys
here=Path(__file__).resolve().parent
def match(p,size,digest):
    if p.is_symlink() or (p.exists() and not p.is_file()):
        raise ValueError('unexpected packet location '+str(p))
    if not p.is_file():return False
    h=hashlib.sha256()
    with p.open('rb')as f:
        for b in iter(lambda:f.read(1<<20),b''):h.update(b)
    if p.stat().st_size!=size or h.hexdigest()!=digest:
        raise ValueError('an existing packet disagrees with the manifest at '+str(p))
    return True
def executable(stage,depth):
    src=here/'power.c'
    if depth not in (10,18):raise ValueError('unsupported height')
    if os.name=='nt':
        exe=stage/'make-tables.exe'
        cmd=['cl','/nologo','/O2','/D_CRT_SECURE_NO_WARNINGS',f'/DPOWER_HEIGHT={depth}',
            '/Fe:'+str(exe),'/Fo:'+str(stage/'power.obj'),str(src)]
    else:
        exe=stage/'make-tables'
        cmd=['cc','-O3','-std=c11',f'-DPOWER_HEIGHT={depth}',str(src),'-o',str(exe)]
    subprocess.run(cmd,cwd=stage,check=True)
    return exe
def prepare():
    directory=here.parent/'.lake'/'build'/'tables'
    pack=directory/'pack'
    pack.mkdir(parents=True,exist_ok=True)
    spec=json.loads((here/'packets.json').read_text(encoding='utf8'))
    height=spec['depth']
    size=spec['number_of_bytes']
    keys=[f'WideD{k:02d}{j:02d}.bin' for k in range(9,-1,-1)for j in range(12)]
    sha=spec['sha256']
    if sorted(keys)!=sorted(sha) or not isinstance(size,int) or size<=0:
        raise ValueError('invalid packet manifest')
    pending={k for k in keys if not match(pack/k,size,sha[k])}
    if pending:
        if shutil.disk_usage(directory).free < (len(pending)+1)*size+(8<<20):
            raise OSError('not enough free space for integer certificates')
        with TemporaryDirectory(dir=directory)as tmp:
            stage=Path(tmp)
            exe=executable(stage,height)
            with subprocess.Popen([exe,'--stream'],cwd=stage,stdout=subprocess.PIPE) as gen:
                try:
                    for k in keys:
                        f=stage/k
                        left=size
                        h=hashlib.sha256()
                        with f.open('xb')as stream:
                            while left:
                                b=gen.stdout.read(min(left,1<<20))
                                if not b:raise RuntimeError('incomplete computation for '+k)
                                h.update(b)
                                stream.write(b)
                                left-=len(b)
                        if h.hexdigest()!=sha[k]:raise RuntimeError('computation mismatch for '+k)
                        if k in pending and not (pack/k).exists(): f.rename(pack/k)
                        else:
                            if not match(pack/k,size,sha[k]):raise RuntimeError('unstable packet '+k)
                            f.unlink()
                    if gen.stdout.read(1) or gen.wait()!=0:
                        raise RuntimeError('inconsistent generator exit')
                except BaseException:
                    if gen.poll()is None:gen.terminate()
                    raise
    stamp=hashlib.sha256((here/'packets.json').read_bytes()).hexdigest()
    (directory/'complete').write_bytes((stamp+'\n').encode())
    print('checked',len(keys),'integer packets for depth',height)
if __name__=='__main__':prepare()
