# Rebuilding the January witness tables

From the project root, run these commands with Python 3.11 or later.

~~~sh
python -IB witness/january/produce.py
python -IB witness/january/produce.py --check
~~~

Use a 64-bit host, a C11 compiler and 18 GB of free space in addition to the
other project tables. On Windows use the x64 Visual Studio developer shell
with `cl`. On Linux and macOS use `cc` on PATH. Only the Python standard
library is needed. The generator runs offline with one C worker at a time.
The largest pair of input and output arrays occupies 688,747,536 bytes.
Allow 1 GiB of available memory for the process. On Windows and Linux,
the optional `--reserve-mib 4096` flag asks the driver to wait for extra
headroom before a pass.

The first command reconstructs missing tables below `.lake/build/tables/`.
Every finished file must match its byte length and its entry in
[SHA256SUMS](SHA256SUMS) before it is installed. Existing files are checked
and reused. A mismatched file stops the run. After moving that file aside,
repeat the first command. The verification command checks the installed
bytes without a compiler. A successful build writes `january.complete`
containing the SHA-256 digest of the manifest followed by a newline.

| Directory under the table root | Files | Bytes |
| --- | ---: | ---: |
| `FanVector` | 5 | 2,970,675 |
| `Plane` | 6 | 56,687,040 |
| `SeedRise/pages` | 162 | 258,319,692 |
| `Tide17` | 355 | 5,735,311,272 |
| `Twin` | 284 | 10,866,905,568 |
| `TwinQuad` | 284 | 402,477,984 |
| **Total** | **1,096** | **17,322,672,231** |

## How the witnesses are generated

[law.txt](law.txt) expands the two packed natural numbers in
`FanTideMaskData.lean`. Its 243 entries on the first line and 81 on the
second line are the base-2^32 digits in ascending order.
[parameters.py](parameters.py) forms the one-letter and two-letter
expectations exactly as rational numbers. It also computes the short
vectors and the coefficients for the six planes.
[planes.c](planes.c) iterates those coefficients.

[tapes.c](tapes.c) propagates each row for 71 steps. At a marked residue
the branch uses the maximum over the three lifts. Paired rows use the
opposite sign for this maximum. The generator emits only the rows at
residues 2 and 8 modulo 9, rotating each high coordinate by the inverse
of 2 to the power of the date modulo 6,561.

[profile.c](profile.c) starts from a constant vector on the units modulo
3^17. It makes 45 sweeps, normalizes by the largest coordinate and rounds
the result into 162 pages. The concatenation in ascending page order is a
predictor. [seed.xor.z](seed.xor.z) is the zlib-compressed bytewise XOR
between this predictor and the required pages. It changes 158,858 of
258,319,692 bytes. Keeping this correction avoids distributing the full
table. Each final row begins with a three-byte row number and has 6,561
entries, each a two-byte little-endian mantissa and a one-byte shift.

The profile predictor and the root plane use IEEE binary32/binary64
arithmetic, round to nearest with ties to even, with contraction disabled.
Keep the supplied compiler flags. A different result fails the digest
check. All other rows use integer or rational arithmetic. The digests
identify the intended proposals. Lean separately checks the mathematical
conditions on the integer values read from these files.
