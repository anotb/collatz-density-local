module

public import Mathlib.Data.Nat.Basic

/-!
# Fixed point propagation of normal tail ratios

The mesh point at index `i` has coordinate `(i - 12288) / 2048`, with the
subtraction interpreted in the reals. All four bounds use scale `2^128`.
The fields `a`, `b` enclose exp(-x/2048) and `l`, `u` enclose R(x).
-/

@[expose] public section
namespace CollatzLocal.Narrow.Gauss

structure Grid where
  a : ℕ
  b : ℕ
  l : ℕ
  u : ℕ
  deriving DecidableEq

namespace Grid

def scale : ℕ := 2 ^ 128

/-- Bounds on exp(1/2048²). -/
def stepLo : ℕ := 340282448050586549477381834636388556241
def stepHi : ℕ := 340282448050586549477381834636388556263

/-- Bounds on exp(-1/(2·2048²)). -/
def edgeLo : ℕ := 340282326356121674011576912006427792646
def edgeHi : ℕ := 340282326356121674011576912006427792668

def up (m d : ℕ) : ℕ := (m + d - 1) / d

/-- Start at x = 56, one unit past the right end of the table. -/
def start : Grid :=
  ⟨331103830628697388219622232579497392539, 331103830628697388219622232579499960671,
   scale * 56 / (56 * 56 + 1), up scale 56⟩

def stripLo (i a b : ℕ) : ℕ :=
  if i = 12288 then scale / 2048
  else if 12288 < i then 2048 * (scale - b) / (i - 12288)
  else 2048 * (a - scale) / (12288 - i)

def stripHi (i a b : ℕ) : ℕ :=
  if i = 12288 then scale / 2048
  else if 12288 < i then up (2048 * (scale - a)) (i - 12288)
  else up (2048 * (b - scale)) (12288 - i)

/-- Descend from index `i + 1` to index `i`. -/
def step (s : Grid) (i : ℕ) : Grid :=
  let a := s.a * stepLo / scale
  let b := up (s.b * stepHi) scale
  ⟨a, b, (stripLo i a b * scale + a * s.l) * edgeLo / (scale * scale),
   stripHi i a b + up (b * s.u * edgeHi) (scale * scale)⟩

end Grid
end CollatzLocal.Narrow.Gauss
end
