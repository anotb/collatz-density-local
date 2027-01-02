module
public import TritCubeTableData

@[expose] public section
namespace CollatzLocal.TritCube
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def scan (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && scan f n

theorem scan_at {f : Nat → Bool} {n i : Nat} (hs : scan f n = true)
    (hi : i<n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan, Bool.and_eq_true] at hs
    by_cases he : i = n
    · exact he.symm ▸ hs.1
    exact ih hs.2 (by omega)

def check (a b z u : Nat) : Bool :=
  if u%3=0 then true else
  decide (minVol ≤ vol a b u) &&
  decide (vol a b u ≤ 8 * minVol) &&
  decide (split a b z u ≤ vol a b u) &&
  decide (price z * vol b z u ≤ 10^12 * (skip a b z u + 3 * mark a b z u)) &&
  decide (85 * price z * vol b z u ≤ 1000 * 10^12 * skip a b z u)

def row (a b : Nat) : Bool :=
  scan (fun z => scan (check a b z) 81) 8


private theorem join8 {f : Nat → Bool}
    (h0 : f 0 = true)
    (h1 : f 1 = true)
    (h2 : f 2 = true)
    (h3 : f 3 = true)
    (h4 : f 4 = true)
    (h5 : f 5 = true)
    (h6 : f 6 = true)
    (h7 : f 7 = true) :
    scan f 8 = true := by
  simp [scan,h0,h1,h2,h3,h4,h5,h6,h7]

private theorem row00 : row 0 0 = true := by decide +kernel
private theorem row01 : row 0 1 = true := by decide +kernel
private theorem row02 : row 0 2 = true := by decide +kernel
private theorem row03 : row 0 3 = true := by decide +kernel
private theorem row04 : row 0 4 = true := by decide +kernel
private theorem row05 : row 0 5 = true := by decide +kernel
private theorem row06 : row 0 6 = true := by decide +kernel
private theorem row07 : row 0 7 = true := by decide +kernel

private theorem row10 : row 1 0 = true := by decide +kernel
private theorem row11 : row 1 1 = true := by decide +kernel
private theorem row12 : row 1 2 = true := by decide +kernel
private theorem row13 : row 1 3 = true := by decide +kernel
private theorem row14 : row 1 4 = true := by decide +kernel
private theorem row15 : row 1 5 = true := by decide +kernel
private theorem row16 : row 1 6 = true := by decide +kernel
private theorem row17 : row 1 7 = true := by decide +kernel

private theorem row20 : row 2 0 = true := by decide +kernel
private theorem row21 : row 2 1 = true := by decide +kernel
private theorem row22 : row 2 2 = true := by decide +kernel
private theorem row23 : row 2 3 = true := by decide +kernel
private theorem row24 : row 2 4 = true := by decide +kernel
private theorem row25 : row 2 5 = true := by decide +kernel
private theorem row26 : row 2 6 = true := by decide +kernel
private theorem row27 : row 2 7 = true := by decide +kernel

private theorem row30 : row 3 0 = true := by decide +kernel
private theorem row31 : row 3 1 = true := by decide +kernel
private theorem row32 : row 3 2 = true := by decide +kernel
private theorem row33 : row 3 3 = true := by decide +kernel
private theorem row34 : row 3 4 = true := by decide +kernel
private theorem row35 : row 3 5 = true := by decide +kernel
private theorem row36 : row 3 6 = true := by decide +kernel
private theorem row37 : row 3 7 = true := by decide +kernel

private theorem row40 : row 4 0 = true := by decide +kernel
private theorem row41 : row 4 1 = true := by decide +kernel
private theorem row42 : row 4 2 = true := by decide +kernel
private theorem row43 : row 4 3 = true := by decide +kernel
private theorem row44 : row 4 4 = true := by decide +kernel
private theorem row45 : row 4 5 = true := by decide +kernel
private theorem row46 : row 4 6 = true := by decide +kernel
private theorem row47 : row 4 7 = true := by decide +kernel

private theorem row50 : row 5 0 = true := by decide +kernel
private theorem row51 : row 5 1 = true := by decide +kernel
private theorem row52 : row 5 2 = true := by decide +kernel
private theorem row53 : row 5 3 = true := by decide +kernel
private theorem row54 : row 5 4 = true := by decide +kernel
private theorem row55 : row 5 5 = true := by decide +kernel
private theorem row56 : row 5 6 = true := by decide +kernel
private theorem row57 : row 5 7 = true := by decide +kernel

private theorem row60 : row 6 0 = true := by decide +kernel
private theorem row61 : row 6 1 = true := by decide +kernel
private theorem row62 : row 6 2 = true := by decide +kernel
private theorem row63 : row 6 3 = true := by decide +kernel
private theorem row64 : row 6 4 = true := by decide +kernel
private theorem row65 : row 6 5 = true := by decide +kernel
private theorem row66 : row 6 6 = true := by decide +kernel
private theorem row67 : row 6 7 = true := by decide +kernel

private theorem row70 : row 7 0 = true := by decide +kernel
private theorem row71 : row 7 1 = true := by decide +kernel
private theorem row72 : row 7 2 = true := by decide +kernel
private theorem row73 : row 7 3 = true := by decide +kernel
private theorem row74 : row 7 4 = true := by decide +kernel
private theorem row75 : row 7 5 = true := by decide +kernel
private theorem row76 : row 7 6 = true := by decide +kernel
private theorem row77 : row 7 7 = true := by decide +kernel

private theorem block0 : scan (row 0) 8 = true :=
  join8 row00 row01 row02 row03 row04 row05 row06 row07

private theorem block1 : scan (row 1) 8 = true :=
  join8 row10 row11 row12 row13 row14 row15 row16 row17

private theorem block2 : scan (row 2) 8 = true :=
  join8 row20 row21 row22 row23 row24 row25 row26 row27

private theorem block3 : scan (row 3) 8 = true :=
  join8 row30 row31 row32 row33 row34 row35 row36 row37

private theorem block4 : scan (row 4) 8 = true :=
  join8 row40 row41 row42 row43 row44 row45 row46 row47

private theorem block5 : scan (row 5) 8 = true :=
  join8 row50 row51 row52 row53 row54 row55 row56 row57

private theorem block6 : scan (row 6) 8 = true :=
  join8 row60 row61 row62 row63 row64 row65 row66 row67

private theorem block7 : scan (row 7) 8 = true :=
  join8 row70 row71 row72 row73 row74 row75 row76 row77

theorem allChecks : scan (fun a => scan (row a) 8) 8 = true :=
  join8 block0 block1 block2 block3 block4 block5 block6 block7

#print axioms allChecks
end CollatzLocal.TritCube
end
