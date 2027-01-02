module
public import DuskHeaderSupport

/-! Three and five extension plans, with a common duration threshold. -/
@[expose] public section
namespace CollatzLocal.Fold.Header.Dusk
open _root_.CollatzLocal.Narrow.DensityRoute.Port.Header (Sized)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 100000

theorem three {K bad d1 d2 d3 H1 H2 H3 : ℕ}
    (seed0 : Full 560 23 45)
    (a1 : Certified (d1+1) 9 23 14 (2^d1) H1)
    (a2 : Certified (d2+1) 10 29 14 (2^d2) H2)
    (a3 : Certified (d3+1) 11 34 14 (2^d3) H3)
    (time : 4*K ≤ 560+d1+d2+d3)
    (test : below K (H1*H2*H3) ≤ bad) :
    _root_.CollatzLocal.Narrow.DensityRoute.Port.Header.Support
      50 37 (3^44*(3^42-bad)) (Sized (560+d1+d2+d3-4*K) 50) := by
  have b0 := seed (p:=44) seed0
  have b1 := b0.extend (k:=22) (g:=8) (d:=d1) (by decide) a1
  simp only [one_mul] at b1
  have b2 := b1.extend (k:=28) (g:=9) (d:=d2) (by decide) a2
  have b3 := b2.extend (k:=33) (g:=10) (d:=d3) (by decide) a3
  exact b3.support (k:=37) (by decide) time (by decide) test

theorem five {K bad d1 d2 d3 d4 d5 H1 H2 H3 H4 H5 : ℕ}
    (seed0 : Full 66 8 18)
    (a1 : Certified (d1+1) 7 11 13 (2^d1) H1)
    (a2 : Certified (d2+1) 9 18 14 (2^d2) H2)
    (a3 : Certified (d3+1) 10 24 14 (2^d3) H3)
    (a4 : Certified (d4+1) 10 29 14 (2^d4) H4)
    (a5 : Certified (d5+1) 11 34 14 (2^d5) H5)
    (time : 4*K ≤ 66+d1+d2+d3+d4+d5)
    (test : below K (H1*H2*H3*H4*H5) ≤ bad) :
    _root_.CollatzLocal.Narrow.DensityRoute.Port.Header.Support
      50 37 (3^17*(3^69-bad)) (Sized (66+d1+d2+d3+d4+d5-4*K) 50) := by
  have b0 := seed (p:=17) seed0
  have b1 := b0.extend (k:=10) (g:=6) (d:=d1) (by decide) a1
  simp only [one_mul] at b1
  have b2 := b1.extend (k:=17) (g:=8) (d:=d2) (by decide) a2
  have b3 := b2.extend (k:=23) (g:=9) (d:=d3) (by decide) a3
  have b4 := b3.extend (k:=28) (g:=9) (d:=d4) (by decide) a4
  have b5 := b4.extend (k:=33) (g:=10) (d:=d5) (by decide) a5
  exact b5.support (k:=37) (by decide) time (by decide) test

theorem fiveShared {K bad d1 d2 d3 d4 d5 H1 H2 H3 H4 H5 : ℕ}
    (seed0 : Full 66 8 18)
    (a1 : Certified (d1+1) 8 11 13 (2^d1) H1)
    (a2 : Certified (d2+1) 9 17 14 (2^d2) H2)
    (a3 : Certified (d3+1) 9 23 14 (2^d3) H3)
    (a4 : Certified (d4+1) 10 29 14 (2^d4) H4)
    (a5 : Certified (d5+1) 11 34 14 (2^d5) H5)
    (time : 4*K ≤ 66+d1+d2+d3+d4+d5)
    (test : below K (H1*H2*H3*H4*H5) ≤ bad) :
    _root_.CollatzLocal.Narrow.DensityRoute.Port.Header.Support
      50 37 (3^17*(3^69-bad)) (Sized (66+d1+d2+d3+d4+d5-4*K) 50) := by
  have b0 := seed (p:=17) seed0
  have b1 := b0.extend (k:=10) (g:=7) (d:=d1) (by decide) a1
  simp only [one_mul] at b1
  have b2 := b1.extend (k:=16) (g:=8) (d:=d2) (by decide) a2
  have b3 := b2.extend (k:=22) (g:=8) (d:=d3) (by decide) a3
  have b4 := b3.extend (k:=28) (g:=9) (d:=d4) (by decide) a4
  have b5 := b4.extend (k:=33) (g:=10) (d:=d5) (by decide) a5
  exact b5.support (k:=37) (by decide) time (by decide) test

#print axioms three
#print axioms five
#print axioms fiveShared
end CollatzLocal.Fold.Header.Dusk
end
