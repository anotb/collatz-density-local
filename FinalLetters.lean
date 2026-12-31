module

public import BandGap
import all BandGap

/-! Three and four inverse odd steps with prescribed total halving counts.
One residue of y modulo 27 or 81 suffices to choose all exponents. -/

@[expose] public section
namespace CollatzLocal.Narrow.RangePlus.Close
open Rise FourRoute FourRoute.Ten.Tree Finset Five Sprout Sprout.Square
open CollatzPosDens.Level.FixedTime

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
variable {y z u v w a b d g : ℕ}

private theorem triplet (hy : 0 < y) (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : 1 ≤ d)
    (sum : a+b+d=8) (h₁ : 3*u+1=2^a*y) (h₂ : 3*v+1=2^b*u) (h₃ : 3*z+1=2^d*v) :
    Trace y z 3 8 ∧ Odd z := by
  have wa := odd_letter ha h₁
  have wb := odd_letter hb h₂
  have wd := odd_letter hd h₃
  have p := (((Trace.refl hy).letter ha wa h₁).letter hb wb h₂).letter hd wd h₃
  rw [Nat.zero_add a,sum] at p
  exact ⟨p,wd⟩

private theorem four (hy : 0 < y) (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : 1 ≤ d) (hg : 1 ≤ g)
    (sum : a+b+d+g=10) (h₁ : 3*u+1=2^a*y) (h₂ : 3*v+1=2^b*u)
    (h₃ : 3*w+1=2^d*v) (h₄ : 3*z+1=2^g*w) :
    Trace y z 4 10 ∧ Odd z := by
  have wa := odd_letter ha h₁
  have wb := odd_letter hb h₂
  have wd := odd_letter hd h₃
  have wg := odd_letter hg h₄
  have p := ((((Trace.refl hy).letter ha wa h₁).letter hb wb h₂).letter hd wd h₃).letter hg wg h₄
  rw [Nat.zero_add a,sum] at p
  exact ⟨p,wg⟩

theorem third_trace (hy : y%3=2) (h₅ : 5 ≤ y) :
    ∃ z, (Trace y z 3 8 ∧ Odd z) ∧ 64*y ≤ 9*z ∧ 3*z < 32*y-1 ∧
        2^8*(y-2) ≤ 3^3*(z-1) := by
  have choose (z : ℕ) (hw : Trace y z 3 8 ∧ Odd z) (hl : 64*y ≤ 9*z)
      (hu : 3*z < 32*y-1) (hg : 2^8*(y-2) ≤ 3^3*(z-1)) :
      ∃ z, (Trace y z 3 8 ∧ Odd z) ∧ 64*y ≤ 9*z ∧ 3*z < 32*y-1 ∧
        2^8*(y-2) ≤ 3^3*(z-1) := ⟨z,hw,hl,hu,hg⟩
  have classes : y%27=2 ∨ y%27=5 ∨ y%27=8 ∨ y%27=11 ∨ y%27=14 ∨ y%27=17 ∨ y%27=20 ∨ y%27=23 ∨ y%27=26 := by omega
  rcases classes with h2 | h5 | h8 | h11 | h14 | h17 | h20 | h23 | h26
  · exact choose ((256*y-53)/27)
      (triplet (y:=y) (u:=((8*y-1)/3)) (v:=((64*y-11)/9))
        (a:=3) (b:=3) (d:=2)
        (by omega) (by decide) (by decide) (by decide) (by decide)
        (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
  · exact choose ((256*y-65)/27)
      (triplet (y:=y) (u:=((8*y-1)/3)) (v:=((32*y-7)/9))
        (a:=3) (b:=2) (d:=3)
        (by omega) (by decide) (by decide) (by decide) (by decide)
        (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
  · exact choose ((256*y-23)/27)
      (triplet (y:=y) (u:=((32*y-1)/3)) (v:=((128*y-7)/9))
        (a:=5) (b:=2) (d:=1)
        (by omega) (by decide) (by decide) (by decide) (by decide)
        (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
  · exact choose ((256*y-89)/27)
      (triplet (y:=y) (u:=((8*y-1)/3)) (v:=((16*y-5)/9))
        (a:=3) (b:=1) (d:=4)
        (by omega) (by decide) (by decide) (by decide) (by decide)
        (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
  · exact choose ((256*y-47)/27)
      (triplet (y:=y) (u:=((8*y-1)/3)) (v:=((128*y-19)/9))
        (a:=3) (b:=4) (d:=1)
        (by omega) (by decide) (by decide) (by decide) (by decide)
        (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
  · exact choose ((256*y-329)/27)
      (triplet (y:=y) (u:=((2*y-1)/3)) (v:=((4*y-5)/9))
        (a:=1) (b:=1) (d:=6)
        (by omega) (by decide) (by decide) (by decide) (by decide)
        (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
  · exact choose ((256*y-233)/27)
      (triplet (y:=y) (u:=((2*y-1)/3)) (v:=((8*y-7)/9))
        (a:=1) (b:=2) (d:=5)
        (by omega) (by decide) (by decide) (by decide) (by decide)
        (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
  · exact choose ((256*y-29)/27)
      (triplet (y:=y) (u:=((32*y-1)/3)) (v:=((64*y-5)/9))
        (a:=5) (b:=1) (d:=2)
        (by omega) (by decide) (by decide) (by decide) (by decide)
        (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
  · exact choose ((256*y-149)/27)
      (triplet (y:=y) (u:=((2*y-1)/3)) (v:=((64*y-35)/9))
        (a:=1) (b:=5) (d:=2)
        (by omega) (by decide) (by decide) (by decide) (by decide)
        (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)

theorem fourth_trace (hy : y%3=2) (h₅ : 5 ≤ y) :
    ∃ z, (Trace y z 4 10 ∧ Odd z) ∧ 32*y-1 < 3*z ∧ z < 13*y ∧
        2^10*(y-2) ≤ 3^4*(z-1) := by
  have choose (z : ℕ) (hw : Trace y z 4 10 ∧ Odd z) (hl : 32*y-1 < 3*z)
      (hu : z < 13*y) (hg : 2^10*(y-2) ≤ 3^4*(z-1)) :
      ∃ z, (Trace y z 4 10 ∧ Odd z) ∧ 32*y-1 < 3*z ∧ z < 13*y ∧
        2^10*(y-2) ≤ 3^4*(z-1) := ⟨z,hw,hl,hu,hg⟩
  rcases lt_or_ge (y%81) 44 with lo44 | hi44
  ·
    rcases lt_or_ge (y%81) 23 with lo23 | hi23
    ·
      have classes : y%81=2 ∨ y%81=5 ∨ y%81=8 ∨ y%81=11 ∨ y%81=14 ∨ y%81=17 ∨ y%81=20 := by omega
      rcases classes with h2 | h5 | h8 | h11 | h14 | h17 | h20
      · exact choose ((1024*y-185)/81)
          (four (y:=y) (u:=((8*y-1)/3)) (v:=((256*y-35)/9)) (w:=((512*y-79)/27))
            (a:=3) (b:=5) (d:=1) (g:=1)
            (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
      · exact choose ((1024*y-179)/81)
          (four (y:=y) (u:=((32*y-1)/3)) (v:=((64*y-5)/9)) (w:=((128*y-19)/27))
            (a:=5) (b:=1) (d:=1) (g:=3)
            (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
      · exact choose ((1024*y-659)/81)
          (four (y:=y) (u:=((2*y-1)/3)) (v:=((64*y-35)/9)) (w:=((128*y-79)/27))
            (a:=1) (b:=5) (d:=1) (g:=3)
            (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
      · exact choose ((1024*y-491)/81)
          (four (y:=y) (u:=((8*y-1)/3)) (v:=((16*y-5)/9)) (w:=((64*y-29)/27))
            (a:=3) (b:=1) (d:=2) (g:=4)
            (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
      · exact choose ((1024*y-323)/81)
          (four (y:=y) (u:=((8*y-1)/3)) (v:=((32*y-7)/9)) (w:=((128*y-37)/27))
            (a:=3) (b:=2) (d:=2) (g:=3)
            (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
      · exact choose ((1024*y-803)/81)
          (four (y:=y) (u:=((2*y-1)/3)) (v:=((16*y-11)/9)) (w:=((128*y-97)/27))
            (a:=1) (b:=3) (d:=3) (g:=3)
            (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
      · exact choose ((1024*y-635)/81)
          (four (y:=y) (u:=((8*y-1)/3)) (v:=((16*y-5)/9)) (w:=((32*y-19)/27))
            (a:=3) (b:=1) (d:=1) (g:=5)
            (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
    ·
      have classes : y%81=23 ∨ y%81=26 ∨ y%81=29 ∨ y%81=32 ∨ y%81=35 ∨ y%81=38 ∨ y%81=41 := by omega
      rcases classes with h23 | h26 | h29 | h32 | h35 | h38 | h41
      · exact choose ((1024*y-143)/81)
          (four (y:=y) (u:=((32*y-1)/3)) (v:=((64*y-5)/9)) (w:=((256*y-29)/27))
            (a:=5) (b:=1) (d:=2) (g:=2)
            (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
      · exact choose ((1024*y-623)/81)
          (four (y:=y) (u:=((2*y-1)/3)) (v:=((64*y-35)/9)) (w:=((256*y-149)/27))
            (a:=1) (b:=5) (d:=2) (g:=2)
            (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
      · exact choose ((1024*y-779)/81)
          (four (y:=y) (u:=((2*y-1)/3)) (v:=((32*y-19)/9)) (w:=((64*y-47)/27))
            (a:=1) (b:=4) (d:=1) (g:=4)
            (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
      · exact choose ((1024*y-125)/81)
          (four (y:=y) (u:=((32*y-1)/3)) (v:=((64*y-5)/9)) (w:=((512*y-49)/27))
            (a:=5) (b:=1) (d:=3) (g:=1)
            (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
      · exact choose ((1024*y-119)/81)
          (four (y:=y) (u:=((32*y-1)/3)) (v:=((128*y-7)/9)) (w:=((256*y-23)/27))
            (a:=5) (b:=2) (d:=1) (g:=2)
            (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
      · exact choose ((1024*y-275)/81)
          (four (y:=y) (u:=((8*y-1)/3)) (v:=((64*y-11)/9)) (w:=((128*y-31)/27))
            (a:=3) (b:=3) (d:=1) (g:=3)
            (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
      · exact choose ((1024*y-269)/81)
          (four (y:=y) (u:=((8*y-1)/3)) (v:=((32*y-7)/9)) (w:=((512*y-121)/27))
            (a:=3) (b:=2) (d:=4) (g:=1)
            (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
  ·
    rcases lt_or_ge (y%81) 65 with lo65 | hi65
    ·
      have classes : y%81=44 ∨ y%81=47 ∨ y%81=50 ∨ y%81=53 ∨ y%81=56 ∨ y%81=59 ∨ y%81=62 := by omega
      rcases classes with h44 | h47 | h50 | h53 | h56 | h59 | h62
      · exact choose ((1024*y-101)/81)
          (four (y:=y) (u:=((32*y-1)/3)) (v:=((128*y-7)/9)) (w:=((512*y-37)/27))
            (a:=5) (b:=2) (d:=2) (g:=1)
            (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
      · exact choose ((1024*y-419)/81)
          (four (y:=y) (u:=((8*y-1)/3)) (v:=((16*y-5)/9)) (w:=((128*y-49)/27))
            (a:=3) (b:=1) (d:=3) (g:=3)
            (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
      · exact choose ((1024*y-89)/81)
          (four (y:=y) (u:=((32*y-1)/3)) (v:=((256*y-11)/9)) (w:=((512*y-31)/27))
            (a:=5) (b:=3) (d:=1) (g:=1)
            (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
      · exact choose ((1024*y-569)/81)
          (four (y:=y) (u:=((2*y-1)/3)) (v:=((256*y-131)/9)) (w:=((512*y-271)/27))
            (a:=1) (b:=7) (d:=1) (g:=1)
            (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
      · exact choose ((1024*y-239)/81)
          (four (y:=y) (u:=((8*y-1)/3)) (v:=((64*y-11)/9)) (w:=((256*y-53)/27))
            (a:=3) (b:=3) (d:=2) (g:=2)
            (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
      · exact choose ((1024*y-395)/81)
          (four (y:=y) (u:=((8*y-1)/3)) (v:=((32*y-7)/9)) (w:=((64*y-23)/27))
            (a:=3) (b:=2) (d:=1) (g:=4)
            (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
      · exact choose ((1024*y-65)/81)
          (four (y:=y) (u:=((128*y-1)/3)) (v:=((256*y-5)/9)) (w:=((512*y-19)/27))
            (a:=7) (b:=1) (d:=1) (g:=1)
            (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
    ·
      have classes : y%81=65 ∨ y%81=68 ∨ y%81=71 ∨ y%81=74 ∨ y%81=77 ∨ y%81=80 := by omega
      rcases classes with h65 | h68 | h71 | h74 | h77 | h80
      · exact choose ((1024*y-221)/81)
          (four (y:=y) (u:=((8*y-1)/3)) (v:=((64*y-11)/9)) (w:=((512*y-97)/27))
            (a:=3) (b:=3) (d:=3) (g:=1)
            (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
      · exact choose ((1024*y-215)/81)
          (four (y:=y) (u:=((8*y-1)/3)) (v:=((128*y-19)/9)) (w:=((256*y-47)/27))
            (a:=3) (b:=4) (d:=1) (g:=2)
            (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
      · exact choose ((1024*y-1019)/81)
          (four (y:=y) (u:=((2*y-1)/3)) (v:=((16*y-11)/9)) (w:=((32*y-31)/27))
            (a:=1) (b:=3) (d:=1) (g:=5)
            (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
      · exact choose ((1024*y-365)/81)
          (four (y:=y) (u:=((8*y-1)/3)) (v:=((16*y-5)/9)) (w:=((512*y-169)/27))
            (a:=3) (b:=1) (d:=5) (g:=1)
            (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
      · exact choose ((1024*y-197)/81)
          (four (y:=y) (u:=((8*y-1)/3)) (v:=((128*y-19)/9)) (w:=((512*y-85)/27))
            (a:=3) (b:=4) (d:=2) (g:=1)
            (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
      · exact choose ((1024*y-1325)/81)
          (four (y:=y) (u:=((2*y-1)/3)) (v:=((4*y-5)/9)) (w:=((512*y-649)/27))
            (a:=1) (b:=1) (d:=7) (g:=1)
            (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)

#print axioms third_trace
#print axioms fourth_trace
end CollatzLocal.Narrow.RangePlus.Close
end
