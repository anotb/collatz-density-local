module

public import Level.Count.Lift.LiftShape
public import Level.Count.Lift.LiftFrame
public import Level.Count.Lift.LiftShort
public import Level.Count.Shift.ShiftBridge
public import Level.Count.Selection.ProfileRectangles
public import Level.Count.Comparison.CompactClose

/-!
# One family of translated rectangles for each profile

The reference integer is fixed by the low and high slot counts. The
low pair determines a carry into the upper binary window, where it is
absorbed by permuting the output positions. The final two corrections
remove the remaining signed carry in the full integer numerator.
-/

@[expose] public section
namespace CollatzLocal.Narrow.LiftReplay

open Gauss Finset

variable {p : Profile} {x i z y D j R A L H Z a b : ℕ} {u : ℤ}

def rawAllowance (p : Profile) := lowTotal p * lowAllowance p + highAllowance p

def referenceAt (p : Profile) (j R A : ℕ) := (lowTotal p-j)*R + A

structure UnitBase (p : Profile) (x y D R : ℕ) : Prop where
  divides : 2 ^ p.width ∣ R
  small : R ≤ period p
  residue : R + 3 ^ p.steps*y ≡ 2 ^ D*x [MOD 3 ^ (p.steps+1)]

theorem UnitBase.exists_one (p : Profile) (hx : ¬3 ∣ x) (y D : ℕ) :
    ∃ R, UnitBase p x y D R := by
  have hr : 0 < p.steps := by unfold Profile.steps; omega
  obtain ⟨z,_,hz⟩ := LiftReplay.residue hx
    (dvd_mul_of_dvd_left (dvd_pow_self 3 hr.ne') y) p.steps D p.width
  refine ⟨2 ^ p.width * (z % 3 ^ (p.steps+1)),dvd_mul_right _ _,?_,?_⟩
  · exact Nat.mul_le_mul_left _ (Nat.mod_lt _ (by positivity)).le
  exact (((Nat.mod_modEq z _).mul_left _).add_right _).trans hz

private theorem lower_bound (hr : Regular p) (hL : L ≤ (lowTotal p-j) * (period p * lowAllowance p))
    (hA : A ≤ H + highCount p j * period p)
    (hH : H ≤ A + period p * highAllowance p)
    (hR : R ≤ period p) (hj : j ≤ lowTotal p) :
    referenceAt p j R A ≤ L + H + period p * 26 ∧
    L + H ≤ referenceAt p j R A + period p * rawAllowance p := by
  have hlen : lowTotal p-j + highCount p j ≤ 26 := by
    unfold highCount
    have ht := hr.total
    have hs := hr.short
    split at ht <;> omega
  constructor
  · have h := Nat.mul_le_mul_right (period p) hlen
    rw [add_mul,mul_comm 26] at h
    unfold referenceAt
    have h₁ := Nat.mul_le_mul_left (lowTotal p-j) hR
    omega
  have h₁ := hL.trans (Nat.mul_le_mul_right _ (Nat.sub_le (lowTotal p) j))
  rw [mul_left_comm] at h₁
  unfold rawAllowance referenceAt
  rw [mul_add, ← mul_assoc]
  rw [← mul_assoc] at h₁
  omega

private theorem combine_residue (hR : UnitBase p x y D R) (hA : HighShape p x y D j u A)
    {lo hi : List ℕ} (hlo : lo.length+j = lowTotal p) (hhi : hi.length = highCount p j)
    (hL : Readings p.steps x y D p.duration lo L)
    (hH : Readings p.steps x y D p.duration hi H) :
    referenceAt p j R A ≡ L+H [MOD 3 ^ (p.steps+1)] := by
  have h₁ := hR.residue.mul_left lo.length
  rw [mul_add] at h₁
  have h₂ := hH.modEq
  rw [hhi] at h₂
  unfold referenceAt
  rw [show lowTotal p-j = lo.length by omega]
  exact (Nat.ModEq.add_right_cancel' _ (h₁.trans hL.modEq.symm)).add
    (Nat.ModEq.add_right_cancel' _ (hA.residue.trans h₂.symm))

private theorem regular_width (hp : Regular p) : lowWidth p + highWidth p = p.width :=
  Nat.sub_add_cancel hp.width.le

private theorem align_move {s t a b L H Z : ℕ} {u : ℤ}
    (hW : lowWidth p + highWidth p = p.width)
    (h₁ : H ≡ 2 ^ lowWidth p * Z [MOD 2 ^ p.width])
    (h₂ : (pack (lowWidth p) (a,s) : ℤ) + (u*L + 2 ^ lowWidth p * (u * Z)) ≡
        pack (lowWidth p) (b,t) [ZMOD 2 ^ (lowWidth p + highWidth p)]) :
    (pack (lowWidth p) (a,s) : ℤ) + u * (↑(L+H)) ≡
      pack (lowWidth p) (b,t) [ZMOD 2 ^ p.width] := by
  rw [hW] at h₂
  have h : (H : ℤ) ≡ 2 ^ lowWidth p * Z [ZMOD 2 ^ p.width] := by exact_mod_cast h₁
  rw [Nat.cast_add, mul_add]
  apply Int.ModEq.trans _ h₂
  rw [mul_left_comm (2 ^ lowWidth p : ℤ) u]
  exact ((h.mul_left u).add_left _).add_left _

def Solved (p : Profile) (x y D : ℕ) (c : ℕ → ℕ) (j X Y : ℕ) : Prop :=
  ∃ K, Readings p.steps x y D p.duration ((p.copies id).drop 2) K ∧
    CarryFits p.steps p.width 26 (rawAllowance p) X Y K (c j)

theorem LowMove.upper (hp : Regular p) (hl : LowMove p x y D j u a b)
    (hR : UnitBase p x y D R) (hA : HighShape p x y D j u A)
    (hu : (3:ℤ) ^ (p.steps+1) * u ≡ -1 [ZMOD 2 ^ p.width])
    {v : ℝ} (hv : 0 ≤ v) (hprice : 1000 * v * sigma (highWidth p) ≤ (upperRadius p j : ℝ))
    {c : ℕ → ℕ} (hc : c j = referenceAt p j R A) :
    Expands (shift v) (range (2 ^ highWidth p))
      (fun s t => Solved p x y D c j (pack (lowWidth p) (a,s)) (pack (lowWidth p) (b,t))) := by
  obtain ⟨low, high, K, hk, hlen, hperm, hK, he, hbound⟩ := hl
  obtain ⟨f, hf, hoff⟩ := lift_offset (highWidth p) he
  obtain ⟨T, hT, hw⟩ := hA.moves v hv hprice high hlen
  apply hT.transport id f (Set.bijOn_id _) hf
  intro s hs t ht hst
  obtain ⟨H,Z,hH,h₁,h₂,h₃,h₄⟩ := hw s (mem_range.mp hs) t (mem_range.mp ht) hst
  refine ⟨K+H, (hK.append hH).perm hperm, ?_⟩
  have hcong := align_move (regular_width hp) h₁ (hoff s t _ h₂)
  have heq := combine_residue hR hA hk hlen hK hH
  have hdiv : 2 ^ p.width ∣ referenceAt p j R A :=
    dvd_add (dvd_mul_of_dvd_right hR.divides _) hA.divisible
  have hlo : lowTotal p - j = low.length := by omega
  rw [← hlo] at hbound
  have hh := lower_bound hp hbound h₃ h₄ hR.small (by omega)
  rw [hc]
  refine ⟨mixed_congr hu hdiv heq hcong, ?_, ?_⟩
  · unfold period at hh
    exact_mod_cast hh.1
  · unfold period at hh
    exact_mod_cast hh.2

def Supply (p : Profile) (x y D : ℕ) : Prop :=
  ∀ u : ℤ, u % 2 = 1 →
    LowShape p x y D u ∧
    ∀ j : ℕ, highCount p j ≤ highMax p → ∃ A, HighShape p x y D j u A

theorem Supply.certify (hgeo : Geometry p) (hx : ¬3 ∣ x) (hs : Supply p x y D) :
    ∃ c : ℕ → ℕ, Allocated p.width p.shift (Solved p x y D c) := by
  have hp := hgeo.regular
  obtain ⟨u, hu, heq⟩ := mixed_unit p.steps ((Nat.zero_le _).trans_lt hp.width)
  obtain ⟨hLow, hHigh⟩ := hs u hu
  obtain ⟨R,hR⟩ := UnitBase.exists_one p hx y D
  have hh (j : ℕ) : ∃ A, highCount p j ≤ highMax p → HighShape p x y D j u A := by
    by_cases hj : highCount p j ≤ highMax p
    · obtain ⟨A,hA⟩ := hHigh j hj
      exact ⟨A,fun _ => hA⟩
    exact ⟨0,fun h => (hj h).elim⟩
  choose A hA using hh
  let c (j : ℕ) := referenceAt p j R (A j)
  refine ⟨c,?_⟩
  have hr : Rectangles (lowWidth p) (highWidth p) p.shift (Solved p x y D c) := by
    intro a b ha hb hcost
    obtain ⟨j,hj,hhigh,hlo,hhi⟩ := hgeo.directions a b ha hb hcost
    let H := fun q r s t => Solved p x y D c j (pack (lowWidth p) (q,s)) (pack (lowWidth p) (r,t))
    refine ⟨j,_,H,hLow j hj a ha hlo,?_,fun _ _ _ _ _ _ _ _ _ hit => hit⟩
    intro q _ r _ hl
    exact hl.upper hp hR (hA j hhigh) heq hb hhi rfl
  simpa only [regular_width hp] using hr.allocated

def Duration (p : Profile) (e : ℕ) : Prop :=
  if p.wide = 0 then 91 ≤ e ∧ e ≤ 123 else e = 289

def Schedules (p : Profile) : Prop :=
  ∀ x y e, ¬3 ∣ x → Duration p e → Supply p x y (p.width + e)

private theorem pick_pair (hI : Pair.Interval 3670965 12669828)
    (hp : Regular p) (hx : ¬3 ∣ x) :
    ∃ e y H S, Duration p e ∧ (y = 1 ∨ y = 2) ∧ 26 + rawAllowance p ≤ S ∧
    Corrections p.steps x y (p.width + e) p.width S H p.duration := by
  have he := regular_width hp
  have hh := hp.total
  have hw := hp.wide
  rcases (by omega : p.wide = 0 ∨ p.wide = 1) with h | h
  · have hc : 187 ≤ p.duration 0 := by unfold Profile.duration; omega
    obtain ⟨e,y,H,hl,hu,hy,hc'⟩ := Corrections.short _ (lowWidth p) hx hc
    refine ⟨e,y,H,31200,?_,hy,?_,?_⟩
    · simpa only [Duration, h, ite_true] using And.intro hl hu
    · simp [rawAllowance, lowAllowance, highAllowance,h] at hh ⊢
      omega
    have hs : p.steps = 13 := by simp [Profile.steps,h]
    have ht : lowWidth p + 64 = p.width := by simpa [highWidth,h] using he
    rw [ht] at hc'
    rw [hs]
    exact hc'
  have hc : 481 ≤ p.duration 0 := by unfold Profile.duration; omega
  obtain ⟨y,H,hy,hc'⟩ := Corrections.long hI _ (lowWidth p) hx hc
  refine ⟨289,y,H,12669827,by simp [Duration,h],hy,?_,?_⟩
  · have hn : lowTotal p ≤ 12 := by simpa [h] using hh
    have ht : 26 + (lowTotal p * 154000 + 10540434) ≤ 12669827 :=
      (Nat.add_le_add_left (Nat.add_le_add_right
        (Nat.mul_le_mul_right 154000 hn) 10540434) 26).trans (by decide +kernel)
    simpa only [rawAllowance, lowAllowance, highAllowance, h, Nat.one_ne_zero, ite_false] using ht
  have hs : p.steps = 26 := by simp [Profile.steps,h]
  have ht : lowWidth p + 192 = p.width := by simpa [highWidth,h] using he
  rw [ht] at hc'
  rw [hs]
  exact hc'

theorem prepared_of_schedules {s : Data} (hI : Pair.Interval 3670965 12669828)
    (hg : ∀ a < s.profiles, Geometry (s.profile a))
    (hs : ∀ a < s.profiles, Schedules (s.profile a)) : Prepared s := by
  intro a ha p i hi z _
  have hp : Regular p := (hg a ha).regular
  have hx : ¬3 ∣ i + 3*z := by omega
  obtain ⟨e,y,H,S,he,hy,hS,hpair⟩ := pick_pair hI hp hx
  obtain ⟨c,hc⟩ := (hs a ha _ _ _ hx he).certify (hg a ha) hx
  have hl : ∀ j, p.duration j ≤ p.width + e + 15000 := by
    intro j
    have hw := hp.wide
    have ht := hp.lag_bound j
    unfold Profile.duration
    omega
  have ht : p.duration 0 ≤ p.duration 1 := by
    unfold Profile.duration
    rw [hp.lag_zero]
    omega
  have hshort : 2 ≤ p.short := by have := hp.short; omega
  exact ⟨p.width+e,p.width+e+15000,y,_,_,Nat.le_add_right _ _,hl,ht,hy,hc,
    hpair.finish (lo := 26) (hi := rawAllowance p) (c := fun j => c j)
      (R := Solved p (i+3*z) y (p.width+e) c) hshort hS (fun _ _ _ _ _ h => h)⟩

end CollatzLocal.Narrow.LiftReplay
end
