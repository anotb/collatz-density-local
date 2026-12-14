module

public import Level.Count.Power.PowerLocalCheck

/-!
# Covering all centered frequencies at a prescribed skip

A sampled interval is stated with integer center and inverse radius.
Each bisection doubles both parameters and shifts the center one step.
The odd dyadic lift may be reduced to the number of extra bits used.
-/

@[expose] public section
namespace CollatzLocal.Narrow.PowerLocal
open CollatzPosDens Five.Marked

def Covered (u h b l d : ℕ) : Prop :=
  ∀ θ : ℝ, |(d : ℝ) * θ - l| ≤ 1 → ∃ l' d' n : ℕ,
    (Frame.mk u b l' d').test h n = true ∧ |(d' : ℝ) * θ - l'| ≤ 1

variable {s u h b l d : ℕ}

theorem leaf (n : ℕ) (ht : (Frame.mk u b l d).test h n = true) :
    Covered u h b l d := fun _ ha => ⟨l,d,n,ht,ha⟩

theorem halves (hl : 0 < l) (h₁ : Covered u h b (2 * l - 1) (2 * d))
    (h₂ : Covered u h b (2 * l + 1) (2 * d)) : Covered u h b l d := by
  intro θ hθ
  rw [abs_le] at hθ
  rcases le_total ((d : ℝ) * θ) l with hx | hx
  · refine h₁ θ ?_
    rw [abs_le, Nat.cast_sub (by omega : 1 ≤ 2 * l)]
    push_cast
    constructor <;> linarith
  refine h₂ θ ?_
  rw [abs_le]
  push_cast
  constructor <;> linarith

def Lifts (u h : ℕ) : Prop :=
  0 < h ∧ h ≤ 17 ∧ ∀ i < 2 ^ (h - 1), Covered u h (2 * i + 1) 1 4

def Tests : Prop := ∀ u ≤ 22, ∃ h, Lifts u h

private theorem small_lift {a : ℤ} (hh : 0 < h) (hk : h ≤ 17) (ha : Odd a) (s : ℕ) :
    ∃ i < 2 ^ (h - 1), (2 : ℤ) ^ h ∣ a + ((2 * i + 1 : ℕ) : ℤ) * 3 ^ s := by
  obtain ⟨c,_,hc,hd⟩ := odd_lift s ha
  let b := c % 2 ^ h
  have hb : b % 2 = 1 := by
    have he : 2 ∣ 2 ^ h := dvd_pow_self _ hh.ne'
    rw [show b = c % 2 ^ h by rfl,Nat.mod_mod_of_dvd _ he]
    exact Nat.odd_iff.mp hc
  have ht : b < 2 ^ h := Nat.mod_lt _ (by positivity)
  rw [show h = h - 1 + 1 from (Nat.sub_add_cancel hh).symm,pow_succ] at ht
  refine ⟨b / 2,by omega,?_⟩
  rw [show 2 * (b / 2) + 1 = b by omega]
  have hs : (c : ℤ) = b + (2 : ℤ) ^ h * ((c / 2 ^ h : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mod_add_div c (2 ^ h)).symm
  have hr : (2 : ℤ) ^ h ∣ a + c * 3 ^ s := dvd_trans (pow_dvd_pow _ hk) hd
  rw [hs,add_mul,← add_assoc,mul_assoc] at hr
  exact (dvd_add_left (dvd_mul_right _ _)).mp hr

set_option maxHeartbeats 1200000 in
-- The conjunction includes the fourteen price comparisons for a computed frame.
private theorem Lifts.positive {a : ℤ} (H : Lifts u h) (hs : 17 ≤ s) (ht : s ≤ 190)
    (ha : Odd a) (hp : 0 < a) (hb : 2 ^ (u + 1) * a ≤ (3 : ℤ) ^ s) :
    DiscountTest C 1 (delta s u) (2 ^ u * (a : ResidueGroup s)) := by
  obtain ⟨i,hi,he⟩ := small_lift H.1 H.2.1 ha s
  let θ := (2 : ℝ) ^ u * a / 3 ^ s
  have hθ : 0 ≤ θ := by unfold θ; positivity
  have hu : θ ≤ 1 / 2 := by
    have hd : (2 : ℝ) ^ (u+1) * a ≤ 3 ^ s := by exact_mod_cast hb
    rw [pow_succ] at hd
    unfold θ
    rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_right_comm]
    exact hd
  obtain ⟨l,d,n,hx,hh⟩ := H.2.2 _ hi θ (by rw [abs_le]; norm_num; constructor <;> linarith)
  have hx' := hx
  rw [Frame.test,Bool.and_eq_true] at hx'
  have hd : 0 < d := (of_decide_eq_true hx'.1 :
    0 < d ∧ n ≤ u + h ∧ n ≤ 24).1
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  refine Frame.sound (F := ⟨u,2 * i + 1,l,d⟩) (h := h) (n := n) hx hs ht he ?_
  change |θ - (l : ℝ) / d| ≤ 1 / (d : ℝ)
  rw [← mul_div_cancel_left₀ θ hd'.ne',← sub_div,abs_div,abs_of_pos hd']
  exact div_le_div_of_nonneg_right hh hd'.le

theorem Tests.discount (H : Tests) {a : ℤ} (hs : 17 ≤ s) (ht : s ≤ 190) (hu : u ≤ 22)
    (ha : Odd a) (hb : 2 ^ (u + 1) * |a| ≤ (3 : ℤ) ^ s) :
    DiscountTest C 1 (delta s u) (2 ^ u * (a : ResidueGroup s)) := by
  obtain ⟨h,hh⟩ := H _ hu
  rcases lt_or_ge a 0 with hn | hp
  · rw [abs_of_neg hn] at hb
    simpa only [Int.cast_neg,mul_neg,neg_neg] using
      (hh.positive hs ht ha.neg (by omega) hb).neg
  rw [abs_of_nonneg hp] at hb
  have hn : a ≠ 0 := by rintro rfl; simp at ha
  exact hh.positive hs ht ha (by omega) hb

theorem Tests.transfer (H : Tests) {a : ℤ} (hs : 17 ≤ s) (ht : s ≤ 190) (hu : u ≤ 22)
    (ha : Odd a) (hb : 2 ^ (u + 1) * |a| ≤ (3 : ℤ) ^ s)
    (hx : IsUnit (2 ^ u * (a : ResidueGroup s))) {B : ℝ} (hB : 1 ≤ B)
    (hp : ∀ d ≤ s, ∀ y : ResidueGroup d, IsUnit y → ‖refLawDft d y‖ ≤ C d * B) :
    ‖refLawDft s (2 ^ u * (a : ResidueGroup s))‖ ≤ delta s u * C s * B := by
  obtain ⟨n,A,h₀,hc⟩ := H.discount hs ht hu ha hb
  have he (k : ℕ) (y : ResidueGroup k) : clock 1 k y = refLawDft k y := by
    simp only [clock,one_pow,dft_one]
  rw [← he]
  refine (clock_estimate (norm_one : ‖(1 : ℂ)‖ = 1) hx C (B := 1)
    (by norm_num [after]) A h₀ n hB ?_).trans (mul_le_mul_of_nonneg_right hc (by linarith))
  intro d hd y hy
  rw [he]
  exact hp _ hd _ hy

end CollatzLocal.Narrow.PowerLocal
end
