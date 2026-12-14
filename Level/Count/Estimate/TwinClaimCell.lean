module

public import Level.Count.Estimate.TwinCycle
public import Level.Count.Forecast.Crate
public import Level.Count.Transform.BridgeEight

/-!
# A joint partition for the unmarked estimates

An angular interval can be subdivided without changing the low bits.
The two children of a dyadic address have the same earlier rotations.
-/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open LiftCycle PowerGuard PowerLocal CollatzPosDens

variable {u i l h b r δ s : ℕ} {neg : Bool} {a : ℤ} {β θ : ℝ}

theorem fullLift (s : ℕ) (ha : Odd a) :
    ∃ b : ℕ, b < 2 ^ 61 ∧ Odd b ∧ (2 : ℤ) ^ 61 ∣ a + b * 3 ^ s := by
  let r := -(a : ZMod (2 ^ 61)) * (768614336404564651 : ZMod (2 ^ 61)) ^ s
  have hi : (768614336404564651 : ZMod (2 ^ 61)) * 3 = 1 := by
    have h := congrArg (fun m : ℕ => (m : ZMod (2^61)))
      (show 768614336404564651*3 = 2^61+1 by decide)
    rw [Nat.cast_mul, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one] at h
    norm_num at h
    exact h
  have hd : (2 : ℤ) ^ 61 ∣ a + (r.val : ℤ) * 3 ^ s := by
    rw [← show ((2^61 : ℕ) : ℤ) = 2^61 by norm_num, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val]
    change (a : ZMod (2^61)) + -(a : ZMod (2^61)) * 768614336404564651^s * 3^s = 0
    rw [mul_assoc, ← mul_pow, hi, one_pow, mul_one, add_neg_cancel]
  refine ⟨r.val, r.val_lt, ?_, hd⟩
  rcases Nat.even_or_odd r.val with he | ho
  · have he' : Even (r.val : ℤ) := by exact_mod_cast he
    obtain ⟨v, hv⟩ := he'.mul_right ((3 : ℤ)^s)
    obtain ⟨m, hm⟩ := hd
    obtain ⟨k, hk⟩ := ha
    rw [hk, hv] at hm
    norm_num at hm
    exfalso
    omega
  exact ho

def At (i l : ℕ) (θ : ℝ) : Prop :=
  (i : ℝ) / 2^l ≤ θ ∧ θ ≤ ((i : ℝ) + 1) / 2^l

theorem At.centre (e : At i l θ) :
    |θ - Trace.centre i l| ≤ 1 / (2:ℝ)^(l+1) := by
  obtain ⟨ha,hb⟩ := e
  rw [Trace.centre, abs_le]
  push_cast
  rw [pow_succ]
  have ha' := (div_le_iff₀ (by positivity : (0:ℝ) < 2^l)).mp ha
  have hb' := (le_div_iff₀ (by positivity : (0:ℝ) < 2^l)).mp hb
  constructor <;> field_simp <;> linarith

theorem At.halves (e : At i l θ) :
    At (2*i) (l+1) θ ∨ At (2*i+1) (l+1) θ := by
  obtain ⟨ha,hb⟩ := e
  rcases le_total θ (((2*i+1:ℕ):ℝ)/2^(l+1)) with h'|h'
  · left
    unfold At
    push_cast at *
    refine ⟨le_trans ?_ ha,h'⟩
    rw [pow_succ]
    field_simp
    linarith
  right
  refine ⟨h', hb.trans ?_⟩
  push_cast
  rw [pow_succ]
  field_simp
  linarith

def Admitted (u s : ℕ) (a : ℤ) : Prop :=
  128 ≤ a ∨ 4 * (270 + u) < 9 * (s + 46)

def Goal (u δ s : ℕ) (a : ℤ) (β : ℝ) : Prop :=
  ‖refLawDft s (2 ^ u * (a : ResidueGroup s))‖ ≤ (δ:ℝ) / 1000 * C s * β

def Cell (u δ i l h : ℕ) (neg : Bool) (r : ℕ) : Prop :=
  ∀ s a β, Trial s u a β → s ≤ 145 → Admitted u s a →
    At i l ((2:ℝ)^u * a / 3^s) → ∀ b : ℕ, (2 : ℤ)^61 ∣ a + b * 3^s →
    Fits h neg r b → Goal u δ s a β

theorem Cell.split (hh : 3 ≤ h) (h₀ : Cell u δ i l (h+1) neg r)
    (h₁ : Cell u δ i l (h+1) neg (r + period h)) :
    Cell u δ i l h neg r := by
  intro s a β e hs hq ht b hb hf
  rcases hf.children hh with h'|h'
  · exact h₀ _ _ _ e hs hq ht b hb h'
  · exact h₁ _ _ _ e hs hq ht b hb h'

theorem Cell.halves (h₀ : Cell u δ (2*i) (l+1) h neg r)
    (h₁ : Cell u δ (2*i+1) (l+1) h neg r) :
    Cell u δ i l h neg r := by
  intro s a β e hs hq ht b hb hf
  rcases ht.halves with h'|h'
  · exact h₀ _ _ _ e hs hq h' b hb hf
  · exact h₁ _ _ _ e hs hq h' b hb hf

def Sector (u δ i l : ℕ) : Prop :=
  ∀ s a β, Trial s u a β → s ≤ 145 → Admitted u s a →
    At i l ((2:ℝ)^u * a / 3^s) → Goal u δ s a β

theorem Sector.halves (h₀ : Sector u δ (2*i) (l+1))
    (h₁ : Sector u δ (2*i+1) (l+1)) :
    Sector u δ i l := by
  intro s a β e hs hq ht
  rcases ht.halves with h'|h'
  · exact h₀ _ _ _ e hs hq h'
  · exact h₁ _ _ _ e hs hq h'

theorem roots (a₀ : Cell u δ i l 3 false 0) (a₁ : Cell u δ i l 3 false 1)
    (b₀ : Cell u δ i l 3 true 0) (b₁ : Cell u δ i l 3 true 1) :
    Sector u δ i l := by
  intro s a β e hs hq ht
  obtain ⟨b,_,ho,hb⟩ := fullLift s e.odd
  obtain ⟨sign,r,hr,hf⟩ := LiftCycle.first ho
  change r < 2 at hr
  have h' : Cell u δ i l 3 sign r := by
    cases sign <;> interval_cases r <;> assumption
  exact h' _ _ _ e hs hq ht b hb hf

theorem sectors (h₀ : Sector u δ 0 5) (h₁ : Sector u δ 1 5)
    (h₂ : Sector u δ 2 5) : Bridge.FullAnchor u δ := by
  intro s a β e hs hq ht
  let θ : ℝ := (2:ℝ)^u * a / 3^s
  have ha := e.pos
  have hp : 0 ≤ θ := by unfold θ; positivity
  change θ ≤ 3/32 at ht
  rcases le_total θ (1/32) with hi|hi
  · refine h₀ _ _ _ e hs hq ?_
    change At 0 5 θ
    unfold At
    constructor <;> norm_num <;> linarith
  rcases le_total θ (2/32) with hj|hj
  · refine h₁ _ _ _ e hs hq ?_
    change At 1 5 θ
    unfold At
    constructor <;> norm_num <;> linarith
  refine h₂ _ _ _ e hs hq ?_
  change At 2 5 θ
  unfold At
  constructor <;> norm_num <;> linarith

end CollatzLocal.Narrow.TwinClaim
end
