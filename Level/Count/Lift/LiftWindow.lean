module

public import Level.Count.Shift.Shift
public import Level.Count.Lift.LiftPath
public import Level.Count.Selection.ProfileProduct
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Basic

/-!
# From one or two digit choices to a full binary window

The cost of changing a digit can depend on the state after the lower
digits were fixed. Each successor can also use a fixed permutation of
the higher positions. The radius is measured in marks, including the
fractional remainder at the last cut.
-/

@[expose] public section
namespace CollatzLocal.Narrow.LiftReplay

open Gauss Finset

abbrev cube (m : ℕ) := range (2 ^ m)

/-- A local certificate. The two low digits label unmarked destinations
so the diagonal always retains all the unspent radius. -/
inductive Plan : ℕ → ℝ → (ℕ → ℕ → Prop) → Prop
  | idle {m : ℕ} {R : ℕ → ℕ → Prop} (h : ∀ i ∈ cube m, R i i) : Plan m 0 R
  | full {m : ℕ} {w : ℝ} {R : ℕ → ℕ → Prop} (h : ∀ i ∈ cube m, ∀ j ∈ cube m, R i j) : Plan m w R
  | rename {m : ℕ} {w : ℝ} {R T : ℕ → ℕ → Prop} (h : Plan m w R) (e f : ℕ → ℕ)
      (he : Set.BijOn e ↑(cube m) ↑(cube m)) (hf : Set.BijOn f ↑(cube m) ↑(cube m))
      (hr : ∀ i ∈ cube m, ∀ j ∈ cube m, R i j → T (e i) (f j)) : Plan m w T
  | branch {m b d e : ℕ} {w : ℝ} {R : ℕ → ℕ → Prop} (hb : b = 1 ∨ b = 2) (hd : d ≤ 661) (he : e = 1 ∨ e = 3)
      (hw : 0 ≤ w)
      (next : ∀ i ∈ cube b, ∀ j ∈ cube b, Plan m (max 0 (w - cost b d e i j))
        (fun x y => R (i + 2 ^ b * x) (j + 2 ^ b * y))) :
      Plan (m + b) w R

variable {m : ℕ} {w : ℝ} {R : ℕ → ℕ → Prop}

theorem Plan.expands (h : Plan m w R) :
    Expands (shift (w / sigma m)) (cube m) R := by
  induction h with
  | idle h =>
    intro U hu V hv he
    rw [zero_div, zero_shift]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact Nat.cast_le.mpr (card_le_card fun x hx => he x hx x (hu hx) (h _ (hu hx)))
  | @full m w R h =>
    intro U hu V hv he
    rcases U.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
    · simp
      positivity
    have hfull : V = cube m := Subset.antisymm hv
      (fun y hy => he x hx y hy (h x (hu hx) y hy))
    rw [hfull, div_self (by unfold cube; rw [card_range]; positivity)]
    exact (shift_mem _ ⟨by positivity,
      (div_le_one (by unfold cube; rw [card_range]; positivity)).mpr
        (Nat.cast_le.mpr (card_le_card hu))⟩).2
  | rename _ e f he hf hr ih => exact ih.transport e f he hf hr
  | @branch m b d e w R hb hd he hw _ ih =>
    have hs : Expands (shift (w / sigma (m+b))) (cube b ×ˢ cube m)
        (fun x y => R (pack b x) (pack b y)) := by
      intro U hu V hv hit
      rw [fiber_mean hu, fiber_mean hv]
      have hn : 0 < ((cube m).card : ℝ) := by unfold cube; rw [card_range]; positivity
      have hc : ((cube b).card : ℝ) = 2 ^ b := by simp [cube]
      rw [hc]
      apply shift_step hb hd he hw
      · intro i hi
        exact ⟨by positivity, (div_le_one hn).mpr (Nat.cast_le.mpr (card_filter_le _ _))⟩
      · intro j hj
        positivity
      intro i hi j hj
      apply ih i hi j hj _ (filter_subset _ _) _ (filter_subset _ _)
      intro x hx y hy hxy
      exact mem_filter.mpr ⟨hy, hit (i,x) (mem_filter.mp hx).2 (j,y)
        (mem_product.mpr ⟨hj,hy⟩) hxy⟩
    have hpack : Set.BijOn (pack b) ↑(cube b ×ˢ cube m) ↑(cube (m+b)) := by
      rw [add_comm m b]
      exact pack_bij b m
    exact hs.transport _ _ hpack hpack (fun _ _ _ _ ht => ht)

end CollatzLocal.Narrow.LiftReplay
end

/-!
# A window of directed marks

A transition records the change in one binary position and the state
left for later positions. The unmarked move is always available. The
state keeps an integer potential in thousandths of one mark. Only the
first transition after a cut can consume a fractional remainder.
-/

@[expose] public section
namespace CollatzLocal.Narrow.LiftReplay

open Gauss Finset

variable {S : Type} {edge : S → ℤ → S → Prop} {m b : ℕ} {s t u : S} {v z : ℤ}

theorem Path.empty (edge : S → ℤ → S → Prop) (m : ℕ) (s : S) :
    Path edge m s s 0 := by
  induction m with
  | zero => exact .stop _
  | succ m ih => simpa only [mul_zero] using ih.skip

theorem Path.one (a : edge s v t) : Path edge 1 s t v := by
  simpa only [mul_zero,add_zero] using Path.take a (Path.stop t)

theorem Path.append (h : Path edge b s t v) (p : Path edge m t u z) :
    Path edge (m+b) s u (v + 2 ^ b*z) := by
  induction h with
  | stop => simpa only [pow_zero, one_mul, zero_add, add_zero] using p
  | skip h ih =>
    rw [pow_succ', mul_assoc, ← mul_add, ← add_assoc]
    exact (ih p).skip
  | take a h ih =>
    rw [pow_succ', mul_assoc, add_assoc, ← mul_add, ← add_assoc m]
    exact .take a (ih p)

noncomputable def debit (w : ℝ) : ℝ := if 0 < w then 1000*w+1414 else 0

def Reach (edge : S → ℤ → S → Prop) (score : S → ℕ) (m : ℕ) (s : S) (w : ℝ)
    (x y : ℕ) : Prop :=
  ∃ (t : S) (v : ℤ), Path edge m s t v ∧
    (score s : ℝ) ≤ score t + debit w ∧ (x : ℤ) + v ≡ y [ZMOD 2 ^ m]

variable {score : S → ℕ} {w : ℝ}

theorem Reach.diag (edge : S → ℤ → S → Prop) (score : S → ℕ)
    (m : ℕ) (s : S) (w : ℝ) (x : ℕ) : Reach edge score m s w x x := by
  refine ⟨s, 0, .empty _ _ _, ?_, by rw [add_zero]⟩
  unfold debit
  split <;> linarith

private noncomputable def rotate (m : ℕ) (v : ℤ) (x : ℕ) : ℕ := ((x : ZMod (2 ^ m)) + v).val

private theorem rotate_congr (m : ℕ) (v : ℤ) (x : ℕ) :
    (x : ℤ) + v ≡ rotate m v x [ZMOD 2 ^ m] := by
  have h : (x : ℤ) + v ≡ rotate m v x [ZMOD ((2 ^ m : ℕ) : ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    rw [Int.cast_add, Int.cast_natCast, Int.cast_natCast, rotate, ZMod.natCast_zmod_val]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

private theorem rotate_bij (m : ℕ) (v : ℤ) :
    Set.BijOn (rotate m v) ↑(cube m) ↑(cube m) := by
  have h₁ (v : ℤ) (x : ℕ) : rotate m v x ∈ cube m := mem_range.mpr (ZMod.val_lt _)
  have h₂ (v : ℤ) (x : ℕ) (hx : x ∈ cube m) : rotate m (-v) (rotate m v x) = x := by
    rw [rotate, rotate, ZMod.natCast_zmod_val, Int.cast_neg, add_neg_cancel_right]
    exact ZMod.val_natCast_of_lt (mem_range.mp hx)
  refine ⟨fun x _ => h₁ _ _, ?_, ?_⟩
  · intro x hx y hy e
    exact (h₂ v x hx).symm.trans (by rw [e, h₂ v y hy])
  intro y hy
  exact ⟨rotate m (-v) y, h₁ _ _, by simpa only [neg_neg] using h₂ (-v) y hy⟩

private theorem step_plan {i j : ℕ} {a : ℝ}
    (hp : Path edge b s t v) (ha : (i : ℤ) + v ≡ j [ZMOD 2 ^ b])
    (hd : (score s : ℝ) + debit a ≤ score t + debit w)
    (h : Plan m a (Reach edge score m t a)) :
    Plan m a (fun x y => Reach edge score (m+b) s w (i+2^b*x) (j+2^b*y)) := by
  obtain ⟨q, hq⟩ := Int.modEq_iff_add_fac.mp ha.symm
  apply h.rename id (rotate m q) (Set.bijOn_id _) (rotate_bij _ _)
  intro x _ y _ hxy
  obtain ⟨u,z,hz,hs,he⟩ := hxy
  refine ⟨u,_, hp.append hz, by linarith, ?_⟩
  have hm := ((he.add_right q).trans (rotate_congr m q y)).mul_left' (c := (2:ℤ)^b)
  simp only [id_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [add_comm m b, pow_add]
  convert (hm.add_left (j : ℤ)) using 1
  linarith only [hq]

private theorem keep_budget {A B : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (hw : 1000*w ≤ (A : ℝ)) (hs : (A : ℝ) ≤ B + 1000 * a) :
    1000*max 0 (w-a) ≤ (B : ℝ) := by
  rw [mul_max_of_nonneg _ _ (by norm_num)]
  exact max_le (by simp) (by linarith)

private theorem spend {A B : ℕ} {a : ℝ}
    (hw : 1 < w) (ha : a ≤ 2) (hs : (A : ℝ) ≤ B + 1000*a) :
    (A : ℝ) + debit (max 0 (w-a)) ≤ B + debit w := by
  unfold debit
  rw [ite_eq_left (by linarith : 0 < w)]
  split
  · have h : 0 < w - a := by
      rename_i h
      exact lt_of_not_ge (fun he => h.not_ge (max_le le_rfl he))
    rw [max_eq_right h.le]
    linarith
  linarith

private theorem odd_mod_two {i j : ℕ} (hi : i < 2) (hj : j < 2) (hne : i ≠ j)
    {v : ℤ} (hv : v % 2 = 1) : (i : ℤ) + v ≡ j [ZMOD 2 ^ 1] := by
  rw [pow_one, Int.ModEq]
  omega

private theorem other_mod_four {i j e : ℕ} (hi : i < 4) (hj : j < 4) (hne : i ≠ j)
    {v z : ℤ} (hv : v % 2 = 1) (hz : (v + z) % 4 = 0) (he : (e : ℤ) = z % 4)
    (heq : j ≠ (i + e) % 4) (ho : ((i : ℤ) + v) % 4 ≠ ↑j % 4) :
    ((i : ℤ) + 2 * v) % 4 = ↑j % 4 := by
  have hk : (v % 4 = 1 ∧ e = 3) ∨ (v % 4 = 3 ∧ e = 1) := by
    have hv' : v % 4 = 1 ∨ v % 4 = 3 := by
      have h := ((Int.mod_modEq v 4).of_dvd (by decide : (2 : ℤ) ∣ 4)).eq
      omega
    rw [Int.add_emod] at hz
    omega
  rw [Int.add_emod] at ho
  rw [Int.add_emod, Int.mul_emod]
  rcases hk with ⟨hk,rfl⟩ | ⟨hk,rfl⟩ <;> rw [hk] at ho ⊢ <;> omega

private theorem off_one (hw : 0 < w) (hw' : 1000*w ≤ (score s : ℝ))
    (h : edge s v t) (hv : v % 2 = 1) (h₁ : score s ≤ score t + 1414)
    (h₂ : w ≤ 1 ∨ score s ≤ score t + 1000)
    {i j : ℕ} (hi : i ∈ cube 1) (hj : j ∈ cube 1) (hij : i ≠ j) :
    ∃ t v, Path edge 1 s t v ∧ (i : ℤ) + v ≡ j [ZMOD 2 ^ 1] ∧
      (score s : ℝ) + debit (max 0 (w-1)) ≤ score t + debit w ∧
      1000*max 0 (w-1) ≤ (score t : ℝ) := by
  refine ⟨t,v,.one h,?_,?_⟩
  · have hi' : i < 2 := mem_range.mp hi
    have hj' : j < 2 := mem_range.mp hj
    rw [pow_one, Int.ModEq]
    omega
  rcases le_or_gt w 1 with hs | hs
  · have ha : (score s : ℝ) ≤ score t + 1414 := by exact_mod_cast h₁
    rw [max_eq_left (by linarith : w-1 ≤ 0)]
    simp only [debit, ite_eq_right (lt_irrefl _), ite_eq_left hw, mul_zero]
    exact ⟨by linarith, by positivity⟩
  have ha : (score s : ℝ) ≤ score t + 1000 * 1 := by
    rw [mul_one]
    exact_mod_cast h₂.resolve_left (not_le.mpr hs)
  exact ⟨spend hs (by norm_num) ha, keep_budget (by norm_num) hw' ha⟩

private theorem off_two {d e i j : ℕ}
    (hw : 1 < w) (hw' : 1000*w ≤ (score s : ℝ))
    (h : edge s v t) (hv : v % 2 = 1) (h' : edge s z u)
    (hz : (v+z)%4 = 0) (hd : d ≤ 661) (he : (e : ℤ) = z % 4)
    (hl : score s ≤ score t + costLo d) (hh : score s ≤ score u + costHi d)
    (hi : i ∈ cube 2) (hj : j ∈ cube 2) (hij : i ≠ j) :
    ∃ t v, Path edge 2 s t v ∧ (i : ℤ) + v ≡ j [ZMOD 2 ^ 2] ∧
      (score s : ℝ) + debit (max 0 (w-cost 2 d e i j)) ≤ score t + debit w ∧
      1000*max 0 (w-cost 2 d e i j) ≤ (score t : ℝ) := by
  have hi' : i < 4 := mem_range.mp hi
  have hj' : j < 4 := mem_range.mp hj
  have he' := cost_edge (e := e) (b := 2) hd hij
  suffices ∃ t v, Path edge 2 s t v ∧ (i : ℤ) + v ≡ j [ZMOD 2 ^ 2] ∧
      (score s : ℝ) ≤ score t + 1000 * cost 2 d e i j by
    obtain ⟨t,v,hv,hj,hc⟩ := this
    exact ⟨t,v,hv,hj,spend hw he'.2 hc,keep_budget (by linarith [he'.1]) hw' hc⟩
  by_cases heq : j = (i+e)%4
  · refine ⟨u, z, ?_, ?_, ?_⟩
    · simpa only [mul_zero, add_zero] using Path.take h' (Path.empty edge 1 u)
    · change ((i:ℤ)+z)%4 = ↑j%4
      omega
    have hr : (score s : ℝ) ≤ score u + (costHi d : ℝ) := by exact_mod_cast hh
    simp only [cost, ite_eq_right hij, ite_eq_right (by decide : ¬(2:ℕ) = 1), ite_eq_left heq]
    linarith
  have hr : (score s : ℝ) ≤ score t + (costLo d : ℝ) := by exact_mod_cast hl
  have ht : (score s : ℝ) ≤ score t + 1000 * cost 2 d e i j := by
    simp only [cost, ite_eq_right hij, ite_eq_right (by decide : ¬(2:ℕ) = 1), ite_eq_right heq]
    linarith
  by_cases hodd : ((i : ℤ) + v)%4 = ↑j%4
  · exact ⟨t, v, by simpa using Path.take h (Path.empty edge 1 t), hodd, ht⟩
  refine ⟨t, 2*v, (Path.one h).skip, ?_, ht⟩
  exact other_mod_four hi' hj' hij hv hz he heq hodd

def Choice (edge : S → ℤ → S → Prop) (score : S → ℕ)
    (s : S) (w : ℝ) (b d e : ℕ) : Prop :=
  ∀ i ∈ cube b, ∀ j ∈ cube b,
    ∃ t v, Path edge b s t v ∧ (i : ℤ) + v ≡ j [ZMOD 2 ^ b] ∧
      (score s : ℝ) + debit (max 0 (w-cost b d e i j)) ≤ score t + debit w ∧
      1000*max 0 (w-cost b d e i j) ≤ (score t : ℝ)

private theorem Choice.diag {d e i : ℕ} (hw : 0 < w) (hw' : 1000*w ≤ (score s : ℝ)) :
    ∃ t v, Path edge b s t v ∧ (i : ℤ) + v ≡ i [ZMOD 2 ^ b] ∧
      (score s : ℝ) + debit (max 0 (w-cost b d e i i)) ≤ score t + debit w ∧
      1000*max 0 (w-cost b d e i i) ≤ (score t : ℝ) := by
  rw [show cost b d e i i = 0 by simp [cost], sub_zero, max_eq_right hw.le]
  exact ⟨s,0,.empty _ _ _,by rw [add_zero],le_rfl,hw'⟩

theorem Offers.choose_step (h : Offers edge score) (hw : 0 < w)
    (hw' : 1000*w ≤ (score s : ℝ)) :
    ∃ b d e : ℕ, (b = 1 ∨ b = 2) ∧ d ≤ 661 ∧ (e = 1 ∨ e = 3) ∧ Choice edge score s w b d e := by
  have hs : 0 < score s := by exact_mod_cast (show 0 < (score s : ℝ) by linarith)
  obtain ⟨t,v,ht,hv,h1,h2⟩ := h s hs
  by_cases hcase : w ≤ 1 ∨ score s ≤ score t + 1000
  · refine ⟨1,0,1,.inl rfl,by decide,.inl rfl,?_⟩
    intro i hi j hj
    by_cases hjj : i = j
    · subst j
      exact Choice.diag hw hw'
    simp only [cost, ite_eq_right hjj, ite_eq_left rfl]
    exact off_one hw hw' ht hv h1 hcase hi hj hjj
  obtain ⟨u,z,d,hu,hz,hd,hl,hh⟩ := h2.resolve_left (fun h => hcase (.inr h))
  let e := (z%4).toNat
  have he : (e : ℤ) = z%4 := Int.toNat_of_nonneg (by omega)
  refine ⟨2,d,e,.inr rfl,hd,by omega,?_⟩
  intro i hi j hj
  by_cases hij : i = j
  · subst j
    exact Choice.diag hw hw'
  exact off_two (lt_of_not_ge fun h => hcase (.inl h)) hw' ht hv hu hz hd he hl hh hi hj hij

/-- Spending w marks fits the current state. At the last cut, the
remaining group potential has lost at most 1000*w+1414. -/
theorem Offers.plan (h : Offers edge score) (m : ℕ) (hw : 0 ≤ w)
    (hw' : 1000*w ≤ (score s : ℝ)) : Plan m w (Reach edge score m s w) := by
  induction m using Nat.strong_induction_on generalizing s w with
  | h m ih =>
    rcases hw.eq_or_lt with rfl | hpos
    · exact .idle (fun _ _ => Reach.diag ..)
    by_cases hm : m ≤ 1
    · apply Plan.full
      intro i hi j hj
      by_cases hij : i = j
      · subst j; exact Reach.diag ..
      have hm1 : m = 1 := by
        by_contra hn
        have hm0 : m = 0 := by omega
        simp [cube, hm0] at hi hj
        omega
      subst m
      have hi' : i < 2 := mem_range.mp hi
      have hj' : j < 2 := mem_range.mp hj
      have hs : 0 < score s := by exact_mod_cast (show 0 < (score s : ℝ) by linarith)
      obtain ⟨t,v,ht,hv,h1,_⟩ := h s hs
      refine ⟨t,v,.one ht,?_,?_⟩
      · have hh : (score s : ℝ) ≤ score t + 1414 := by exact_mod_cast h1
        rw [debit, ite_eq_left hpos]
        linarith
      exact odd_mod_two hi' hj' hij hv
    obtain ⟨b,d,e,hb,hd,he,ha⟩ := h.choose_step hpos hw'
    have hmb : m-b < m := by omega
    have hm' : m = m-b+b := by omega
    rw [hm']
    apply Plan.branch hb hd he hpos.le
    intro i hi j hj
    obtain ⟨t,v,hv,hcong,hdebit,hscore⟩ := ha i hi j hj
    exact step_plan hv hcong hdebit (ih (m-b) hmb (le_max_left _ _) hscore)

end CollatzLocal.Narrow.LiftReplay
end
