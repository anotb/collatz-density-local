module
public import D37SeedMask
public import Level.Five.Filters

/-! A one-sided accounting of discarded forecasts. At an intermediate
precision, charge a lost nonnegative part once, at its own conditional mean. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation
open Finset _root_.CollatzLocal.Five CollatzPosDens
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000

abbrev Z := ResidueGroup 1560
abbrev Forecast := Z → ℝ

def native (f : Forecast) := proj 37 f (↑address)
def variance (f : Forecast) := native (fun z => f z^2)

def Account (m n : ℕ) (f g : Forecast) (E B : ℝ) : Prop :=
  ∃ x r : Forecast, proj n x = x ∧ proj m x = 0 ∧
    variance x ≤ E ∧ native r ≤ B ∧
    (∀ z, 0 ≤ r z) ∧ (∀ z, proj m f z + x z ≤ proj n g z + r z)

variable {m n k : ℕ} {f g l x y : Forecast} {a b c d : ℝ}

theorem native_add (x y : Forecast) : native (fun z => x z+y z) = native x + native y := by
  rw [native,native,native,proj_add]
theorem native_sub (x y : Forecast) : native (fun z => x z-y z) = native x - native y := by
  rw [native,native,native,proj_sub]
theorem native_proj (hm : 37 ≤ m) (x : Forecast) : native (proj m x) = native x := by
  rw [native,native,proj_coarser hm]
theorem native_zero : native 0 = 0 := proj_const_apply 37 0 _
theorem variance_zero : variance 0 = 0 := by
  simp only [variance,Pi.zero_apply,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
  exact native_zero

theorem separate (hm : 37 ≤ m) (hx : proj m x = x) (hy : proj m y = 0) :
    variance (fun z => x z + y z) = variance x + variance y := by
  have hh : native (fun z => y z * x z) = 0 := by
    rw [← native_proj hm, proj_mul_of_fixed y hx,hy]
    simp only [Pi.zero_apply,zero_mul]
    exact native_zero
  have he : (fun z => (x z+y z)^2) =
      fun z => x z^2 + y z^2 + (y z*x z + y z*x z) := by funext;ring
  rw [variance,he,native_add,native_add,native_add,hh,add_zero,add_zero]
  rfl

theorem Account.add (hk : k ≤ m) (hm : 37 ≤ m) (hn : m ≤ n)
    (h : Account k m f g a b) (h' : Account m n g l c d) :
    Account k n f l (a+c) (b+d) := by
  obtain ⟨x,r,hx,hx',he,hr,hp,ho⟩ := h
  obtain ⟨y,s,hy,hy',he',hr',hp',ho'⟩ := h'
  refine ⟨fun z => x z+y z,fun z => r z+s z,?_,?_,?_,?_,
    fun z => add_nonneg (hp z) (hp' z),fun z => ?_⟩
  · rw [proj_add,proj_of_fixed_of_le hn hx,hy]
  · rw [proj_add,hx',proj_zero_of_le hk hy']
    funext z
    simp only [Pi.zero_apply,add_zero]
  · rw [separate hm hx hy']
    exact add_le_add he he'
  · rw [native_add]
    exact add_le_add hr hr'
  linarith only [ho z,ho' z]

theorem retain (hm : 37 ≤ m) (hn : m ≤ n) (h : ∀ z, g z ≤ f z) :
    Account m n f g (variance (detail m n g)) (native f-native g) := by
  refine ⟨detail m n g,proj m (fun z => f z-g z),proj_detail_eq hn le_rfl _,
    proj_detail_zero le_rfl hn _,le_rfl,?_,proj_nonneg m (fun z => sub_nonneg.mpr (h z)),?_⟩
  · rw [native_proj hm,native_sub]
  intro z
  rw [detail,proj_sub_apply]
  linarith

theorem unchanged (m : ℕ) (f : Forecast) : Account m m f f 0 0 := by
  refine ⟨0,0,proj_const m 0,proj_const m 0,variance_zero.le,native_zero.le,
    fun _ => le_rfl,fun _ => le_rfl⟩

def bill (q : ℕ → ℕ) (F : ℕ → Forecast) (i : ℕ) :=
  variance (detail (q i) (q (i+1)) (F (i+1)))

theorem projected_chain (q : ℕ → ℕ) (F : ℕ → Forecast) (r : ℕ)
    (hq : 37 ≤ q 0) (hq' : ∀ i<r, q i ≤ q (i+1))
    (hf : ∀ i<r, ∀ z, F (i+1) z ≤ F i z) :
    q 0 ≤ q r ∧ Account (q 0) (q r) (F 0) (F r) (∑ i ∈ range r, bill q F i)
       (native (F 0)-native (F r)) := by
  induction r with
  | zero => rw [sum_range_zero,sub_self]; exact ⟨le_rfl,unchanged _ _⟩
  | succ r ih =>
    obtain ⟨hm,h⟩ := ih (fun i hi => hq' i (by omega)) (fun i hi => hf i (by omega))
    have hn := hq' r (by omega)
    have hh := h.add hm (hq.trans hm) hn (retain (hq.trans hm) hn (hf r (by omega)))
    rw [sub_add_sub_cancel] at hh
    rw [sum_range_succ]
    exact ⟨hm.trans hn,hh⟩

theorem corrected (h : Account m 1560 f g a b) (hfg : ∀ z, g z ≤ f z)
    (hl : ∀ z, l z ≤ g z) : Account m 1560 l l a (b+(native g-native l)) := by
  obtain ⟨x,r,hx,hz,he,hr,hp,ho⟩ := h
  refine ⟨x,fun z => r z+(g z-l z),hx,hz,he,?_,fun z => add_nonneg (hp z)
    (sub_nonneg.mpr (hl z)),fun z => ?_⟩
  · rw [native_add,native_sub]
    exact add_le_add_left hr _
  have hm := proj_mono m (fun z => (hl z).trans (hfg z)) z
  specialize ho z
  rw [proj_self] at ho ⊢
  linarith only [ho,hm]

#print axioms separate
#print axioms projected_chain
#print axioms corrected
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation
end
