module
public import D37PassBase
public import Mathlib.Tactic.Abel
public import Mathlib.RingTheory.Coprime.Lemmas
public import Level.Five.GateNarrowProfileBase


public import Mathlib.Data.Int.ModEq
public import Level.Five.GateNarrowLiftMixed
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section



/-! A weighted form of the different-summand Plünnecke estimate. -/
open Finset Filter
open scoped Pointwise
namespace CollatzLocal.Narrow.DensityRoute.Port.Pass.WeightedLift
open CollatzLocal.Narrow.LiftReplay
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {A T : Finset G} {f : G → ℝ} {r : ℕ} {B : Fin r → Finset G}

def Grows (A T : Finset G) (r : ℕ) (f : G → ℝ) : Prop :=
  ∀ X ⊆ A, (∑ x ∈ X, f x ^ r) ≤ ((X + T).card : ℝ)

private theorem across (h : Grows A T r f) {X Y : Finset (G × G)} (g : G → ℝ)
    (hg : ∀ z, 0 ≤ g z)
    (hx : ∀ p ∈ X, p.1 ∈ A)
    (hy : ∀ p ∈ X, ∀ t ∈ T, (p.1 + t, p.2) ∈ Y) :
    (∑ p ∈ X, f p.1 ^ r * g p.2) ≤ ∑ p ∈ Y, g p.2 := by
  let V := (X ∪ Y).image Prod.snd
  have h₁ : ∀ p ∈ X, p.2 ∈ V := fun p hp => mem_image_of_mem _ (mem_union_left _ hp)
  have h₂ : ∀ p ∈ Y, p.2 ∈ V := fun p hp => mem_image_of_mem _ (mem_union_right _ hp)
  rw [← sum_fiberwise_of_maps_to (g := Prod.snd) h₁, ← sum_fiberwise_of_maps_to (g := Prod.snd) h₂]
  apply sum_le_sum
  intro z _
  let S := X.filter fun p => p.2 = z
  let D := Y.filter fun p => p.2 = z
  have hs : S.image Prod.fst ⊆ A := by
    rintro _ hh
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hh
    exact hx _ (mem_filter.mp hp).1
  have hinj : Set.InjOn Prod.fst (↑S : Set (G × G)) := by
    exact fun p hp q hq e => Prod.ext e ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  have hcard : (S.image Prod.fst + T).card ≤ D.card := by
    apply card_le_card_of_injOn fun a => (a,z)
    · intro a ha
      obtain ⟨x,hx,t,ht,rfl⟩ := mem_add.mp ha
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨(mem_filter.mp hp).2 ▸ hy p (mem_filter.mp hp).1 t ht, rfl⟩
    · exact fun _ _ _ _ e => (Prod.mk.inj e).1
  calc
    _ = (∑ x ∈ S.image Prod.fst, f x ^ r) * g z := by
      rw [sum_image hinj,sum_mul]
      exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
    _ ≤ (D.card : ℝ) * g z := mul_le_mul_of_nonneg_right
      ((h _ hs).trans (Nat.cast_le.mpr hcard)) (hg z)
    _ = _ := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]

theorem Grows.square (h : Grows A T r f) (hf : ∀ x, 0 ≤ f x) :
    Grows (A ×ˢ A) (T ×ˢ T) r (fun p => f p.1 * f p.2) := by
  intro X hX
  let Y := X + (T ×ˢ (0 : Finset G))
  let Z := X + T ×ˢ T
  have h₁ : (∑ p ∈ X, (f p.1 * f p.2)^r) ≤ ∑ p ∈ Y, f p.2 ^ r := by
    simp only [mul_pow]
    exact across h (fun z => f z ^ r) (fun z => pow_nonneg (hf z) _)
      (fun p hp => (mem_product.mp (hX hp)).1)
      (fun p hp t ht => mem_add.mpr ⟨p,hp,(t,0),mem_product.mpr ⟨ht,zero_mem_zero⟩, by ext <;> simp⟩)
  have h₂ := across h (X := Y.image Prod.swap) (Y := Z.image Prod.swap)
    (fun _ => 1) (fun _ => zero_le_one) (by
      intro p hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      obtain ⟨x,hx,t,ht,rfl⟩ := mem_add.mp hq
      have he := mem_zero.mp (mem_product.mp ht).2
      simpa [he] using (mem_product.mp (hX hx)).2) (by
      intro p hp t ht
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      obtain ⟨x,hx,v,hv,rfl⟩ := mem_add.mp hq
      have he := mem_zero.mp (mem_product.mp hv).2
      exact mem_image.mpr ⟨x+(v.1,t), mem_add.mpr ⟨x,hx,(v.1,t),
        mem_product.mpr ⟨(mem_product.mp hv).1,ht⟩,rfl⟩, by ext <;> simp [he]⟩)
  have hs : Function.Injective (@Prod.swap G G) := Function.LeftInverse.injective
    (g := Prod.swap) (fun _ => rfl)
  rw [sum_image hs.injOn, sum_image hs.injOn] at h₂
  exact h₁.trans (by simpa [Z] using h₂)

private theorem paired_sum (s : Finset (Fin r)) (D : Fin r → Finset G) :
    (∑ i ∈ s, D i ×ˢ D i) = (∑ i ∈ s, D i) ×ˢ (∑ i ∈ s, D i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, sum_empty]
    ext p
    simp only [Finset.mem_zero,mem_product,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, ih, product_add_product_comm]

variable {ι : Type} [Fintype ι]

/-- A finite set of possible weights costs at most its cardinality. -/
private theorem rough (ha : A.Nonempty) (hb : ∀ i, (B i).Nonempty)
    (hf : ∀ x, 0 ≤ f x) (h : Grows A (∑ i, B i) r f)
    {κ : Type} [Fintype κ] [DecidableEq κ] (code : G → κ)
    (same : ∀ x ∈ A, ∀ y ∈ A, code x = code y → f x = f y) :
    (∑ x ∈ A, f x)^r ≤ (Fintype.card κ : ℝ)^r * ∏ i, ((A + B i).card : ℝ) := by
  let S (t : κ) := A.filter fun x => code x = t
  let a (t : κ) := ∑ x ∈ S t, f x
  obtain ⟨x,hx⟩ := ha
  obtain ⟨t,_,ht⟩ := exists_max_image univ a ⟨code x,mem_univ _⟩
  have hsum : ∑ y ∈ A, f y ≤ (Fintype.card κ : ℝ) * a t := by
    rw [← sum_fiberwise_of_maps_to (g := code) (fun x _ => mem_univ (code x))]
    exact (sum_le_sum ht).trans_eq (by simp [nsmul_eq_mul])
  have hat : a t ^ r ≤ ∏ i, ((A + B i).card : ℝ) := by
    by_cases ht0 : a t = 0
    · have hn : 0 < (∏ i, (A + B i).card : ℕ) :=
        prod_pos (fun i _ => ((show A.Nonempty from ⟨x,hx⟩).add (hb i)).card_pos)
      have hone : (1 : ℝ) ≤ ∏ i, ((A + B i).card : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hn
      exact (pow_le_one₀ (show 0 ≤ a t by rw [ht0]) (show a t ≤ 1 by rw [ht0];norm_num)).trans hone
    have hs : (S t).Nonempty := by
      by_contra! he
      exact ht0 (by simp [a,he])
    obtain ⟨u,hu⟩ := hs
    have hu' (v : G) (hv : v ∈ S t) : f v = f u :=
      same _ (mem_filter.mp hv).1 _ (mem_filter.mp hu).1
        ((mem_filter.mp hv).2.trans (mem_filter.mp hu).2.symm)
    have hh : Mixed.ExpandsBy (S t) (∑ i, B i) (f u ^ r) := by
      intro X hX
      have ht' := h X (hX.trans (filter_subset _ _))
      rw [sum_congr rfl (g := fun _ => f u ^ r)
        (fun v hv => congrArg (· ^ r) (hu' v (hX hv))),sum_const,nsmul_eq_mul,mul_comm] at ht'
      exact ht'
    have hbound := Mixed.bound (show (S t).Nonempty from ⟨u,hu⟩) hb (pow_nonneg (hf u) r) hh
    have he : a t = f u * (S t).card := by
      unfold a
      rw [sum_congr rfl (g := fun _ => f u) hu',sum_const,nsmul_eq_mul,mul_comm]
    rw [he,mul_pow]
    have hc : (∏ i, (S t + B i).card) ≤ ∏ i, (A + B i).card := by
      exact Finset.prod_le_prod (fun i _ =>
        card_le_card (add_subset_add (filter_subset _ _) (Subset.refl _)))
    exact hbound.trans (by exact_mod_cast hc)
  exact (pow_le_pow_left₀ (sum_nonneg fun x _ => hf x) hsum r).trans
    (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hat (by positivity))

/-- After squaring, store only the counts of the original weight types. -/
private theorem amplify (n : ℕ) (ha : A.Nonempty) (hb : ∀ i, (B i).Nonempty)
    (hf : ∀ x, 0 ≤ f x) (h : Grows A (∑ i, B i) r f)
    (d : ℕ) (w : ι → ℝ) (c : G → ι → ℕ)
    (hc : ∀ x i, c x i ≤ d) (hw : ∀ x ∈ A, f x = ∏ i, w i ^ c x i) :
    ((∑ x ∈ A, f x)^r)^(2^n) ≤
      ((d : ℝ) * 2^n + 1)^(Fintype.card ι*r) * (∏ i, ((A+B i).card : ℝ))^(2^n) := by
  classical
  induction n generalizing G d with
  | zero =>
    let code : G → ι → Fin (d+1) := fun x i => ⟨c x i, Nat.lt_succ_of_le (hc x i)⟩
    have hs : ∀ x ∈ A, ∀ y ∈ A, code x = code y → f x = f y := by
      intro x hx y hy he
      rw [hw x hx,hw y hy]
      have he' : c x = c y := funext fun i => congrArg Fin.val (congrFun he i)
      rw [he']
    have hh := rough ha hb hf h code hs
    simpa only [pow_zero,pow_one,mul_one,Fintype.card_fun,Fintype.card_fin,
      Nat.cast_pow,Nat.cast_add,Nat.cast_one,pow_mul] using hh
  | succ n ih =>
    have hsq : Grows (A ×ˢ A) (∑ i, B i ×ˢ B i) r (fun p => f p.1 * f p.2) := by
      rw [paired_sum]
      exact h.square hf
    have hstep := ih (ha.product ha) (fun i => (hb i).product (hb i))
      (fun p => mul_nonneg (hf p.1) (hf p.2)) hsq (d+d)
      (fun p i => c p.1 i + c p.2 i) (fun p i => Nat.add_le_add (hc _ _) (hc _ _)) (by
        intro p hp
        rw [hw p.1 (mem_product.mp hp).1,hw p.2 (mem_product.mp hp).2]
        simp only [pow_add,prod_mul_distrib])
    have hsum : (∑ p ∈ A ×ˢ A, f p.1 * f p.2) = (∑ x ∈ A, f x)^2 := by
      rw [sum_product,pow_two]
      simp only [← mul_sum, ← sum_mul]
    simp only [hsum, product_add_product_comm, card_product, Nat.cast_mul, prod_mul_distrib,
      Nat.cast_add] at hstep
    rw [← pow_two (∏ i, ((A + B i).card : ℝ)),
      show ((∑ x ∈ A, f x)^2)^r = ((∑ x ∈ A, f x)^r)^2 by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 r],
      ← pow_mul _ 2 (2^n),← pow_mul _ 2 (2^n)] at hstep
    rw [pow_succ' (2:ℕ),pow_succ' (2:ℝ)]
    rw [show ((d:ℝ)+d)*2^n = d*(2*2^n) by ring] at hstep
    exact hstep

private theorem remove {a b : ℝ} (k : ℕ) (hb : 0 < b)
    (h : ∀ n : ℕ, a ^ (2^n) ≤ ((2:ℝ)^n+1)^k * b^(2^n)) : a ≤ b := by
  by_contra! hgt
  have hr : 1 < a / b := (one_lt_div hb).mpr hgt
  have hlim := (tendsto_pow_const_div_const_pow_of_one_lt k hr).const_mul ((2:ℝ)^k)
  rw [mul_zero] at hlim
  obtain ⟨n,hn⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds zero_lt_one))
  have hsmall := hn (2^n) Nat.lt_two_pow_self.le
  simp only [Nat.cast_pow, Nat.cast_ofNat, ← mul_div_assoc, ← mul_pow] at hsmall
  have hlin : (2:ℝ)^n + 1 ≤ 2 * 2^n := by linarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := n)]
  have hp := ((div_lt_one (by positivity : 0 < (a/b)^(2^n))).mp hsmall)
  have hineq := (pow_le_pow_left₀ (by positivity) hlin k).trans_lt hp
  rw [div_pow, lt_div_iff₀ (by positivity)] at hineq
  exact hineq.not_ge (h n)

/-- Nonuniform expansion on every subset, paid for by the individual sumsets. -/
theorem bound (ha : A.Nonempty) (hb : ∀ i, (B i).Nonempty)
    (hf : ∀ x, 0 ≤ f x) (h : Grows A (∑ i, B i) r f) :
    (∑ x ∈ A, f x)^r ≤ ∏ i, ((A + B i).card : ℝ) := by
  classical
  refine remove (Fintype.card (↥A)*r) ?_ ?_
  · exact prod_pos fun i _ => by exact_mod_cast (ha.add (hb i)).card_pos
  intro n
  have hfact : ∀ x ∈ A, f x = ∏ i : ↥A, f i ^ (if (i : G) = x then 1 else 0 : ℕ) := by
    intro x hx
    rw [prod_eq_single (⟨x,hx⟩ : ↥A)]
    · simp
    · intro i _ hi
      have hne : (i:G) ≠ x := fun he => hi (Subtype.ext he)
      simp [hne]
    · simp
  simpa only [Nat.cast_one, one_mul] using
    amplify n ha hb hf h 1 (fun i : ↥A => f i)
      (fun x i => if (i : G) = x then 1 else 0) (fun _ _ => by split <;> omega) hfact

#print axioms Grows.square
#print axioms bound
end CollatzLocal.Narrow.DensityRoute.Port.Pass.WeightedLift




/-! A lift may repeat each ternary residue at most D times.
The expansion assumption concerns whole preimages of subsets. -/
namespace CollatzLocal.Narrow.DensityRoute.Port.Pass.WeightedLift
open Finset
open scoped Pointwise
variable {G J : Type} [AddCommGroup G] [DecidableEq G] {A : Finset G}
    {U : Finset J} {prj : J → G} {r D : ℕ} {B : Fin (r+1) → Finset G} {w : J → ℝ}

/-- High-window transfer with a single lift multiplicity bound. -/
theorem projected_bound
    (ha : A.Nonempty) (hb : ∀ i, (B i).Nonempty)
    (hd : 0 < D) (hu : ∀ z ∈ U, prj z ∈ A) (hw : ∀ z ∈ U, 0 ≤ w z)
    (count : ∀ x ∈ A, (U.filter (fun z => prj z = x)).card ≤ D)
    (expand : ∀ X ⊆ A, (∑ z ∈ U.filter (fun z => prj z ∈ X), w z ^ (r+1)) ≤
      (D : ℝ) * (X + ∑ i, B i).card) :
    ((∑ z ∈ U, w z) / (D : ℝ))^(r+1) ≤ ∏ i, ((A + B i).card : ℝ) := by
  classical
  let S (x : G) := U.filter fun z => prj z = x
  let f (x : G) := (∑ z ∈ S x, w z)/(D : ℝ)
  have hpos : 0 < (D:ℝ) := by exact_mod_cast hd
  have hf (x : G) : 0 ≤ f x := div_nonneg
    (sum_nonneg (fun z hz => hw z (mem_filter.mp hz).1)) hpos.le
  have upper (x : G) (hx : x ∈ A) :
      f x ^ (r+1) ≤ (∑ z ∈ S x, w z ^ (r+1))/(D:ℝ) := by
    have hn : ∀ z ∈ S x, 0 ≤ w z := fun z hz => hw _ (mem_filter.mp hz).1
    have hsh : ((S x).card:ℝ) ≤ D := by exact_mod_cast count x hx
    unfold f
    rw [div_pow,pow_succ (D:ℝ),← div_div]
    apply div_le_div_of_nonneg_right _ hpos.le
    apply (div_le_iff₀ (pow_pos hpos r)).mpr
    rw [mul_comm]
    exact (pow_sum_le_card_mul_sum_pow hn r).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hsh r)
        (sum_nonneg (fun z hz => pow_nonneg (hn _ hz) _)))
  have grows : Grows A (∑ i, B i) (r+1) f := by
    intro X hX
    refine (sum_le_sum (fun x hx => upper x (hX hx))).trans ?_
    rw [← sum_div]
    apply (div_le_iff₀ hpos).mpr
    rw [mul_comm]
    have hprj : ∀ z ∈ U.filter (fun z => prj z ∈ X), prj z ∈ X :=
      fun z hz => (mem_filter.mp hz).2
    have h := expand X hX
    rw [← sum_fiberwise_of_maps_to hprj] at h
    refine le_trans (le_of_eq ?_) h
    apply sum_congr rfl
    intro x hx
    have he : S x = (U.filter (fun z => prj z ∈ X)).filter (fun z => prj z = x) := by
      ext z
      simp only [S,mem_filter]
      exact ⟨fun h => ⟨⟨h.1,h.2.symm ▸ hx⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
    rw [he]
  have hh := bound ha hb hf grows
  rw [← sum_fiberwise_of_maps_to hu, sum_div]
  exact hh

#print axioms projected_bound
end CollatzLocal.Narrow.DensityRoute.Port.Pass.WeightedLift


end

/-! High-window transfer via weighted Plünnecke on a lifted cube. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Pass
open Finset Real

open scoped Pointwise
variable {G : Type} [AddCommGroup G] [DecidableEq G] {L Z : Finset ℤ} {a m : ℕ}
    {prj : ℤ → G} {A : Finset G} {r D : ℕ} {B : Fin (r+1) → Finset G}
    {w : ℕ → ℝ} {R : ℝ}

theorem cost_terminal (hl : ∀ z ∈ L, rem m z = z) (a : ℕ) (w : ℕ → ℝ) :
    (∑ u ∈ L.image (rem a), cost L a m m (fun j => (j:ℝ) * w j) u) =
      ∑ z ∈ L, w (fib L a (rem a z)).card := by
  rw [← split_const L a (fun u => w (fib L a u).card)]
  apply sum_congr rfl
  intro u hu
  have he : (((fib L a u).image (rem m)).filter fun v => 0 < (fib L m v).card) =
      fib L a u := by
    ext z
    constructor
    · intro hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp (mem_filter.mp hz).1
      rw [hl _ (fib_sub hy)]
      exact hy
    · intro hz
      have hh := hl z (fib_sub hz)
      exact mem_filter.mpr ⟨mem_image.mpr ⟨z,hz,hh⟩,
        card_pos.mpr ⟨z,mem_filter.mpr ⟨fib_sub hz,hh⟩⟩⟩
  unfold cost
  rw [Nat.sub_self, pow_zero, sum_range_one, he]

theorem cost_high (ha : A.Nonempty) (hb : ∀ i, (B i).Nonempty) (hd : 0 < D)
    (hl : ∀ z ∈ L, rem m z = z) (hz : L ⊆ Z) (hu : ∀ z ∈ L, prj z ∈ A)
    (hw : ∀ j, 0 ≤ w j) (hmono : Antitone w)
    (count : ∀ x : G, (Z.filter (fun z => prj z = x)).card ≤ D)
    (expand : ∀ u : ℤ, ∀ S ⊆ fib L a u, (S.card : ℝ) * (w S.card)^(r+1) ≤
      ((fib Z a u).filter fun z => prj z ∈ (S.image prj) + ∑ i, B i).card)
    (hR : 0 ≤ R)
    (price : (∏ i, ((A + B i).card : ℝ)) ≤ (R * L.card / D)^(r+1)) :
    (∑ u ∈ L.image (rem a), cost L a m m (fun j => (j:ℝ) * w j) u) ≤ R * L.card := by
  let weight := fun z : ℤ => w (fib L a (rem a z)).card
  have ex (X : Finset G) (_hX : X ⊆ A) :
      (∑ z ∈ L.filter (fun z => prj z ∈ X), weight z ^ (r+1)) ≤
        (D:ℝ) * (X + ∑ i, B i).card := by
    let Y := X + ∑ i, B i
    let U := L.filter fun z => prj z ∈ X
    let V := Z.filter fun z => prj z ∈ Y
    have hprj : ∀ z ∈ V, prj z ∈ Y := fun _ hz => (mem_filter.mp hz).2
    have totalV : (V.card:ℝ) ≤ (D:ℝ) * Y.card := by
      have aux := sum_fiberwise_of_maps_to (g:=prj) hprj (fun _ => (1:ℝ))
      rw [sum_const,nsmul_eq_mul,mul_one] at aux
      rw [← aux,mul_comm,← nsmul_eq_mul,← sum_const]
      apply sum_le_sum
      intro x hx
      rw [sum_const,nsmul_eq_mul,mul_one]
      exact Nat.cast_le.mpr ((card_le_card (filter_subset_filter _ (filter_subset _ _))).trans
        (count x))
    refine le_trans ?_ totalV
    change (∑ z ∈ U, weight z ^ (r+1)) ≤ (V.card:ℝ)
    have hs : ∀ z ∈ U, rem a z ∈ Z.image (rem a) :=
      fun _ hz' => mem_image_of_mem _ (hz (mem_filter.mp hz').1)
    have ht : ∀ z ∈ V, rem a z ∈ Z.image (rem a) :=
      fun _ hz' => mem_image_of_mem _ (mem_filter.mp hz').1
    have hv := sum_fiberwise_of_maps_to ht (fun _ => (1:ℝ))
    rw [sum_const,nsmul_eq_mul,mul_one] at hv
    rw [← hv, ← sum_fiberwise_of_maps_to hs]
    apply sum_le_sum
    intro u _
    let S := fib U a u
    have hSL : S ⊆ fib L a u := filter_subset_filter _ (filter_subset _ _)
    have hSX : S.image prj ⊆ X := by
      rintro x hx
      obtain ⟨z,hz',rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp (fib_sub hz')).2
    calc
      _ ≤ ∑ _z ∈ S, (w S.card)^(r+1) := by
        apply sum_le_sum
        intro z hz'
        unfold weight
        rw [(mem_filter.mp hz').2]
        exact pow_le_pow_left₀ (hw _) (hmono (card_le_card hSL)) _
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul,mul_one]
        refine (expand u S hSL).trans (Nat.cast_le.mpr (card_le_card ?_))
        intro z hz'
        obtain ⟨hzu,hzY⟩ := mem_filter.mp hz'
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨fib_sub hzu,
          Finset.add_subset_add_right hSX hzY⟩,(mem_filter.mp hzu).2⟩
  have he := WeightedLift.projected_bound (prj:=prj) ha hb hd hu (w:=weight)
    (fun _ _ => hw _) (fun x _ =>
      (card_le_card (filter_subset_filter _ hz)).trans (count x)) ex
  have hd' : 0 < (D:ℝ) := by exact_mod_cast hd
  rw [cost_terminal hl]
  apply (div_le_div_iff_of_pos_right hd').mp
  exact le_of_pow_le_pow_left₀ (Nat.succ_ne_zero r) (by positivity) (he.trans price)

#print axioms cost_high

/-- Multiple copies of one shift alphabet only require its single-step cost. -/
theorem low_repeat {S T : Finset G} (r : ℕ) (ht : T.Nonempty)
    (hw : ∀ j, 0 ≤ w j) (hmono : Antitone w)
    (expand : ∀ X ⊆ S, (X.card : ℝ) * (w X.card)^(r+1) ≤
      (X + ∑ _i : Fin (r+1), T).card) :
    (S.card : ℝ) * w S.card ≤ (S + T).card := by
  by_cases hs : S = ∅
  · simp [hs]
  have h : WeightedLift.Grows S (∑ _i : Fin (r+1), T) (r+1) (fun _ => w S.card) := by
    intro X hx
    rw [sum_const,nsmul_eq_mul]
    exact le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hw _) (hmono (card_le_card hx)) _) (Nat.cast_nonneg _)) (expand X hx)
  have hb := WeightedLift.bound (B:=fun _ : Fin (r+1) => T)
    (nonempty_iff_ne_empty.mpr hs) (fun _ => ht) (fun _ => hw _) h
  rw [sum_const,nsmul_eq_mul, prod_const,card_univ,Fintype.card_fin] at hb
  exact le_of_pow_le_pow_left₀ (Nat.succ_ne_zero r) (Nat.cast_nonneg _) hb

theorem low_neighborhood {s : Finset ℤ} {T : Finset G} {nbr : ℤ → Finset ℤ}
    (r : ℕ) (ht : T.Nonempty) (hw : ∀ j, 0 ≤ w j) (hmono : Antitone w)
    (proj : ℤ → G) (hinj : Set.InjOn proj ↑s)
    (single : ∀ v ∈ s, ∀ t ∈ T, ∃ z ∈ nbr v, proj z = proj v + t)
    (expand : ∀ X ⊆ s.image proj, (X.card : ℝ) * (w X.card)^(r+1) ≤
      (X + ∑ _i : Fin (r+1), T).card) :
    (s.card : ℝ) * w s.card ≤ (s.biUnion nbr).card := by
  have h := low_repeat r ht hw hmono expand
  rw [card_image_of_injOn hinj] at h
  refine h.trans (Nat.cast_le.mpr (le_trans ?_ (card_image_le (f:=proj))))
  apply card_le_card
  intro x hx
  obtain ⟨y,hy,t,ht,rfl⟩ := mem_add.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  obtain ⟨z,hz,he⟩ := single v hv t ht
  exact mem_image.mpr ⟨z,mem_biUnion.mpr ⟨v,hv,hz⟩,he⟩

#print axioms low_neighborhood


end CollatzLocal.Narrow.DensityRoute.Port.Pass
end
end
/-! Signed lift interval counts and reconstruction of translates. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Pass
open Finset Real

variable {L C E : Finset ℤ} {P m W a b : ℕ} {c : ℤ} {A : Finset ℕ}
def residue (P : ℕ) (z : ℤ) := (z % (P:ℤ)).toNat
def index (P : ℕ) (c z : ℤ) := (z-c).toNat / P

theorem residue_int (hp : 0 < P) (z : ℤ) :
    (residue P z : ℤ) = z % (P:ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))

theorem located (hp : 0 < P) {x y : ℤ}
    (hx : c ≤ x) (hy : c ≤ y)
    (hr : residue P x = residue P y) (hi : index P c x = index P c y) : x = y := by
  have h1 : x % (P:ℤ) = y % (P:ℤ) := by rw [← residue_int hp,← residue_int hp,hr]
  have h2 : (x-c) % (P:ℤ) = (y-c) % (P:ℤ) := by
    rw [Int.sub_emod x,Int.sub_emod y,h1]
  have h3 : (x-c) / (P:ℤ) = (y-c) / (P:ℤ) := by
    have e := congrArg (fun k : ℕ => (k:ℤ)) hi
    simp only [index,Int.natCast_ediv,Int.toNat_of_nonneg (sub_nonneg.mpr hx),
      Int.toNat_of_nonneg (sub_nonneg.mpr hy)] at e
    exact e
  have h4 := Int.emod_add_mul_ediv (x-c) (P:ℤ)
  rw [h2,h3,Int.emod_add_mul_ediv] at h4
  omega

theorem labelled {ι : Type} [DecidableEq ι] {S : Finset ι} (label : ℤ → ι)
    (hp : 0 < P) (hw : ∀ z ∈ E, c ≤ z ∧ z < c + W)
    (ht : ∀ z ∈ E, label z ∈ S)
    (det : ∀ x ∈ E, ∀ y ∈ E, label x = label y → residue P x = residue P y) :
    E.card ≤ S.card * (W/P+1) := by
  rw [← card_range (W/P+1),← card_product]
  apply card_le_card_of_injOn (fun z : ℤ => (label z,index P c z))
  · intro z hz
    apply mem_product.mpr
    refine ⟨ht z hz, mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ?_))⟩
    have h := hw z hz
    omega
  · intro x hx y hy he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    exact located hp (hw _ hx).1 (hw _ hy).1 (det x hx y hy h₁) h₂

theorem labelled_bound {ι : Type} [DecidableEq ι] {S : Finset ι} (label : ℤ → ι)
    (hp : 0 < P) (hw : ∀ z ∈ E, c ≤ z ∧ z < c + W)
    (ht : ∀ z ∈ E, label z ∈ S)
    (det : ∀ x ∈ E, ∀ y ∈ E, label x = label y → residue P x = residue P y) :
    E.card * P ≤ S.card * (W+P) := by
  refine (Nat.mul_le_mul_right P (labelled label hp hw ht det)).trans ?_
  rw [Nat.mul_assoc, Nat.add_mul,Nat.one_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.div_mul_le_self W P) le_rfl)

theorem label_price {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    {S : Finset ι} {T : Finset κ} (r : ℤ → ι) (j : ℤ → κ)
    (hp : 0 < P) (hw : ∀ z ∈ E, c ≤ z ∧ z < c + W)
    (ht : ∀ z ∈ E, r z ∈ S ∧ j z ∈ T)
    (det : ∀ x ∈ E, ∀ y ∈ E, r x = r y → j x = j y → residue P x = residue P y) :
    E.card * P ≤ S.card * T.card * (W+P) := by
  rw [← card_product]
  exact labelled_bound (fun z => (r z,j z)) hp hw (fun z hz => mem_product.mpr (ht z hz))
    (fun x hx y hy h => det x hx y hy (Prod.mk.inj h).1 (Prod.mk.inj h).2)

def lift (A : Finset ℕ) (P W : ℕ) : Finset ℤ :=
  ((range W).image (fun x : ℕ => (x:ℤ))).filter (fun z => residue P z ∈ A)

theorem lift_mem {z : ℤ} :
    z ∈ lift A P W ↔ (0 ≤ z ∧ z < W) ∧ residue P z ∈ A := by
  simp only [lift,mem_filter]
  apply and_congr_left'
  constructor
  · intro h
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    exact ⟨by omega,by exact_mod_cast mem_range.mp hk⟩
  · intro h
    exact mem_image.mpr ⟨z.toNat,mem_range.mpr (by omega),Int.toNat_of_nonneg h.1⟩

theorem lift_fixed {z : ℤ} (hz : z ∈ lift A P (2^m)) : rem m z = z := by
  have hw := (lift_mem.mp hz).1
  exact Int.emod_eq_of_lt hw.1 (by exact_mod_cast hw.2)

theorem lift_upper (A : Finset ℕ) (W : ℕ) (hp : 0 < P) :
    (lift A P W).card * P ≤ A.card * (W+P) := by
  apply labelled_bound (residue P) (c:=0) hp
  · intro z hz
    simpa only [zero_add] using (lift_mem.mp hz).1
  · exact fun _ hz => (lift_mem.mp hz).2
  · exact fun _ _ _ _ e => e

theorem lift_lower (W : ℕ) (hp : 0 < P) (hA : A ⊆ range P) :
    A.card * (W/P) ≤ (lift A P W).card := by
  rw [← card_range (W/P),← card_product]
  let f (v : ℕ × ℕ) := v.1 + P * v.2
  have hr (v : ℕ × ℕ) (h : v ∈ A ×ˢ range (W/P)) : residue P (f v) = v.1 := by
    have hv := mem_range.mp (hA (mem_product.mp h).1)
    unfold residue f
    rw [← Int.natCast_emod,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hv,Int.toNat_natCast]
  apply card_le_card_of_injOn (fun v => (f v:ℤ))
  · intro v hv
    change (f v:ℤ) ∈ lift A P W
    rw [lift_mem,hr v hv]
    refine ⟨⟨by positivity,?_⟩,(mem_product.mp hv).1⟩
    have h1 := mem_range.mp (hA (mem_product.mp hv).1)
    have h2 := mem_range.mp (mem_product.mp hv).2
    have h3 := (Nat.mul_le_mul_left P (Nat.succ_le_of_lt h2)).trans (Nat.mul_div_le W P)
    rw [Nat.mul_succ] at h3
    exact_mod_cast (show f v < W by unfold f; omega)
  · intro v hv w hw he
    change (f v:ℤ) = (f w:ℤ) at he
    have eq1 : v.1 = w.1 := by rw [← hr v hv, ← hr w hw,he]
    have he' : f v = f w := by exact_mod_cast he
    unfold f at he'
    rw [eq1] at he'
    exact Prod.ext eq1 (Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel he'))

theorem lift_floor (W : ℕ) (hp : 0 < P) (hA : A ⊆ range P) :
    A.card * W ≤ (lift A P W).card * P + A.card * P := by
  have h := Nat.mul_le_mul_right P (lift_lower W hp hA)
  rw [Nat.mul_assoc] at h
  have hv : W ≤ W / P * P + P := by
    have e := Nat.mod_add_div W P
    have h' := Nat.mod_lt W hp
    rw [Nat.mul_comm] at e
    omega
  have e := Nat.mul_le_mul_left A.card hv
  rw [Nat.mul_add] at e
  exact e.trans (Nat.add_le_add h le_rfl)

/-- The same shift on the binary block can use distinct integer
translations for different preserved labels. -/
theorem move_labels {ι : Type} (label : ℤ → ι) {F : ℕ → ℝ}
    (nbr : ℤ → ℤ → Finset ℤ) (hab : a ≤ b)
    (expand : ∀ u ∈ L.image (rem a), ∀ S ⊆ (fib L a u).image (rem b),
      (2:ℝ)^(b-a) * F S.card ≤ (S.biUnion (nbr u)).card)
    (maps : ∀ u ∈ L.image (rem a), ∀ v ∈ (fib L a u).image (rem b),
      ∀ w ∈ nbr u v, rem a w = u ∧ ∃ d : ι → ℤ, ∀ z ∈ fib C b v,
        z + d (label z) ∈ E ∧ label (z+d (label z)) = label z ∧
          rem b (z+d (label z)) = w) :
    Move L C E a b F := by
  intro u hu S hs t ht
  refine (expand u hu S hs).trans (Nat.cast_le.mpr (card_le_card ?_))
  intro w hw
  obtain ⟨v,hv,hw⟩ := mem_biUnion.mp hw
  obtain ⟨hw,d,hd⟩ := maps u hu v (hs hv) w hw
  have hcard : (fib C b v).card ≤ (fib E b w).card := by
    apply card_le_card_of_injOn (fun z => z+d (label z))
    · exact fun z hz => mem_filter.mpr ⟨(hd z hz).1,(hd z hz).2.2⟩
    · intro x hx y hy he
      change x+d (label x) = y+d (label y) at he
      have eq : label x = label y := by rw [← (hd x hx).2.1,he,(hd y hy).2.1]
      rw [eq] at he
      exact add_right_cancel he
  have ht' := (ht v hv).trans_le hcard
  refine mem_filter.mpr ⟨?_,ht'⟩
  obtain ⟨z,hz⟩ := card_pos.mp ((Nat.zero_le _).trans_lt ht')
  obtain ⟨hz,he⟩ := mem_filter.mp hz
  exact mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,by rw [← rem_rem hab z,he,hw]⟩,he⟩

#print axioms label_price
#print axioms lift_upper
#print axioms lift_lower
#print axioms lift_fixed
#print axioms lift_floor
#print axioms move_labels

end CollatzLocal.Narrow.DensityRoute.Port.Pass
end
end
/-! Reference recovery from a preserved ternary residue. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Pass
open Finset Real

variable {K Q P h D N x y t s d r : ℤ} {A : ℤ → ℤ}

/-- A reference sum is determined by a ternary label. -/
def Reads (N : ℤ) (A : ℤ → ℤ) : Prop :=
  ∀ x y, x ≡ y [ZMOD N] → A x = A y

def Aligned (K Q P h : ℤ) (A : ℤ → ℤ) (x t : ℤ) : Prop :=
  h*t ≡ K + Q*x - A x [ZMOD Q*P]

def readT (K Q h D : ℤ) (A : ℤ → ℤ) (x : ℤ) :=
  (K + Q*x - A x) % (h*D) / h

theorem Reads.widen {M : ℤ} (ha : Reads M A) (h : M ∣ N) : Reads N A :=
  fun x y he => ha x y (he.of_dvd h)

theorem readT_label (ha : Reads N A) (eq : Q*N = h*D) :
    Reads N (readT K Q h D A) := by
  intro x y he
  unfold readT
  have hq : Q*x ≡ Q*y [ZMOD h*D] := by rw [← eq]; exact he.mul_left'
  rw [ha x y he,((hq.add_left K).sub_right (A y)).eq]

theorem Aligned.read (ha : Aligned K Q P h A x t)
    (hh : 0 < h) (hd : h*D ∣ Q*P) :
    readT K Q h D A x = t % D := by
  unfold readT
  have e := (Int.ModEq.of_dvd hd ha).eq
  rw [← e, Int.mul_emod_mul_of_pos _ _ hh,Int.mul_ediv_cancel_left _ hh.ne']

def nextRef (K Q h D : ℤ) (A H₀ : ℤ → ℤ) (x : ℤ) :=
  A x + h * H₀ (readT K Q h D A x)

theorem nextRef_label (H₀ : ℤ → ℤ) (ha : Reads N A) (eq : Q*N = h*D) :
    Reads N (nextRef K Q h D A H₀) := by
  intro x y he
  unfold nextRef
  rw [ha x y he,readT_label (K:=K) ha eq x y he]

def jump (N D : ℤ) (H₀ H : ℤ → ℤ) (z : ℤ) :=
  N * ((H₀ z - H z) / D)

theorem jump_preserved (x z : ℤ) (H₀ H : ℤ → ℤ) :
    x + jump N D H₀ H z ≡ x [ZMOD N] := by
  unfold jump
  exact Int.modEq_add_fac_self

theorem jump_eq {H₀ H : ℤ → ℤ} {z : ℤ} (eq : Q*N = h*D)
    (he : H z ≡ H₀ z [ZMOD D]) :
    Q * jump N D H₀ H z = h * (H₀ z - H z) := by
  unfold jump
  rw [← mul_assoc,eq,mul_assoc,Int.mul_ediv_cancel' (Int.modEq_iff_dvd.mp he)]

theorem Aligned.advance {H₀ H : ℤ → ℤ} (ht : Aligned K Q P h A x t)
    (ha : Reads N A) (eq : Q*N = h*D)
    (hh : 0 < h) (hd : h*D ∣ Q*P) (he : H (t%D) ≡ H₀ (t%D) [ZMOD D])
    (hs : r*s = t - H (t%D)) :
    Aligned K Q P (h*r) (nextRef K Q h D A H₀) (x + jump N D H₀ H (t%D)) s := by
  unfold Aligned
  rw [nextRef_label (K:=K) H₀ ha eq _ x (jump_preserved x _ _ _),nextRef,ht.read hh hd,
    mul_add Q x,jump_eq eq he,mul_assoc,hs,mul_sub]
  have heq : K + (Q*x + h*(H₀ (t%D) - H (t%D))) - (A x + h*H₀ (t%D)) =
      K + Q*x - A x - h*H (t%D) := by ring
  rw [heq]
  exact Int.ModEq.sub_right _ ht

theorem shift_injective (H₀ H : ℤ → ℤ) (ha : Reads N A) (eq : Q*N = h*D) :
    Function.Injective (fun x : ℤ => x + jump N D H₀ H (readT K Q h D A x)) := by
  intro x y e
  have hel : x ≡ y [ZMOD N] := by
    refine (jump_preserved (D:=D) x (readT K Q h D A x) H₀ H).symm.trans ?_
    rw [show x + jump N D H₀ H (readT K Q h D A x) =
        y + jump N D H₀ H (readT K Q h D A y) from e]
    exact jump_preserved _ _ _ _
  have hd := readT_label (K:=K) ha eq x y hel
  change x + jump N D H₀ H (readT K Q h D A x) =
        y + jump N D H₀ H (readT K Q h D A y) at e
  rw [hd] at e
  exact add_right_cancel e

theorem Aligned.final {M X Y : ℤ}
    (hx : Aligned K Q P h A x (1+3*X)) (hy : Aligned K Q P h A y (1+3*Y))
    (ha : Reads N A) (hl : x ≡ y [ZMOD N]) (hm : X ≡ Y [ZMOD M])
    (eq : h*(3*M) = Q*P) (hq : Q ≠ 0) :
    x ≡ y [ZMOD P] := by
  have he : h*(1+3*X) ≡ h*(1+3*Y) [ZMOD Q*P] := by
    rw [← eq]
    have h3 : 3*X ≡ 3*Y [ZMOD 3*M] := hm.mul_left'
    exact (h3.add_left _).mul_left'
  have he' := (Int.ModEq.symm hx).trans (he.trans hy)
  rw [ha _ _ hl,sub_eq_add_neg,sub_eq_add_neg] at he'
  exact Int.ModEq.mul_left_cancel' hq
    (Int.ModEq.add_left_cancel' K (Int.ModEq.add_right_cancel' _ he'))

#print axioms Aligned.advance
#print axioms Aligned.final
#print axioms shift_injective

section Terminal

/-- Normalize a row translation by subtracting a common numerator representative. -/
theorem row_bounds {M c H R w : ℤ}
    (hq : 0 < Q) (hm : 0 < M) (hr : 0 ≤ R) (hr' : R < Q)
    (hh : 0 ≤ H) (hh' : H < M*(Q*c)) (hw : Q*w = M*R-H) :
    -(M*c) ≤ w ∧ w ≤ M := by
  have h1 := mul_nonneg hm.le hr
  have h2 := mul_le_mul_of_nonneg_left hr'.le hm.le
  constructor
  · apply (mul_le_mul_iff_right₀ hq).mp
    linarith
  · apply (mul_le_mul_iff_right₀ hq).mp
    linarith

/-- The unshifted pair of correction rows realizes every residual carry.
One constant offset is absorbed into one correction summand. -/
theorem terminal_pair {M A D o l c x y s : ℤ} {T : Finset ℤ}
    (hm : 0 < M) (had : A*D = M) (hl : 18*186 + 6*c + 30 ≤ l)
    (cover : ∀ t : ℤ, 0 ≤ t → t < l → ∃ u ∈ T, ∃ v ∈ T, u+v = o+D*t)
    (hx : 0 ≤ x ∧ x < M) (hy : 0 ≤ y ∧ y < M)
    (hs : -(M*(18*186+6*c)) ≤ s ∧ s ≤ M*24)
    (he : x + s ≡ y [ZMOD M]) :
    ∃ u ∈ T, ∃ v ∈ T, y = x + s + (-(A*u)) + (A*(o+D*(1+18*186+6*c))-A*v) := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_add_fac.mp he
  have hk1 : k < 1+18*186+6*c := by
    apply (mul_lt_mul_iff_right₀ hm).mp
    linarith
  have hk2 : -25 < k := by
    apply (mul_lt_mul_iff_right₀ hm).mp
    linarith
  obtain ⟨u,hu,v,hv,h⟩ := cover (1+18*186+6*c-k) (by omega) (by omega)
  refine ⟨u,hu,v,hv,?_⟩
  have e := congrArg (fun z => A*z) h
  change A*(u+v) = A*(o + D*(1+18*186+6*c-k)) at e
  rw [mul_add A o, ← mul_assoc,had] at e
  have ea : A*(o + D*(1+18*186+6*c)) = A*o+M*(1+18*186+6*c) := by
    rw [mul_add A o,← mul_assoc,had]
  rw [ea]
  linarith only [e,hk]

theorem total_rows {ι : Type} {M c : ℤ} {S : Finset ι} {w val : ι → ℤ}
    (hm : 0 < M) (hh : ∀ i ∈ S, -(M*val i) ≤ w i ∧ w i ≤ M)
    (hcount : S.card ≤ 24) (hcharge : ∑ i ∈ S, val i ≤ 18*186+6*c) :
    -(M*(18*186+6*c)) ≤ (∑ i ∈ S, w i) ∧ (∑ i ∈ S, w i) ≤ M*24 := by
  constructor
  · refine le_trans ?_ (sum_le_sum (s:=S) (fun i hi => (hh i hi).1))
    rw [sum_neg_distrib,← mul_sum]
    exact neg_le_neg (mul_le_mul_of_nonneg_left hcharge hm.le)
  · refine (sum_le_sum (s:=S) (fun i hi => (hh i hi).2)).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_comm M]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) hm.le

#print axioms row_bounds
#print axioms terminal_pair
#print axioms total_rows

end Terminal

end CollatzLocal.Narrow.DensityRoute.Port.Pass
end
end
/-! Combining the alignment invariant with interval lifting. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Pass
open Finset Real

variable {K : ℤ} {Q P h D N M W : ℕ} {A : ℤ → ℤ} {T : Finset ℕ} {E : Finset ℤ}

theorem final_count {c : ℤ} (hq : 0 < Q) (hp : 0 < P) (hn : 0 < N)
    (eq : h * (3*M) = Q*P) (ha : Reads N A)
    (hw : ∀ z ∈ E, c ≤ z ∧ z < c + W)
    (ht : ∀ z ∈ E, ∃ j ∈ T, Aligned K Q P h A z (1 + 3*(j:ℤ))) :
    E.card * P ≤ N * T.card * (W+P) := by
  classical
  let j (z : ℤ) := if hz : z ∈ E then (ht z hz).choose else 0
  have hj (z : ℤ) (hz : z ∈ E) :
      j z ∈ T ∧ Aligned K Q P h A z (1 + 3*(j z:ℤ)) := by
    simpa [j,hz] using (ht z hz).choose_spec
  suffices hh : E.card * P ≤ (range N).card * T.card * (W+P) by simpa using hh
  apply label_price (residue N) j hp hw
  · intro z hz
    refine ⟨mem_range.mpr ?_, (hj z hz).1⟩
    have hl := Int.emod_lt_of_pos z (show 0 < (N:ℤ) by positivity)
    exact_mod_cast (show (residue N z:ℤ) < N by rw [residue_int hn]; exact hl)
  · intro x hx y hy hl hm
    have hl' : x ≡ y [ZMOD (N:ℤ)] := by
      unfold Int.ModEq
      rw [← residue_int hn,← residue_int hn,hl]
    have hm' : (j x:ℤ) ≡ j y [ZMOD (M:ℤ)] := by simpa only [hm] using (Int.ModEq.refl (n:=(M:ℤ)) (j y:ℤ))
    have f := Aligned.final (hj x hx).2 (hj y hy).2 ha hl' hm'
      (by exact_mod_cast eq) (by positivity)
    exact congrArg Int.toNat f.eq

theorem final_price {c : ℤ} {p : ℝ}
    (hq : 0 < Q) (hp : 0 < P) (hn : 0 < N)
    (eq : h * (3*M) = Q*P) (hP : N*M = P) (ha : Reads N A)
    (hw : ∀ z ∈ E, c ≤ z ∧ z < c + W)
    (ht : ∀ z ∈ E, ∃ j ∈ T, Aligned K Q P h A z (1 + 3*(j:ℤ)))
    (price : (T.card:ℝ) ≤ p * M) :
    (E.card:ℝ) ≤ p * (W+P) := by
  have h' : (E.card:ℝ) * P ≤ (N:ℝ) * T.card * (W+P) := by
    exact_mod_cast final_count hq hp hn eq ha hw ht
  apply (mul_le_mul_iff_left₀ (show 0 < (P:ℝ) by positivity)).mp
  refine h'.trans ?_
  calc
    _ ≤ (N:ℝ) * (p * M) * (W+P) := by gcongr
    _ = _ := by
      rw [← show (N:ℝ)*M = P by exact_mod_cast hP]
      ring
#print axioms final_count
#print axioms final_price

section Cube
variable {L C E : Finset ℤ} {a b : ℕ} {u v : ℤ}

/-- Remove the fixed low prefix. -/
def slot (a : ℕ) (v : ℤ) := (v / (2:ℤ)^a).toNat
def pack (a : ℕ) (u : ℤ) (j : ℕ) := u + (2:ℤ)^a * j

theorem rem_range (h : v ∈ L.image (rem b)) : 0 ≤ v ∧ v < (2:ℤ)^b := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp h
  exact ⟨Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩

theorem pack_slot (hab : a ≤ b) (h : v ∈ (fib L a u).image (rem b)) :
    pack a u (slot a v) = v := by
  have hp : 0 < (2:ℤ)^a := by positivity
  have hn := (rem_range (show v ∈ L.image (rem b) from image_mono _ fib_sub h)).1
  unfold slot pack
  rw [Int.toNat_of_nonneg (Int.ediv_nonneg hn hp.le),← lower hab h]
  exact Int.emod_add_mul_ediv _ _

theorem slot_range (hab : a ≤ b) (h : v ∈ L.image (rem b)) :
    slot a v ∈ range (2^(b-a)) := by
  have hp : 0 < (2:ℤ)^a := by positivity
  obtain ⟨hl,hu⟩ := rem_range h
  apply mem_range.mpr
  exact_mod_cast (show (slot a v:ℤ) < (2:ℤ)^(b-a) by
    unfold slot
    rw [Int.toNat_of_nonneg (Int.ediv_nonneg hl hp.le),Int.ediv_lt_iff_lt_mul hp,← pow_add,
      Nat.sub_add_cancel hab]
    exact hu)

theorem pack_rem (h : u ∈ L.image (rem a)) (j : ℕ) :
    rem a (pack a u j) = u ∧ slot a (pack a u j) = j := by
  have hp : 0 < (2:ℤ)^a := by positivity
  obtain ⟨hl,hu⟩ := rem_range h
  unfold rem slot pack
  rw [Int.add_mul_emod_self_left,Int.emod_eq_of_lt hl hu,Int.add_mul_ediv_left _ _ hp.ne',
    Int.ediv_eq_zero_of_lt hl hu, zero_add, Int.toNat_natCast]
  exact ⟨rfl,rfl⟩

theorem gaussian_move {F : ℝ → ℝ} {R : ℕ → ℕ → Prop}
    (hab : a ≤ b) (grow : Gauss.Expands F (range (2^(b-a))) R)
    (maps : ∀ u ∈ L.image (rem a), ∀ v ∈ (fib L a u).image (rem b),
      ∀ y < 2^(b-a), R (slot a v) y →
        ∃ f : ℤ → ℤ, Set.InjOn f ↑(fib C b v) ∧
          ∀ z ∈ fib C b v, f z ∈ E ∧ rem b (f z) = pack a u y) :
    Move L C E a b (fun j => F ((j:ℝ)/2^(b-a))) := by
  intro u hu S hs t ht
  let V := ((fib E a u).image (rem b)).filter fun w => t < (fib E b w).card
  have hU : S.image (slot a) ⊆ range (2^(b-a)) := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    exact slot_range hab (show v ∈ L.image (rem b) from image_mono _ fib_sub (hs hv))
  have hV : V.image (slot a) ⊆ range (2^(b-a)) := by
    intro y hy
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    exact slot_range hab (show w ∈ E.image (rem b) from image_mono _ fib_sub (mem_filter.mp hw).1)
  have hi : Set.InjOn (slot a) ↑S := by
    intro v hv w hw he
    exact (pack_slot hab (hs hv)).symm.trans
      ((congrArg (pack a u) he).trans (pack_slot hab (hs hw)))
  have hg := grow _ hU _ hV (by
    intro x hx y hy hr
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨f,hf,hm⟩ := maps u hu v (hs hv) y (mem_range.mp hy) hr
    have c : (fib C b v).card ≤ (fib E b (pack a u y)).card :=
      card_le_card_of_injOn f (fun z hz => mem_filter.mpr (hm z hz)) hf
    have hc := (ht v hv).trans_le c
    obtain ⟨z,hz⟩ := card_pos.mp ((Nat.zero_le t).trans_lt hc)
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    refine mem_image.mpr ⟨pack a u y,mem_filter.mpr ⟨?_,hc⟩,(pack_rem hu _).2⟩
    exact mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,by rw [← rem_rem hab z,he,(pack_rem hu _).1]⟩,he⟩)
  rw [card_image_of_injOn hi, card_range,Nat.cast_pow,Nat.cast_ofNat] at hg
  rw [mul_comm]
  exact ((le_div_iff₀ (by positivity)).mp hg).trans (Nat.cast_le.mpr card_image_le)
#print axioms gaussian_move

end Cube

section Terminal
open scoped Pointwise

variable {G : Type} [AddCommGroup G] [DecidableEq G] {prj : ℤ →+ G}
variable {ι : Type} {I : Finset ι} {w val : ι → ℤ} {B : ι → Finset G}

theorem sum_rows (h : ∀ i ∈ I, prj (w i) ∈ B i) :
    prj (∑ i ∈ I, w i) ∈ ∑ i ∈ I, B i := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [sum_insert hi,sum_insert hi,map_add]
    exact mem_add.mpr ⟨_,h i (mem_insert_self _ _),_,
      ih (fun j hj => h j (mem_insert_of_mem hj)),rfl⟩

theorem terminal_shift {M A D o l c x y : ℤ} {T : Finset ℤ} {U V : Finset G}
    (hm : 0 < M) (had : A*D = M) (hl : 18*186 + 6*c + 30 ≤ l)
    (cover : ∀ t : ℤ, 0 ≤ t → t < l → ∃ u ∈ T, ∃ v ∈ T, u+v = o+D*t)
    (hx : 0 ≤ x ∧ x < M) (hy : 0 ≤ y ∧ y < M)
    (hh : ∀ i ∈ I, -(M*val i) ≤ w i ∧ w i ≤ M)
    (hcount : I.card ≤ 24) (hcharge : ∑ i ∈ I, val i ≤ 18*186+6*c)
    (he : x + (∑ i ∈ I, w i) ≡ y [ZMOD M])
    (h : ∀ i ∈ I, prj (w i) ∈ B i)
    (hu : ∀ u ∈ T, prj (-(A*u)) ∈ U)
    (hv : ∀ v ∈ T, prj (A*(o+D*(1+18*186+6*c))-A*v) ∈ V) :
    prj y - prj x ∈ (∑ i ∈ I, B i) + U + V := by
  obtain ⟨u,hu',v,hv',e⟩ := terminal_pair hm had hl cover hx hy
    (total_rows hm hh hcount hcharge) he
  refine mem_add.mpr ⟨_,mem_add.mpr ⟨_,sum_rows h,_,hu _ hu',rfl⟩,_,hv _ hv',?_⟩
  rw [e,map_add,map_add,map_add]
  abel

theorem high_from_cube {L Z : Finset ℤ} {a m r : ℕ} {B : Finset G}
    {F : ℝ → ℝ} {R : ℕ → ℕ → Prop} {w : ℕ → ℝ}
    (hab : a ≤ m) (hl : ∀ z ∈ L, rem m z = z)
    (hz : ∀ z : ℤ, 0 ≤ z → z < (2:ℤ)^m → z ∈ Z)
    (grow : Gauss.Expands F (range (2^(m-a))) R)
    (wt : ∀ j : ℕ, j ≤ 2^(m-a) →
      (j:ℝ) * (w j)^(r+1) ≤ 2^(m-a) * F ((j:ℝ)/2^(m-a)))
    (maps : ∀ z ∈ L, ∀ y < 2^(m-a), R (slot a z) y →
      prj (pack a (rem a z) y) - prj z ∈ B) :
    ∀ u : ℤ, ∀ S ⊆ fib L a u, (S.card : ℝ) * (w S.card)^(r+1) ≤
      ((fib Z a u).filter fun z => prj z ∈ S.image prj + B).card := by
  intro u S hs
  let E := (fib Z a u).filter fun z => prj z ∈ S.image prj + B
  have incl (C : Finset ℤ) (T : Finset ℤ) (ht : T ⊆ fib C a u)
      (fix : ∀ z ∈ T, rem m z = z) : T ⊆ (fib C a u).image (rem m) :=
    fun z hz => mem_image.mpr ⟨z,ht hz,fix z hz⟩
  have hS := incl L S hs (fun z h => hl z (fib_sub (hs h)))
  have sub : S.image (slot a) ⊆ range (2^(m-a)) := by
    intro x hx
    obtain ⟨z,hz',rfl⟩ := mem_image.mp hx
    exact slot_range hab (show z ∈ L.image (rem m) from image_mono _ fib_sub (hS hz'))
  have hi : Set.InjOn (slot a) ↑S := by
    intro x hx y hy he
    exact (pack_slot hab (hS hx)).symm.trans
      ((congrArg (pack a u) he).trans (pack_slot hab (hS hy)))

  let V := E.image (slot a) ∩ range (2^(m-a))
  have hV : V ⊆ range (2^(m-a)) := inter_subset_right
  have hg := grow _ sub _ hV (by
    intro x hx y hy hr
    obtain ⟨z,hz',rfl⟩ := mem_image.mp hx
    obtain ⟨hL,he⟩ := mem_filter.mp (hs hz')
    have hu : u ∈ L.image (rem a) := mem_image.mpr ⟨z,hL,he⟩
    obtain ⟨h0,h1⟩ := rem_range hu
    have h2 : pack a u y < (2:ℤ)^m := by
      have hy' : (y:ℤ)+1 ≤ (2:ℤ)^(m-a) := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hy)
      have h3 := mul_le_mul_of_nonneg_left hy' (show 0 ≤ (2:ℤ)^a by positivity)
      rw [← pow_add,Nat.add_sub_of_le hab] at h3
      unfold pack
      linarith
    have hm := maps z hL y (mem_range.mp hy) hr
    rw [he] at hm
    refine mem_inter.mpr ⟨mem_image.mpr ⟨pack a u y,?_,(pack_rem hu _).2⟩,hy⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hz _ (by unfold pack; positivity) h2,
      (pack_rem hu _).1⟩,mem_add.mpr ⟨_,mem_image_of_mem _ hz',_,hm,by abel⟩⟩)
  rw [card_image_of_injOn hi,card_range,Nat.cast_pow,Nat.cast_ofNat] at hg
  refine (wt _ ((card_le_card hS).trans (child_size L u hab))).trans ?_
  rw [mul_comm]
  exact ((le_div_iff₀ (by positivity)).mp hg).trans
    (Nat.cast_le.mpr ((card_le_card (show V ⊆ E.image (slot a) from inter_subset_left)).trans
      card_image_le))

#print axioms terminal_shift
#print axioms high_from_cube
end Terminal

section Binary
variable {L C E : Finset ℤ} {a b q k y : ℕ} {u v z : ℤ}

theorem pack_lt (hab : a ≤ b) (hu : u ∈ L.image (rem a)) (hy : y < 2^(b-a)) :
    0 ≤ pack a u y ∧ pack a u y < (2:ℤ)^b := by
  obtain ⟨hl,hg⟩ := rem_range hu
  have hy' : (y:ℤ)+1 ≤ (2:ℤ)^(b-a) := by exact_mod_cast Nat.succ_le_of_lt hy
  have h := mul_le_mul_of_nonneg_left hy' (show 0 ≤ (2:ℤ)^a by positivity)
  rw [← pow_add,Nat.add_sub_of_le hab] at h
  unfold pack
  exact ⟨by positivity,by linarith⟩

theorem apply_digit (hab : a ≤ b) (hu : u ∈ L.image (rem a))
    (hv : v ∈ (fib L a u).image (rem b)) (hz : rem b z = v)
    (hy : y < 2^(b-a)) (hr : y ≡ slot a v + k [MOD 2^(b-a)])
    {d : ℤ} (he : d ≡ 2^a*(k:ℤ) [ZMOD 2^b]) :
    rem b (z+d) = pack a u y := by
  have hm : (y:ℤ) ≡ (slot a v:ℤ) + k [ZMOD 2^(b-a)] := by
    simpa using (Int.natCast_modEq_iff.mpr hr)
  have hd : (2:ℤ)^a*y ≡ 2^a*((slot a v:ℤ)+k) [ZMOD 2^a*2^(b-a)] := hm.mul_left'
  rw [← pow_add,Nat.add_sub_of_le hab,mul_add] at hd
  have ht := hd.add_left u
  rw [← add_assoc,← show pack a u (slot a v) = u+2^a*(slot a v:ℤ) from rfl,
    pack_slot hab hv] at ht
  have hv' : z ≡ v [ZMOD 2^b] := by rw [← hz]; exact (Int.mod_modEq _ _).symm
  have h := (hv'.add he).trans ht.symm
  have hp := pack_lt hab hu hy
  exact h.eq.trans (Int.emod_eq_of_lt hp.1 hp.2)

theorem jump_digit {Q h N D k : ℤ} {H₀ H : ℤ → ℤ} {t : ℤ}
    (eq : Q*N = h*D) (hw : H t ≡ H₀ t [ZMOD D])
    (hc : IsCoprime ((2:ℤ)^b) Q)
    (h0 : H₀ t ≡ 0 [ZMOD 2^b])
    (h1 : H t ≡ 2^a*k [ZMOD 2^b])
    (hq : Q*q ≡ -h [ZMOD 2^(b-a)]) (hab : a ≤ b) :
    jump N D H₀ H t ≡ 2^a*((q:ℤ)*k) [ZMOD 2^b] := by
  have e : (2:ℤ)^a*(Q*q) ≡ 2^a*(-h) [ZMOD 2^a*2^(b-a)] := hq.mul_left'
  rw [← pow_add,Nat.add_sub_of_le hab] at e
  have e' : Q*jump N D H₀ H t ≡ Q*(2^a*((q:ℤ)*k)) [ZMOD 2^b] := by
    rw [jump_eq eq hw]
    refine ((h0.sub h1).mul_left h).trans ?_
    rw [show h * (0 - 2^a*k) = 2^a*(-h)*k by ring,
      show Q*(2^a*((q:ℤ)*k)) = 2^a*(Q*q)*k by ring]
    exact (e.mul_right k).symm
  apply Int.modEq_iff_dvd.mpr
  apply hc.dvd_of_dvd_mul_left
  rw [mul_sub]
  exact e'.dvd

#print axioms apply_digit
#print axioms jump_digit
end Binary

section Packet
variable {K Q h N D : ℤ} {A : ℤ → ℤ} {L C E : Finset ℤ} {a b q : ℕ}

theorem gaussian_row {F : ℝ → ℝ} {R : ℕ → ℕ → Prop}
    (hab : a ≤ b) (grow : Gauss.Expands F (range (2^(b-a))) R)
    (ha : Reads N A) (eq : Q*N = h*D)
    (hc : IsCoprime ((2:ℤ)^b) Q) (hq : Q*q ≡ -h [ZMOD 2^(b-a)])
    (maps : ∀ i < 2^(b-a), ∀ y < 2^(b-a), R i y →
      ∃ k : ℕ, y ≡ i + q*k [MOD 2^(b-a)] ∧
      ∃ H₀ H : ℤ → ℤ, ∀ z ∈ C,
        let t := readT K Q h D A z
        H t ≡ H₀ t [ZMOD D] ∧ H₀ t ≡ 0 [ZMOD 2^b] ∧
        H t ≡ 2^a*(k:ℤ) [ZMOD 2^b] ∧ z + jump N D H₀ H t ∈ E) :
    Move L C E a b (fun j => F ((j:ℝ)/2^(b-a))) := by
  refine gaussian_move hab grow ?_
  intro u hu v hv y hy hr
  have hi := slot_range hab (show v ∈ L.image (rem b) from image_mono _ fib_sub hv)
  obtain ⟨k,he,H₀,H,hH⟩ := maps _ (mem_range.mp hi) _ hy hr
  refine ⟨_,(shift_injective (K:=K) H₀ H ha eq).injOn,?_⟩
  intro z hz
  have hz' := hH z (fib_sub hz)
  refine ⟨hz'.2.2.2,apply_digit hab hu hv (mem_filter.mp hz).2 hy he ?_⟩
  rw [Nat.cast_mul]
  exact jump_digit eq hz'.1 hc hz'.2.1 hz'.2.2.1 hq hab

#print axioms gaussian_row
end Packet

theorem two_three (a b : ℕ) : IsCoprime ((2:ℤ)^a) (3^b) :=
  (show IsCoprime (2:ℤ) 3 from ⟨-1,1,by norm_num⟩).pow

theorem aligned_representative {d N : ℤ} (hd : 0 < d) (hn : 0 < N)
    (hc : IsCoprime d N) :
    ∃ f : ℤ → ℤ, ∀ t : ℤ, 0 ≤ f t ∧ f t < d*N ∧ f t ≡ 0 [ZMOD d] ∧ f t ≡ t [ZMOD N] := by
  obtain ⟨u,v,huv⟩ := hc
  refine ⟨fun t => d*((u*t)%N),?_⟩
  intro t
  refine ⟨mul_nonneg hd.le (Int.emod_nonneg _ hn.ne'),
    mul_lt_mul_of_pos_left (Int.emod_lt_of_pos _ hn) hd,
    Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _),?_⟩
  refine ((Int.mod_modEq (u*t) N).mul_left d).trans ?_
  apply Int.modEq_iff_dvd.mpr
  refine ⟨v*t,?_⟩
  have h := congrArg (fun y : ℤ => y*t) huv
  change (u*d+v*N)*t = 1*t at h
  linarith

theorem odd_multiplier {n : ℕ} (hn : 0 < n) (r j : ℕ) :
    ∃ q : ℕ, Odd q ∧ (3:ℤ)^j*q ≡ -(3^r) [ZMOD 2^n] := by
  obtain ⟨f,hf⟩ := aligned_representative (show 0 < (3:ℤ)^j by positivity)
    (show 0 < (2:ℤ)^n by positivity) (two_three n j).symm
  obtain ⟨h0,_,hd,he⟩ := hf (-(3^r))
  obtain ⟨a,ha⟩ := Int.modEq_zero_iff_dvd.mp hd
  rw [ha] at h0 he
  have hA : 0 ≤ a := nonneg_of_mul_nonneg_right h0 (by positivity)
  have hv : (3:ℤ) ≡ 1 [ZMOD 2] := by decide
  have hw : a ≡ 1 [ZMOD 2] := by
    have e := he.of_dvd (show (2:ℤ) ∣ 2^n from dvd_pow_self _ hn.ne')
    have h1 : (3:ℤ)^j ≡ 1 [ZMOD 2] := by simpa using hv.pow j
    have h2 : -(3^r:ℤ) ≡ 1 [ZMOD 2] := by
      have h := (hv.pow r).neg
      rw [one_pow] at h
      exact h.trans (by decide)
    simpa only [one_mul] using ((h1.mul_right a).symm.trans (e.trans h2))
  refine ⟨a.toNat,?_,by rw [Int.toNat_of_nonneg hA]; exact he⟩
  obtain ⟨b,hb⟩ := Int.modEq_iff_add_fac.mp hw.symm
  exact ⟨b.toNat,by omega⟩

#print axioms aligned_representative
#print axioms odd_multiplier

end CollatzLocal.Narrow.DensityRoute.Port.Pass
end
end
