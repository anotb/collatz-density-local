module

public import Level.Count.Lift.LiftMixed
public import Level.Count.Lift.LiftLocal

/-!
# From one sumset to all earlier budgets

The estimate on the sum of the masks is needed for every nonempty subset
of the input, because the Plünnecke minimizing subset is chosen afterwards.
At a common terminal duration the reflected estimate follows by negation.
-/

@[expose] public section
namespace CollatzLocal.Narrow.LiftReplay

open Finset
open Route (P)
open scoped Pointwise

variable {s : Data} {p : Profile} {n : ℕ}

/-- The one-sumset estimate with the two units of lift error already charged. -/
def Single (s : Data) (p : Profile) (n : ℕ) (T : Finset (RingAt n)) : Prop :=
  ∀ X : Finset (RingAt n), ∀ h < s.points,
    X.card ^ 65536 * 2 ^ s.gain p h ≤ (X + T).card ^ 65536 ∨
    (P n) ^ 65536 * 2 ^ s.gain p h ≤ (X + T).card ^ 65536 * 2 ^ s.lo h

theorem Single.neg {T : Finset (RingAt n)} (h : Single s p n T) : Single s p n (-T) := by
  intro X i hi
  have hx := h (-X) i hi
  have he : (-X + T).card = (X + -T).card := by
    rw [← card_neg (X + -T), neg_add, neg_neg]
  rwa [he, card_neg] at hx

def Profile.copies {α : Type} (p : Profile) (t : ℕ → α) : List α :=
  List.replicate p.short (t 0) ++ List.replicate (p.mult 1) (t 1) ++
    List.replicate (p.mult 2) (t 2) ++ List.replicate (p.mult 3) (t 3) ++
    List.replicate (p.mult 4) (t 4)

theorem Profile.copies_length {α : Type} (p : Profile) (t : ℕ → α) :
    (p.copies t).length = p.mass := by
  simp only [Profile.copies, List.length_append, List.length_replicate,
    Profile.mass, Profile.total, mul_one]

private theorem swap_pow (a k : ℕ) : (a ^ k) ^ 65536 = (a ^ 65536) ^ k := by
  rw [← pow_mul, ← pow_mul, mul_comm]

theorem Profile.copies_product {α : Type} (p : Profile) (t : ℕ → α) (f : α → ℕ) :
    ((p.copies t).map f).prod ^ 65536 = p.product (fun j => f (t j) ^ 65536) := by
  simp only [Profile.copies, List.map_append, List.map_replicate, List.prod_append,
    List.prod_replicate, mul_pow, swap_pow, Profile.product]

theorem Profile.product_mono (p : Profile) {f g : ℕ → ℕ} (h : ∀ j, f j ≤ g j) :
    p.product f ≤ p.product g := by
  unfold Profile.product
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.pow_le_pow_left (h 0) _) (Nat.pow_le_pow_left (h 1) _))
    (Nat.pow_le_pow_left (h 2) _)) (Nat.pow_le_pow_left (h 3) _))
      (Nat.pow_le_pow_left (h 4) _)

private theorem after_min {X Y U P M w g A : ℕ}
    (hX : 0 < X) (hU : X ≤ U) (hw : 0 < w)
    (h : Y * U ^ w ≤ P * X)
    (he : X * 2 ^ g ≤ Y ∨ M * 2 ^ g ≤ Y * 2 ^ A) :
    U ^ w * 2 ^ g ≤ P ∨ U ^ (w - 1) * M * 2 ^ g ≤ P * 2 ^ A := by
  rcases he with h₁ | h₂
  · left
    apply Nat.le_of_mul_le_mul_right _ hX
    rw [show U ^ w * 2 ^ g * X = X * 2 ^ g * U ^ w by ac_rfl]
    exact (Nat.mul_le_mul_right _ h₁).trans h
  right
  apply Nat.le_of_mul_le_mul_right _ (hX.trans_le hU)
  calc
    _ = M * 2 ^ g * (U ^ (w - 1) * U) := by ac_rfl
    _ = M * 2 ^ g * U ^ w := by rw [← pow_succ, Nat.sub_add_cancel hw]
    _ ≤ Y * 2 ^ A * U ^ w := Nat.mul_le_mul_right _ h₂
    _ = Y * U ^ w * 2 ^ A := by rw [mul_right_comm]
    _ ≤ P * X * 2 ^ A := Nat.mul_le_mul_right _ h
    _ = P * 2 ^ A * X := by rw [mul_right_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ hU

private theorem each_nonempty {G : Type} [AddCommGroup G] [DecidableEq G]
    {B : List (Finset G)} (h : B.sum.Nonempty) : ∀ t ∈ B, t.Nonempty := by
  induction B with
  | nil => simp
  | cons a B ih =>
    rw [List.sum_cons, add_nonempty] at h
    intro t ht
    rcases List.mem_cons.mp ht with rfl | he
    · exact h.1
    exact ih h.2 _ he

theorem Single.many {B : List (Finset (RingAt n))} (h : Single s p n B.sum)
    (hw : 0 < B.length) (U : Finset (RingAt n)) {i : ℕ} (hi : i < s.points) :
    let H := ((B.map (fun t => (U + t).card)).prod) ^ 65536
    (U.card ^ 65536) ^ B.length * 2 ^ s.gain p i ≤ H ∨
      (U.card ^ 65536) ^ (B.length - 1) * (P n) ^ 65536 * 2 ^ s.gain p i ≤ H * 2 ^ s.lo i := by
  rcases U.eq_empty_or_nonempty with rfl | hu
  · left
    simp only [card_empty, zero_pow (by decide : 65536 ≠ 0), zero_pow hw.ne', zero_mul,
      Nat.zero_le]
  have hb : B.sum.Nonempty := by
    by_contra h0
    have e := h {0} i hi
    have hn : 0 < P n := by unfold P; positivity
    rw [not_nonempty_iff_eq_empty.mp h0, add_empty, card_empty, card_singleton,
      one_pow, one_mul, zero_pow (by decide : 65536 ≠ 0), zero_mul] at e
    exact e.elim (by exact (by positivity : 0 < 2 ^ s.gain p i).not_ge)
      (by exact (by positivity : 0 < (P n) ^ 65536 * 2 ^ s.gain p i).not_ge)
  obtain ⟨X, hx, hpos, hm⟩ := Mixed.minimize_list B hu (each_nonempty hb)
  have hg := Nat.pow_le_pow_left hm 65536
  rw [mul_pow, mul_pow, swap_pow U.card] at hg
  exact after_min (Nat.pow_pos hpos.card_pos) (Nat.pow_le_pow_left (card_le_card hx) _)
    hw hg (h X i hi)

private theorem into_success {M U Y g V A w : ℕ} (hM : M ≤ U * 2 ^ V)
    (hw : 0 < w) (ha : A ≤ V)
    (h : U ^ w * 2 ^ g ≤ Y ^ w ∨ U ^ (w - 1) * M * 2 ^ g ≤ Y ^ w * 2 ^ A) :
    M ^ w * 2 ^ g ≤ Y ^ w * 2 ^ (V * w) := by
  rcases h with h₁ | h₂
  · calc
      _ ≤ (U * 2 ^ V) ^ w * 2 ^ g := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hM _)
      _ = U ^ w * 2 ^ g * 2 ^ (V * w) := by rw [mul_pow, ← pow_mul (2 : ℕ), mul_right_comm]
      _ ≤ _ := Nat.mul_le_mul_right _ h₁
  calc
    _ = M ^ (w - 1) * M * 2 ^ g := by rw [← pow_succ, Nat.sub_add_cancel hw]
    _ ≤ (U * 2 ^ V) ^ (w - 1) * M * 2 ^ g :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hM _))
    _ = U ^ (w - 1) * M * 2 ^ g * 2 ^ (V * (w - 1)) := by
      rw [mul_pow, ← pow_mul (2 : ℕ)]
      ring
    _ ≤ Y ^ w * 2 ^ A * 2 ^ (V * (w - 1)) := Nat.mul_le_mul_right _ h₂
    _ = Y ^ w * 2 ^ (A + V * (w - 1)) := by rw [pow_add, mul_assoc]
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_right (by decide)
      have he : V * (w - 1) + V = V * w := by
        rw [← Nat.mul_succ, show (w - 1).succ = w by omega]
      omega

/-- The outgoing comparison uses one mask for each selected duration. -/
def SumOut (s : Data) : Prop :=
  ∀ a, a < s.profiles →
    let p := s.profile a
    ∀ n, 600 ≤ n → 317 * n + 6000 ≤ 200 * p.width →
    ∀ i, (i = 1 ∨ i = 2) → ∀ z < 3 ^ p.steps,
    ∃ y : ℕ → ℕ, (∀ j, y j = 1 ∨ y j = 2) ∧
      Single s p n (p.copies (fun j => masks n p.steps (p.duration j) i z (y j))).sum

/-- Success growth uses the full available duration for every summand. -/
def SumIn (s : Data) : Prop :=
  ∀ a, a < s.profiles →
    let p := s.profile a
    ∀ n, 600 ≤ n → 317 * n + 6000 ≤ 200 * p.width →
    p.mult 2 + p.mult 3 + p.mult 4 = 0 →
    ∀ i, (i = 1 ∨ i = 2) → ∀ z < 3 ^ p.steps,
    ∃ y, (y = 1 ∨ y = 2) ∧
      Single s p n (p.mass • masks n p.steps (p.duration 1) i z y)

theorem SumOut.outward (h : SumOut s) (hm : ∀ a, a < s.profiles → 0 < (s.profile a).mass) :
    Outward s := by
  intro a ha p n hn hw i hi z hz U hU j hj
  obtain ⟨y, hy, hs⟩ := h a ha n hn hw i hi z hz
  let T (k : ℕ) := masks n p.steps (p.duration k) i z (y k)
  have hlen : 0 < (p.copies T).length := by rw [Profile.copies_length]; exact hm a ha
  have he := hs.many hlen (embedded n U) hj
  dsimp only at he
  rw [Profile.copies_product, Profile.copies_length, embedded_card (n := n) hU] at he
  have hc := p.product_mono (fun k => Nat.pow_le_pow_left
    (out_translate (r := p.steps) (L := p.duration k) (i := i) (a := z)
      (by omega : 0 < n) (hy k) U) 65536)
  exact he.imp (fun h₁ => h₁.trans hc) (fun h₂ => h₂.trans (Nat.mul_le_mul_right _ hc))

theorem SumIn.inward (h : SumIn s) (horder : ∀ j, j < s.points → s.lo j ≤ s.hi j)
    (hm : ∀ a, a < s.profiles → 0 < (s.profile a).mass) :
    Inward s := by
  intro a ha p n hn hw hsingle i hi z hz V hV j hj hgap
  obtain ⟨y, hy, hs⟩ := h a ha n hn hw hsingle i hi z hz
  refine ⟨y, hy, ?_⟩
  intro Y hY M hbound
  let T := masks n p.steps (p.duration 1) i z y
  let Z := normalized n (p.duration 1) Y
  let B := List.replicate p.mass (-T)
  have he : Single s p n B.sum := by
    unfold B
    have hn (k : ℕ) : k • (-T) = -(k • T) := by
      induction k with
      | zero =>
        rw [zero_smul, zero_smul]
        ext t
        simp [mem_neg', mem_zero]
      | succ k ih => rw [succ_nsmul, succ_nsmul, ih, neg_add]
    rw [List.sum_replicate, hn]
    exact hs.neg
  have hp : 0 < p.mass := hm a ha
  have hr := he.many (show 0 < B.length by simpa only [B, List.length_replicate] using hp) Z hj
  simp only [B, List.map_replicate, List.prod_replicate, List.length_replicate,
    swap_pow, Z, normalized_card (n := n) hY] at hr
  have hnew := into_success hbound hp ((horder j hj).trans (by omega : s.hi j ≤ V)) hr
  exact hnew.trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (Nat.pow_le_pow_left (in_translate (by omega : 0 < n)
      p.steps (p.duration 1) i z y Y) _) _))

end CollatzLocal.Narrow.LiftReplay
end

/-!
# Using the same mask comparison in both directions

Appending the missing doublings to each shorter block only translates
its normalized mask. When there is a single low duration this allows
all summands to use that duration in the success calculation.
-/

@[expose] public section
namespace CollatzLocal.Narrow.LiftReplay

open Finset CollatzPosDens.Level.FixedTime
open Route (P)
open scoped Pointwise

variable {s : Data} {p : Profile} {n : ℕ}

theorem Single.slide {S T : Finset (RingAt n)} (h : Single s p n S) (ht : Slide S T) :
    Single s p n T := by
  intro X j hj
  have hg := Nat.pow_le_pow_left (ht.more X) 65536
  exact (h X j hj).imp (fun he => he.trans hg)
    (fun he => he.trans (Nat.mul_le_mul_right _ hg))

/-- A single list of masks, with compatible output digits when only one
low duration is used. The low residue and both costs are fixed before the
input set is supplied. -/
def JointMasks (s : Data) : Prop :=
  ∀ a, a < s.profiles →
    let p := s.profile a
    ∀ n, 600 ≤ n → 317 * n + 6000 ≤ 200 * p.width →
    ∀ i, (i = 1 ∨ i = 2) → ∀ z < 3 ^ p.steps,
    ∃ y : ℕ → ℕ, (∀ j, y j = 1 ∨ y j = 2) ∧
      (p.mult 2 + p.mult 3 + p.mult 4 = 0 →
        ∃ d, p.duration 1 = p.duration 0 + d ∧ y 1 = 2 ^ d * y 0 % 3) ∧
      Single s p n (p.copies (fun j => masks n p.steps (p.duration j) i z (y j))).sum

theorem JointMasks.out (h : JointMasks s) : SumOut s := by
  intro a ha p n hn hw i hi z hz
  obtain ⟨y, hy, _, hs⟩ := h a ha n hn hw i hi z hz
  exact ⟨y, hy, hs⟩

theorem JointMasks.inward (h : JointMasks s) : SumIn s := by
  intro a ha p n hn hw hsingle i hi z hz
  obtain ⟨y, hy, hclock, hs⟩ := h a ha n hn hw i hi z hz
  obtain ⟨d, hd, he⟩ := hclock hsingle
  let T (j : ℕ) := masks n p.steps (p.duration j) i z (y j)
  have hpad : Slide (T 0) (T 1) := by
    unfold T
    rw [hd, he]
    exact mask_pad (by omega) _ _ _ _ _ _
  refine ⟨y 1, hy 1, ?_⟩
  apply hs.slide
  have h₂ : p.mult 2 = 0 := by omega
  have h₃ : p.mult 3 = 0 := by omega
  have h₄ : p.mult 4 = 0 := by omega
  change Slide (p.copies T).sum (p.mass • T 1)
  simp only [Profile.copies, List.sum_append, List.sum_replicate, Profile.mass,
    Profile.total, mul_one, h₂, h₃, h₄, zero_smul, add_zero, add_smul]
  exact (hpad.repeat _).add (Slide.refl _)

end CollatzLocal.Narrow.LiftReplay
end
