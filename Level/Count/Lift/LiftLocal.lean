module

public import Level.Count.Lift.LiftReplay
public import Level.Count.Lift.LiftBlock
public import Level.Route.MPetridis

/-!
# Local finite-set estimates sufficient for the coupled rows

The two statements below concern subsets of a single ternary coordinate
and the images of all inverse words of specified costs. They refer to no
receiver set, table of reached entries, or inductive hypothesis.
-/

@[expose] public section
namespace CollatzLocal.Narrow.LiftReplay

open Finset

def Profile.steps (p : Profile) := 13 * (1 + p.wide)

def Profile.duration (p : Profile) (j : ℕ) := 187 + 294 * p.wide + 107 * p.lag j

def Profile.product (p : Profile) (f : ℕ → ℕ) : ℕ :=
  f 0 ^ p.short * f 1 ^ p.mult 1 * f 2 ^ p.mult 2 * f 3 ^ p.mult 3 * f 4 ^ p.mult 4

/-- Mixed expansion on an arbitrary input set. Write X, M for the powers of
the input count and ambient size. The two alternatives account for an input
whose deficit lies above or below the chosen mesh value. -/
def Outward (s : Data) : Prop :=
  ∀ a, a < s.profiles →
    let p := s.profile a
    ∀ n, 600 ≤ n → 317 * n + 6000 ≤ 200 * p.width →
    ∀ i, (i = 1 ∨ i = 2) → ∀ z < 3 ^ p.steps,
    ∀ U ⊆ range (3 ^ (n - 1)), ∀ h < s.points,
      let X := U.card ^ 65536
      let M := (3 ^ (n - 1)) ^ 65536
      let P := p.product (fun j => outCount n p.steps (p.duration j) i z U ^ 65536)
      X ^ p.mass * 2 ^ s.gain p h ≤ P ∨
        X ^ (p.mass - 1) * M * 2 ^ s.gain p h ≤ P * 2 ^ s.lo h

/-- Expansion in the reverse direction. The chosen output digit is fixed
before the set Y is supplied. -/
def Inward (s : Data) : Prop :=
  ∀ a, a < s.profiles →
    let p := s.profile a
    ∀ n, 600 ≤ n → 317 * n + 6000 ≤ 200 * p.width →
    p.mult 2 + p.mult 3 + p.mult 4 = 0 →
    ∀ i, (i = 1 ∨ i = 2) → ∀ z < 3 ^ p.steps,
    ∀ V, V ≤ 20 * 65536 → ∀ h < s.points, s.hi h + 1 < V →
    ∃ y, (y = 1 ∨ y = 2) ∧ ∀ Y ⊆ range (3 ^ (n - 1)),
      let M := (3 ^ (n - 1)) ^ 65536
      M ≤ Y.card ^ 65536 * 2 ^ V →
      M ^ p.mass * 2 ^ s.gain p h ≤
        ((inSet n p.steps (p.duration 1) i z y Y).card ^ 65536) ^ p.mass * 2 ^ (V * p.mass)

private theorem factor_one {A M d : ℕ} (h : A * 2 ^ d ≤ M) (e : ℕ) :
    A ^ e * 2 ^ (e * d) ≤ M ^ e := by
  rw [mul_comm e d, pow_mul, ← mul_pow]
  exact Nat.pow_le_pow_left h _

private theorem factor_sum {A B M d f m k : ℕ}
    (h : A * 2 ^ d ≤ M ^ m) (g : B * 2 ^ f ≤ M ^ k) :
    A * B * 2 ^ (d + f) ≤ M ^ (m + k) := by
  rw [pow_add, pow_add, mul_mul_mul_comm]
  exact Nat.mul_le_mul h g

theorem Profile.product_le (p : Profile) {M : ℕ} {f v : ℕ → ℕ}
    (h : ∀ j, j < 5 → f j * 2 ^ v j ≤ M) :
    p.product f * 2 ^ p.total v ≤ M ^ p.mass := by
  simp only [Profile.mass, Profile.total, Profile.product, mul_one]
  exact factor_sum (factor_sum (factor_sum (factor_sum
    (factor_one (h 0 (by decide)) p.short)
    (factor_one (h 1 (by decide)) (p.mult 1)))
    (factor_one (h 2 (by decide)) (p.mult 2)))
    (factor_one (h 3 (by decide)) (p.mult 3)))
    (factor_one (h 4 (by decide)) (p.mult 4))

private theorem transfer_low {X M w P T A g : ℕ} (hX : X ≤ M) (hM : 0 < M)
    (hw : 0 < w) (hp : P * 2 ^ T ≤ M ^ w)
    (h : X ^ (w - 1) * M * 2 ^ g ≤ P * 2 ^ A) :
    X ^ (w - 1) * 2 ^ (T + g - A) ≤ M ^ (w - 1) := by
  rcases le_total (T + g) A with hlt | hle
  · rw [Nat.sub_eq_zero_of_le hlt, pow_zero, mul_one]
    exact Nat.pow_le_pow_left hX _
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < M * 2 ^ A)
  calc
    _ = X ^ (w - 1) * M * 2 ^ (T + g - A + A) := by rw [pow_add]; ring
    _ = X ^ (w - 1) * M * 2 ^ g * 2 ^ T := by
      rw [Nat.sub_add_cancel hle, add_comm T g, pow_add, ← mul_assoc]
    _ ≤ P * 2 ^ A * 2 ^ T := Nat.mul_le_mul_right _ h
    _ = P * 2 ^ T * 2 ^ A := by rw [mul_right_comm]
    _ ≤ M ^ w * 2 ^ A := Nat.mul_le_mul_right _ hp
    _ = _ := by rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hw]

private theorem transport {X Y x y m w e f : ℕ}
    (hx : X ≤ m * x) (hy : m * y ≤ Y) (h : x ^ w * 2 ^ e ≤ y ^ w * 2 ^ f) :
    X ^ w * 2 ^ e ≤ Y ^ w * 2 ^ f := by
  calc
    _ ≤ (m * x) ^ w * 2 ^ e := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hx _)
    _ = m ^ w * (x ^ w * 2 ^ e) := by rw [mul_pow, mul_assoc]
    _ ≤ m ^ w * (y ^ w * 2 ^ f) := Nat.mul_le_mul_left _ h
    _ = (m * y) ^ w * 2 ^ f := by rw [mul_pow, mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hy _)

private theorem transport_one {X Y x y m w e : ℕ} (hx : X ≤ m * x)
    (hy : m * y ≤ Y) (h : x ^ w * 2 ^ e ≤ y ^ w) :
    X ^ w * 2 ^ e ≤ Y ^ w := by
  simpa only [pow_zero, mul_one] using
    transport (f := 0) hx hy (show x ^ w * 2 ^ e ≤ y ^ w * 2 ^ 0 by simpa using h)

theorem Profile.clock_eq (p : Profile) {j b : ℕ} (C : ℕ) (h : p.lag j ≤ b) :
    p.cost C b j + p.duration j = p.nextC C b := by
  unfold Profile.cost Profile.duration Profile.nextC
  omega

private theorem trit_split {q R r : ℕ} (hq : 0 < q) :
    3 ^ (q + (R + r) - 1) = 3 ^ r * 3 ^ (q + R - 1) := by
  rw [show q + (R + r) - 1 = r + (q + R - 1) by omega, pow_add]

variable {s : Data} {G : Finset ℕ} {q : ℕ}

structure LocalLaws (s : Data) : Prop where
  outward : Outward s
  inward : Inward s
  mass : ∀ a, a < s.profiles → 0 < (s.profile a).mass

theorem Outward.failure (h : Outward s) (hq : 600 ≤ q)
    (hm : ∀ a, a < s.profiles → 0 < (s.profile a).mass) :
    FailureLaw s G q := by
  intro a ha R C b hwidth v prev h₀ hmesh p i hi
  let n := q + R
  let r := p.steps
  let L := p.nextC C b
  let M := (3 ^ (n - 1)) ^ 65536
  obtain ⟨z, hz, hbad⟩ := worst_slice G (by omega : 0 < q) R L r i
  let U := slice G q R L r i z
  let f (j : ℕ) := outCount n r (p.duration j) i z U ^ 65536
  have hv (j : ℕ) (hj : j < 5) : f j * 2 ^ v j ≤ M := by
    obtain ⟨hcost, hold⟩ := prev j hj
    have hg := out_small hold r (p.duration j) i z
    rw [p.clock_eq C hcost] at hg
    exact hg
  have hp := p.product_le hv
  have hsub : U ⊆ range (3 ^ (n - 1)) := slice_subset G q R L r i z
  have hu : U.card ^ 65536 ≤ M :=
    Nat.pow_le_pow_left ((card_le_card hsub).trans_eq (card_range _)) _
  have hd : bad G q (R + r) L i ^ 65536 ≤ (3 ^ r) ^ 65536 * U.card ^ 65536 := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left hbad _
  have ht : (3 ^ r) ^ 65536 * M ≤ (3 ^ (q + (R + r) - 1)) ^ 65536 := by
    rw [trit_split (by omega : 0 < q), mul_pow]
  rcases h a ha n (by unfold n; omega) hwidth i hi z hz U hsub h₀ hmesh with hlo | hlo
  · left
    apply transport_one hd ht
    rw [pow_add, mul_comm (2 ^ p.total v), ← mul_assoc]
    exact (Nat.mul_le_mul_right _ hlo).trans hp
  right
  exact transport_one hd ht (transfer_low hu (by unfold M; positivity) (hm a ha) hp hlo)

theorem Inward.success (h : Inward s) (hq : 600 ≤ q) : SuccessLaw s G q := by
  classical
  intro a ha R C b p hwidth hsingle hb V hV hs h₀ hmesh hgap i hi
  let n := q + R
  let r := p.steps
  let L := p.nextC C b
  let c := p.cost C b 1
  let N := 3 ^ (n - 1)
  obtain ⟨z, hz, hbad⟩ := worst_slice G (by omega : 0 < q) R L r i
  obtain ⟨y, hy, htest⟩ := h a ha n (by unfold n; omega) hwidth hsingle i hi z hz V hV h₀ hmesh hgap
  let Y := range N \ failures G q R c y
  have hfail : failures G q R c y ⊆ range N := by unfold failures; exact filter_subset _ _
  have hcard := card_sdiff_of_subset hfail
  rw [card_range] at hcard
  have hsize : N ^ 65536 ≤ Y.card ^ 65536 * 2 ^ V := by
    unfold Y
    rw [hcard]
    exact hs y hy
  have hg := htest Y sdiff_subset hsize
  have h₁ := old_success G q R c r (p.duration 1) i z y
  rw [show c + p.duration 1 = L from p.clock_eq C hb] at h₁
  have h₂ : 3 ^ r * (inSet n r (p.duration 1) i z y Y).card ≤
      LiftReplay.success G q (R + r) L i := by
    unfold LiftReplay.success
    rw [trit_split (by omega : 0 < q)]
    refine (Nat.mul_le_mul_left _ h₁).trans ?_
    rw [Nat.mul_sub]
    exact Nat.sub_le_sub_left hbad _
  have hlo : (3 ^ (q + (R + r) - 1)) ^ 65536 ≤ (3 ^ r) ^ 65536 * N ^ 65536 := by
    rw [trit_split (by omega : 0 < q), mul_pow]
  have hhi := Nat.pow_le_pow_left h₂ 65536
  rw [mul_pow] at hhi
  exact transport (w := p.mass) (e := s.gain p h₀) (f := V * p.mass) hlo hhi hg

theorem unpack_mass (m p n lo hi a : ℕ) :
    0 < ((unpackData m p n lo hi).profile a).mass := by
  simp only [unpackData, Profile.mass, Profile.total, unpackProfile, mul_one]
  omega

theorem LocalLaws.laws {c : Chart} (h : LocalLaws c.data) (G : Finset ℕ)
    (hq : 600 ≤ q) : Laws c G q :=
  ⟨h.outward.failure hq h.mass, h.inward.success hq⟩

end CollatzLocal.Narrow.LiftReplay
end

/-!
# Normalized translation sets for legal blocks

Scale each output by the inverse of its own power of two. The resulting
input set is the same for every duration. A translation is tested at
the low representative, then transported to the entire high coordinate.
-/

@[expose] public section
namespace CollatzLocal.Narrow.LiftReplay

open Finset CollatzPosDens.Level.FixedTime
open Route (P)
open scoped Pointwise

variable {n r L i a y : ℕ} {U Y : Finset ℕ}

abbrev RingAt (n : ℕ) := ZMod (P n)

noncomputable def unscale (n L : ℕ) (x : RingAt n) : ℕ :=
  ((2 : RingAt n) ^ L * x).val

theorem two_unit (n L : ℕ) : IsUnit ((2 : RingAt n) ^ L) := by
  apply IsUnit.pow
  simpa only [Nat.cast_ofNat] using
    (ZMod.isUnit_iff_coprime 2 (P n)).mpr ((show Nat.Coprime 2 3 by decide).pow_right (n-1))

theorem unscale_injective (n L : ℕ) : Function.Injective (unscale n L) :=
  fun _ _ h => (two_unit n L).mul_left_cancel (ZMod.val_injective (P n) h)

noncomputable def masks (n r L i a y : ℕ) : Finset (RingAt n) := by
  classical
  exact univ.filter fun t => Link n r L (address r i a 0) (y + 3 * unscale n L t)

theorem mask_move (hn : 0 < n) {t : RingAt n} (ht : t ∈ masks n r L i a y)
    (X : ℕ) : Link n r L (address r i a X) (y + 3 * unscale n L (X + t)) := by
  classical
  obtain ⟨w, hw, hr, h⟩ := (mem_filter.mp ht).2
  refine ⟨w, hw, hr, ?_⟩
  have hm : unscale n L (X + t) ≡ unscale n L t + 2 ^ L * X [MOD P n] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    unfold unscale
    rw [ZMod.natCast_zmod_val, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat, mul_add, add_comm]
  have hp : 3 ^ (n + r) = 3 ^ (r + 1) * P n := by
    unfold P
    rw [← pow_add, show r + 1 + (n-1) = n+r by omega]
  rw [hp] at h ⊢
  calc
    _ = Fold.numerator w + 3 ^ r * y + 3 ^ (r+1) * unscale n L (X+t) := by
      rw [pow_succ]; ring
    _ ≡ Fold.numerator w + 3 ^ r * y + 3 ^ (r+1) * (unscale n L t + 2 ^ L * X)
        [MOD 3 ^ (r+1) * P n] := (hm.mul_left' _).add_left _
    _ = Fold.numerator w + 3 ^ r * (y + 3 * unscale n L t) +
        2 ^ L * (3 ^ (r+1) * X) := by rw [pow_succ]; ring
    _ ≡ 2 ^ L * address r i a 0 + 2 ^ L * (3 ^ (r+1) * X)
        [MOD 3 ^ (r+1) * P n] := h.add_right _
    _ = _ := by unfold address; rw [pow_succ]; ring

noncomputable def embedded (n : ℕ) (U : Finset ℕ) : Finset (RingAt n) :=
  U.image fun x : ℕ => (x : RingAt n)

theorem embedded_card (hU : U ⊆ range (P n)) : (embedded n U).card = U.card := by
  apply card_image_of_injOn
  intro x hx y hy h
  exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp h).eq_of_lt_of_lt
    (mem_range.mp (hU hx)) (mem_range.mp (hU hy))

theorem out_translate (hn : 0 < n) (hy : y = 1 ∨ y = 2) (U : Finset ℕ) :
    (embedded n U + masks n r L i a y).card ≤ outCount n r L i a U := by
  classical
  have h₁ : (embedded n U + masks n r L i a y).card ≤ (outSet n r L i a y U).card := by
    refine card_le_card_of_injOn (unscale n L) ?_ (unscale_injective n L).injOn
    intro x hx
    obtain ⟨u, hu, t, ht, rfl⟩ := mem_add.mp hx
    obtain ⟨X, hX, rfl⟩ := mem_image.mp hu
    exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), X, hX, mask_move hn ht X⟩
  rcases hy with rfl | rfl
  · exact h₁.trans (le_max_left _ _)
  exact h₁.trans (le_max_right _ _)

noncomputable def normalized (n L : ℕ) (Y : Finset ℕ) : Finset (RingAt n) :=
  univ.filter fun z => unscale n L z ∈ Y

theorem normalized_card (hY : Y ⊆ range (P n)) (L : ℕ) :
    (normalized n L Y).card = Y.card := by
  refine card_bij (fun z _ => unscale n L z) (fun z hz => (mem_filter.mp hz).2)
    (fun u _ v _ h => unscale_injective n L h) ?_
  intro y hy
  have hs : Function.Surjective (fun z : RingAt n => (2 : RingAt n) ^ L * z) :=
    Finite.injective_iff_surjective.mp (fun _ _ h => (two_unit _ _).mul_left_cancel h)
  obtain ⟨z, hz⟩ := hs y
  have he : unscale n L z = y :=
    (congrArg ZMod.val hz).trans (ZMod.val_natCast_of_lt (mem_range.mp (hY hy)))
  exact ⟨z, mem_filter.mpr ⟨mem_univ _, he.symm ▸ hy⟩, he⟩

theorem in_translate (hn : 0 < n) (r L i a y : ℕ) (Y : Finset ℕ) :
    (normalized n L Y + -masks n r L i a y).card ≤ (inSet n r L i a y Y).card := by
  classical
  refine card_le_card_of_injOn ZMod.val ?_ (ZMod.val_injective (P n)).injOn
  intro x hx
  obtain ⟨z, hz, u, hu, rfl⟩ := mem_add.mp hx
  have ht : -u ∈ masks n r L i a y := mem_neg'.mp hu
  refine mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), unscale n L z, (mem_filter.mp hz).2, ?_⟩
  have h := mask_move hn ht (z+u).val
  rwa [ZMod.natCast_zmod_val, add_neg_cancel_right] at h

variable {x y' : ℕ}

theorem Link.target (h : Link n r L x y) (he : y ≡ y' [MOD 3 ^ n]) :
    Link n r L x y' := by
  obtain ⟨w, hw, hr, hc⟩ := h
  refine ⟨w, hw, hr, ?_⟩
  rw [add_comm n r, pow_add] at hc ⊢
  exact ((he.symm.mul_left' _).add_left _).trans hc

theorem Link.pad_right (h : Link n r L x y) (d : ℕ) : Link n r (L+d) x (2 ^ d * y) := by
  obtain ⟨w, hw, hr, hc⟩ := h
  have hz : Fold.numerator (List.replicate d false) = 0 := by
    induction d with
    | zero => rfl
    | succ d ih => rw [List.replicate_succ, Fold.numerator, ih]
  have hk : ones (List.replicate d false) = 0 := by
    clear hz
    induction d with
    | zero => rfl
    | succ d ih => simp [List.replicate_succ, ones] at ih ⊢; exact ih
  refine ⟨w ++ List.replicate d false, by simp [hw], by simp [hr, hk], ?_⟩
  rw [Fold.Joined.append_value, List.length_replicate, hz, mul_zero, add_zero]
  calc
    _ = 2 ^ d * (Fold.numerator w + 3 ^ r * y) := by ring
    _ ≡ 2 ^ d * (2 ^ L * x) [MOD 3 ^ (n + r)] := hc.mul_left _
    _ = _ := by rw [pow_add]; ring

/-- Inclusion in a translate. -/
def Slide {G : Type} [AddCommGroup G] (S T : Finset G) : Prop :=
  ∃ c : G, ∀ x ∈ S, x + c ∈ T

theorem mask_pad (hn : 0 < n) (r L i a y d : ℕ) :
    Slide (masks n r L i a y) (masks n r (L + d) i a (2 ^ d * y % 3)) := by
  classical
  let b := 2 ^ d * y / 3
  have hs : Function.Surjective (fun z : RingAt n => (2 : RingAt n) ^ (L+d) * z) :=
    Finite.injective_iff_surjective.mp (fun _ _ h => (two_unit _ _).mul_left_cancel h)
  obtain ⟨c, hc⟩ := hs b
  change (2 : RingAt n) ^ (L+d) * c = b at hc
  refine ⟨c, fun t ht => mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  have h := (mem_filter.mp ht).2
  apply (Link.pad_right h d).target
  have hm : b + 2 ^ d * unscale n L t ≡ unscale n (L+d) (t+c) [MOD P n] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    unfold unscale
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, mul_add, hc, pow_add]
    ring
  have hp : 3 ^ n = 3 * P n := by
    unfold P
    rw [← pow_succ', Nat.sub_add_cancel hn]
  rw [hp]
  calc
    _ = 2 ^ d * y % 3 + 3 * (b + 2 ^ d * unscale n L t) := by
      rw [mul_add (2 ^ d) y, mul_left_comm (2 ^ d) 3, mul_add 3 b, ← add_assoc,
        show 2 ^ d * y % 3 + 3 * b = 2 ^ d * y from Nat.mod_add_div _ _]
    _ ≡ _ [MOD 3 * P n] := (hm.mul_left' 3).add_left _

section
variable {G : Type} [AddCommGroup G] [DecidableEq G] {A B C D : Finset G}

theorem Slide.refl (T : Finset G) : Slide T T :=
  ⟨0, fun t ht => by simpa using ht⟩

theorem Slide.add (h : Slide A B) (g : Slide C D) : Slide (A+C) (B+D) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨c, hc⟩ := g
  refine ⟨a+c, ?_⟩
  intro x hx
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hx
  rw [add_add_add_comm]
  exact add_mem_add (ha _ hu) (hc _ hv)

theorem Slide.repeat (h : Slide A B) (k : ℕ) : Slide (k • A) (k • B) := by
  induction k with
  | zero => rw [zero_smul, zero_smul]; exact .refl _
  | succ k ih => rw [succ_nsmul, succ_nsmul]; exact ih.add h

theorem Slide.more (h : Slide A B) (X : Finset G) : (X + A).card ≤ (X + B).card := by
  obtain ⟨c, hc⟩ := (Slide.refl X).add h
  exact card_le_card_of_injOn (fun x => x+c) (fun x hx => hc x hx)
    (fun _ _ _ _ e => add_right_cancel e)

end

end CollatzLocal.Narrow.LiftReplay
end
