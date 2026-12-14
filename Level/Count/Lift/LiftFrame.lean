module

public import Level.Count.Lift.LiftGaussian
public import Level.Count.Lift.LiftSlot
public import Level.Count.Forecast.BudgetWords
import Mathlib.Data.Int.ModEq
public import Level.Count.Header.HeaderDict
public import Level.Count.Forecast.BudgetPair
public import Level.Count.Comparison.CompactResult

/-!
# A common numerator scale for different halving budgets

A binary word is supplied at the width it uses. Removing its low zero
positions shortens it. Additional uncharged positions at the end restore
any larger permitted cost. The digit adjustment is independent of the
choice of the word in a slot.
-/

@[expose] public section
namespace CollatzLocal.Narrow.LiftReplay

open Finset CollatzPosDens.Level.FixedTime CollatzLocal.Fold Gauss

variable {r i z x y y' D L H A : ℕ}

private theorem Slot.rescale (h : Slot r x y D L H) (hd : D ≤ A) (hl : L ≤ A) :
    ∃ w : BWord, w.length = L ∧ ones w = r ∧
      2 ^ (A-L) * numerator w = 2 ^ (A-D) * H := by
  obtain ⟨_, b, w, hw, hlw, hr, rfl⟩ := h
  refine ⟨w ++ List.replicate (L - w.length) false, ?_, ?_, ?_⟩
  · rw [List.length_append, List.length_replicate, Nat.add_sub_of_le hlw]
  · rw [show ones (w ++ List.replicate (L - w.length) false) = ones w + ones (List.replicate (L - w.length) false) by
          simp [ones], (Block.zeros _).2, add_zero, hr]
  rw [Joined.append_value, List.length_replicate, (Block.zeros _).1, mul_zero, add_zero,
    ← mul_assoc, ← pow_add, ← mul_assoc, ← pow_add,
    show A - L + (L - w.length) = A - D + b by omega]

theorem Slot.word (h : Slot r x y D L H) (hd : D ≤ A) (hl : L ≤ A)
    (hy : 2 ^ (A-L) * y' ≡ 2 ^ (A-D) * y [MOD 3]) :
    ∃ t : ℤ, IntegralShift r L x y' t ∧
      2 ^ (A-D) * (H : ℤ) + 3 ^ r * (2 ^ (A-L) * y') + 3 ^ (r+1) * (2 ^ (A-L) * t) =
      2 ^ A * x := by
  obtain ⟨w, hw, hr, he⟩ := h.rescale hd hl
  have hc : numerator w + 3 ^ r * y' ≡ 2 ^ L * x [MOD 3 ^ (r + 1)] := by
    apply Nat.ModEq.cancel_left_of_coprime
      (((show Nat.Coprime 3 2 by decide).pow_left (r+1)).pow_right (A-L))
    calc
      _ = 2 ^ (A-D) * H + 3 ^ r * (2 ^ (A-L) * y') := by
        rw [mul_add, he, mul_left_comm (2 ^ (A-L)) (3 ^ r)]
      _ ≡ 2 ^ (A-D) * H + 3 ^ r * (2 ^ (A-D) * y) [MOD 3 ^ (r + 1)] := by
        rw [pow_succ]
        exact (hy.mul_left' _).add_left _
      _ = 2 ^ (A-D) * (H + 3 ^ r * y) := by ring
      _ ≡ 2 ^ (A-D) * (2 ^ D * x) [MOD 3 ^ (r + 1)] := h.1.mul_left _
      _ = _ := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hd, ← mul_assoc,
          ← pow_add, Nat.sub_add_cancel hl]
  have hc' : (numerator w : ℤ) + 3 ^ r * y' ≡ 2 ^ L * x [ZMOD (3 : ℤ) ^ (r+1)] := by
    exact_mod_cast hc
  obtain ⟨t, ht⟩ := hc'.dvd
  have ht' : (numerator w : ℤ) + 3 ^ r * y' + 3 ^ (r+1) * t = 2 ^ L * x := by
    rw [← ht]
    abel
  refine ⟨t, ⟨w, hw, hr, ht'⟩, ?_⟩
  have he' : (2 : ℤ) ^ (A-L) * numerator w = 2 ^ (A-D) * H := by exact_mod_cast he
  rw [← he']
  calc
    _ = (2 : ℤ) ^ (A-L) * (numerator w + 3 ^ r * y' + 3 ^ (r+1) * t) := by ring
    _ = _ := by rw [ht', ← mul_assoc, ← pow_add, Nat.sub_add_cancel hl]

variable {cost digit : ℕ → ℕ} {slots slots' : List ℕ} {H' : ℕ}

/-- The constant on the right depends only on the common source, durations
and digits, not on the realized binary move. -/
theorem Readings.writes (h : Readings r (i + 3*z) y D cost slots H)
    (hd : D ≤ A) (hl : ∀ j, cost j ≤ A)
    (hy : ∀ j, 2 ^ (A-cost j) * digit j ≡ 2 ^ (A-D) * y [MOD 3]) :
    ∃ t : ℤ, Writes r i z A cost digit slots t ∧
      2 ^ (A-D) * (H : ℤ) + 3 ^ (r+1) * t =
        (slots.map fun j => (2 : ℤ)^A * (↑(i + 3*z)) -
          3 ^ r * (2 ^ (A-cost j) * digit j)).sum := by
  induction h with
  | nil => exact ⟨0, .nil, by simp⟩
  | @cons j ls K u hs _ ih =>
    obtain ⟨a, ha, he⟩ := hs.word hd (hl j) (hy j)
    obtain ⟨b, hb, hf⟩ := ih
    refine ⟨_, .cons (hl j) ha hb, ?_⟩
    rw [List.map_cons, List.sum_cons, Nat.cast_add K u, ← hf, ← he]
    ring

private theorem aligned (x r : ℕ) :
    ∃ v, (v = 1 ∨ v = 2) ∧ 2 ^ r * v ≡ 2 ^ x [MOD 3] := by
  have h : ¬3 ∣ 2 ^ (x+r) := fun hh =>
    (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hh)
  have he : 2 ^ r * 2 ^ r ≡ 1 [MOD 3] := by
    rw [← mul_pow]
    simpa using (show 2 * 2 ≡ 1 [MOD 3] by decide).pow r
  refine ⟨2 ^ (x+r) % 3, ?_, ?_⟩
  · rw [Nat.dvd_iff_mod_eq_zero] at h
    omega
  calc
    _ ≡ 2 ^ r * 2 ^ (x+r) [MOD 3] := (Nat.mod_modEq _ _).mul_left _
    _ = (2 ^ r * 2 ^ r) * 2 ^ x := by rw [pow_add]; ring
    _ ≡ _ [MOD 3] := by simpa using he.mul_right (2 ^ x)

private theorem align_digit (x r : ℕ) (hy : y = 1 ∨ y = 2) :
    ∃ v, (v = 1 ∨ v = 2) ∧ 2 ^ r * v ≡ 2 ^ x * y [MOD 3] := by
  rcases hy with rfl | rfl
  · simpa only [mul_one] using aligned x r
  simpa only [pow_succ] using aligned (x+1) r

theorem digit_compat (hd : D ≤ A) (hl : ∀ j, cost j ≤ A)
    (hclock : cost 0 ≤ cost 1) (hy : y = 1 ∨ y = 2) :
    ∃ digit : ℕ → ℕ, (∀ j, digit j = 1 ∨ digit j = 2) ∧
      (∀ j, 2 ^ (A-cost j) * digit j ≡ 2 ^ (A-D) * y [MOD 3]) ∧
      ∃ d, cost 1 = cost 0 + d ∧ digit 1 = 2 ^ d * digit 0 % 3 := by
  choose f hf hmod using fun j => align_digit (A-D) (A-cost j) hy
  let d := cost 1 - cost 0
  refine ⟨f, hf, hmod, d, by unfold d; omega, ?_⟩
  have H : 2 ^ (A-cost 1) * f 1 ≡ 2 ^ (A-cost 1) * (2 ^ d * f 0) [MOD 3] := by
    rw [← mul_assoc (2 ^ (A-cost 1)) (2 ^ d), ← pow_add,
      show A-cost 1+d = A-cost 0 by have := hl 1; unfold d; omega]
    exact (hmod 1).trans (hmod 0).symm
  have hs := Nat.ModEq.cancel_left_of_coprime
    ((show Nat.Coprime 3 2 by decide).pow_right _) H
  exact (Nat.mod_eq_of_lt (by have := hf 1; omega : f 1 < 3)).symm.trans hs

/-- A displacement is measured before dividing by the power of three.
The reference numerator may vary between allocations. -/
def Readable (p : Profile) (i z y D : ℕ) (c : ℕ → ℤ) (R : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ j X, X < 2 ^ p.width → ∀ Y < 2 ^ p.width, R j X Y →
    ∃ H : ℕ, Readings p.steps (i + 3*z) y D p.duration (p.copies id) H ∧
      (H : ℤ) + 3 ^ (p.steps+1) * ((Y : ℤ) - X) = c j

private theorem reference {u t a v c : ℤ} (r e : ℕ)
    (h : (2 : ℤ) ^ e * u + 3 ^ (r+1) * t = a)
    (he : u + 3 ^ (r+1) * v = c) :
    (a - 2 ^ e * c) / 3 ^ (r+1) + 2 ^ e * v = t := by
  have h' : a - 2 ^ e * c = 3 ^ (r+1) * (t - 2 ^ e * v) := by rw [← h, ← he]; ring
  rw [h', Int.mul_ediv_cancel_left _ (by positivity), sub_add_cancel]

theorem Readable.normalized {p : Profile} {R : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℤ}
    (h : Readable p i z y D c R)
    (hd : D ≤ A) (hl : ∀ j, p.duration j ≤ A)
    (hy : ∀ j, 2 ^ (A-p.duration j) * digit j ≡ 2 ^ (A-D) * y [MOD 3]) :
    ∃ b : ℕ → ℤ, ∀ j X, X < 2 ^ p.width → ∀ Y < 2 ^ p.width, R j X Y →
      Writes p.steps i z A p.duration digit (p.copies id)
        (b j + 2 ^ (A-D) * ((Y : ℤ) - X)) := by
  let a := ((p.copies id).map fun j => (2 : ℤ)^A * (↑(i + 3*z)) -
        3 ^ p.steps * (2 ^ (A-p.duration j) * digit j)).sum
  refine ⟨fun j => (a - 2 ^ (A-D) * c j) / 3 ^ (p.steps+1), ?_⟩
  intro j X hX Y hY hxy
  obtain ⟨H, hH, he⟩ := h j X hX Y hY hxy
  obtain ⟨t, ht, he'⟩ := hH.writes hd hl hy
  rw [reference _ _ he' he]
  exact ht

def Prepared (s : Data) : Prop :=
  ∀ a, a < s.profiles →
    let p := s.profile a
    ∀ i, (i = 1 ∨ i = 2) → ∀ z < 3 ^ p.steps,
    ∃ (D A y : ℕ) (c : ℕ → ℤ) (R : ℕ → ℕ → ℕ → Prop),
      D ≤ A ∧ (∀ j, p.duration j ≤ A) ∧ p.duration 0 ≤ p.duration 1 ∧
      (y = 1 ∨ y = 2) ∧ Allocated p.width p.shift R ∧ Readable p i z y D c R

theorem Prepared.allocations {s : Data} (h : Prepared s) : AllocationData s := by
  intro a ha p i hi z hz
  obtain ⟨D, A, y, c, R, hd, hl, hclock, hy, hr, hw⟩ := h a ha i hi z hz
  obtain ⟨f, hf, hmod, hpad⟩ := digit_compat (cost := p.duration) hd hl hclock hy
  obtain ⟨b, hb⟩ := hw.normalized hd hl hmod
  exact ⟨f, hf, fun _ => hpad, R, A, A-D, b, hr, hb⟩

end CollatzLocal.Narrow.LiftReplay
end

/-!
# Absorbing the binary carry with two fixed slots

The reference for the other slots can be any integer. The available
interval of pair sums must cover the range of the signed carry. Its
length does not depend on the size of the ambient coordinate group.
-/

@[expose] public section
namespace CollatzLocal.Narrow.LiftReplay

open Finset CollatzPosDens.Level.FixedTime CollatzLocal.Fold

variable {p : Profile} {i z y D H S h m r L x e : ℕ} {cost : ℕ → ℕ}

def Corrections (r x y D m S H : ℕ) (cost : ℕ → ℕ) : Prop :=
  ∀ t ≤ S, Readings r x y D cost [0,0] (H + 2 ^ m * 3 ^ (r+1) * t)

private theorem Slot.shift {ζ : ℕ} {w : BWord}
    (hw : w.length = h + e) (hr : ones w = r)
    (hb : numerator w + 2 ^ h * 3 ^ r * ζ ≡ 2 ^ (h+e) * x [MOD 3 ^ (r+1)])
    (hl : h + e ≤ L) (hy : y ≡ 2 ^ (m+h) * ζ [MOD 3]) :
    Slot r x y (m+h+e) L (2 ^ m * numerator w) := by
  refine ⟨?_, m, w, by omega, hw.trans_le hl, hr, rfl⟩
  calc
    _ ≡ 2 ^ m * numerator w + 3 ^ r * (2 ^ (m+h) * ζ) [MOD 3 ^ (r+1)] := by
      rw [pow_succ]
      exact (hy.mul_left' _).add_left _
    _ = 2 ^ m * (numerator w + 2 ^ h * 3 ^ r * ζ) := by rw [pow_add]; ring
    _ ≡ 2 ^ m * (2 ^ (h+e) * x) [MOD 3 ^ (r+1)] := hb.mul_left _
    _ = _ := by rw [← mul_assoc, ← pow_add, add_assoc]

theorem Corrections.from_pair {ζ : ℕ}
    (hl : h + e ≤ cost 0) (hy : y ≡ 2 ^ (m+h) * ζ [MOD 3])
    (hpair : ∀ t ≤ S, ∃ u v : BWord,
      u.length = h+e ∧ v.length = h+e ∧ ones u = r ∧ ones v = r ∧
      numerator u + 2 ^ h * 3 ^ r * ζ ≡ 2 ^ (h+e) * x [MOD 3 ^ (r+1)] ∧
      numerator v + 2 ^ h * 3 ^ r * ζ ≡ 2 ^ (h+e) * x [MOD 3 ^ (r+1)] ∧
      numerator u + numerator v = H + 2 ^ h * 3 ^ (r+1) * t) :
    Corrections r x y (m+h+e) (m+h) S (2 ^ m * H) cost := by
  intro t ht
  obtain ⟨u, v, hu, hv, hur, hvr, huc, hvc, hs⟩ := hpair t ht
  have he : 2 ^ m * H + 2 ^ (m+h) * 3 ^ (r+1) * t =
      2 ^ m * numerator u + (2 ^ m * numerator v + 0) := by
    rw [add_zero, ← mul_add, hs, pow_add]
    ring
  rw [he]
  exact .cons (.shift hu hur huc hl hy) (.cons (.shift hv hvr hvc hl hy) .nil)

/-- A common nonzero trit is fixed before choosing any binary move. -/
theorem trit {ζ : ℕ} (hζ : ζ = 1 ∨ ζ = 2) (m : ℕ) :
    ∃ y : ℕ, (y = 1 ∨ y = 2) ∧ y ≡ 2 ^ m * ζ [MOD 3] := by
  have hz : ¬3 ∣ 2 ^ m * ζ := by
    intro h
    rcases Nat.prime_three.dvd_mul.mp h with h | h
    · exact (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
    omega
  rw [Nat.dvd_iff_mod_eq_zero] at hz
  exact ⟨2 ^ m * ζ % 3, by omega, Nat.mod_modEq _ _⟩

theorem Corrections.short (cost : ℕ → ℕ) (m : ℕ) (hx : ¬3 ∣ x) (hc : 187 ≤ cost 0) :
    ∃ e y H : ℕ, 91 ≤ e ∧ e ≤ 123 ∧ (y = 1 ∨ y = 2) ∧
      Corrections 13 x y (m+64+e) (m+64) 31200 H cost := by
  obtain ⟨e,ζ,H,he,he',hζ,hpair⟩ := Header.correction13 x hx
  obtain ⟨y,hy,heq⟩ := trit hζ (m+64)
  exact ⟨e,y,2 ^ m * H,he,he',hy,Corrections.from_pair (by omega) heq hpair⟩

theorem Corrections.long (hi : Pair.Interval 3670965 12669828)
    (cost : ℕ → ℕ) (m : ℕ) (hx : ¬3 ∣ x) (hc : 481 ≤ cost 0) :
    ∃ y H : ℕ, (y = 1 ∨ y = 2) ∧
      Corrections 26 x y (m+192+289) (m+192) 12669827 H cost := by
  obtain ⟨H,hpair⟩ := Pair.correction_of_interval hi Compact.full241 x hx
  obtain ⟨y,hy,heq⟩ := trit (ζ := 1) (.inl rfl) (m+192)
  exact ⟨y,2^m*H,hy,Corrections.from_pair (by omega) heq hpair⟩

/-- The translated numerator has exactly the required binary residue, with a
signed bound on its distance to the chosen reference. -/
def CarryFits (r m lo hi X Y H : ℕ) (c : ℤ) : Prop :=
  let Q : ℤ := 3 ^ (r+1)
  let N : ℤ := 2 ^ m * Q
  c ≡ (H : ℤ) + Q * ((Y : ℤ) - X) [ZMOD N] ∧
  c ≤ H + N * lo ∧ (H : ℤ) ≤ c + N * hi

private theorem carry_interval {N Q B X Y H c : ℤ} {lo hi : ℕ}
    (hB : 0 < B) (hQ : 0 < Q) (hN : N = B * Q)
    (hX : 0 ≤ X ∧ X < B) (hY : 0 ≤ Y ∧ Y < B)
    (he : c ≡ H + Q * (Y - X) [ZMOD N])
    (hl : c ≤ H + N * lo) (hh : H ≤ c + N * hi) :
    ∃ t : ℕ, t ≤ lo+hi ∧ H + N*t + Q*(Y-X) = c + N*hi := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_add_fac.mp he
  have hn : 0 < N := hN.symm ▸ mul_pos hB hQ
  have hm : Q * (Y-X) < N := by
    rw [hN, mul_comm B Q]
    exact mul_lt_mul_of_pos_left (by omega) hQ
  have hp : -N < Q * (Y-X) := by
    rw [hN, mul_comm B Q, ← mul_neg]
    exact mul_lt_mul_of_pos_left (by omega) hQ
  have h1 : k < (hi : ℤ) + 1 := by
    apply (mul_lt_mul_iff_right₀ hn).mp
    rw [mul_add, mul_one]
    omega
  have h2 : -(lo : ℤ) - 1 < k := by
    apply (mul_lt_mul_iff_right₀ hn).mp
    rw [mul_sub, mul_neg, mul_one]
    omega
  let t := ((hi : ℤ) - k).toNat
  have ht : (t : ℤ) = (hi : ℤ) - k := Int.toNat_of_nonneg (by omega)
  refine ⟨t, by omega, ?_⟩
  rw [ht, mul_sub]
  omega

theorem CarryFits.correct {lo hi X Y : ℕ} {c : ℤ}
    (h : CarryFits r m lo hi X Y H c) (hX : X < 2 ^ m) (hY : Y < 2 ^ m) :
    ∃ t : ℕ, t ≤ lo+hi ∧
      (H : ℤ) + 2 ^ m * 3 ^ (r+1) * t + 3 ^ (r+1)*((Y:ℤ)-X) =
        c + 2 ^ m * 3 ^ (r+1) * hi := by
  obtain ⟨he,hl,hh⟩ := h
  exact carry_interval (B := (2 : ℤ) ^ m) (by positivity) (by positivity) rfl
    ⟨by positivity, by exact_mod_cast hX⟩ ⟨by positivity, by exact_mod_cast hY⟩ he hl hh

theorem Corrections.finish {lo hi : ℕ} {c : ℕ → ℤ} {R : ℕ → ℕ → ℕ → Prop}
    (h : Corrections p.steps (i + 3*z) y D p.width S H p.duration)
    (hs : 2 ≤ p.short) (hS : lo + hi ≤ S)
    (hm : ∀ j X, X < 2 ^ p.width → ∀ Y < 2 ^ p.width, R j X Y →
      ∃ K : ℕ, Readings p.steps (i + 3*z) y D p.duration ((p.copies id).drop 2) K ∧
        CarryFits p.steps p.width lo hi X Y K (c j)) :
    Readable p i z y D (fun j => H + c j + 2 ^ p.width * 3 ^ (p.steps+1) * hi) R := by
  have hp : [0,0] ++ (p.copies id).drop 2 = p.copies id := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hs
    simp [Profile.copies, hk, List.replicate_add]
  intro j X hX Y hY hxy
  obtain ⟨K,hK,hfit⟩ := hm j X hX Y hY hxy
  obtain ⟨t,ht,hc⟩ := hfit.correct hX hY
  have hz := (h t (ht.trans hS)).append hK
  rw [hp] at hz
  refine ⟨_, hz, ?_⟩
  push_cast
  linarith only [hc]

end CollatzLocal.Narrow.LiftReplay
end
