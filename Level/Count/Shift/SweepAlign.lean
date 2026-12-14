module

public import Level.Count.Shift.SweepRules
public import Level.Count.Shift.SweepLift

/-!
# Uniform comparison with every future entropy probe

At a block the low thirteen trits are discarded. Reintroduce them as
uniform noise and clip a common subinterval on each edge of the joint
law. The same displacement estimate survives every further dilation.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Sweep

open Finset Real FourRoute FourRoute.Smooth
open Block (Coord)

abbrev Sample (n : ℕ) := Fin 1594323 × Coord n × Coord n

/-- One coupling at duration d with a signed integer discrepancy. -/
inductive Matches (Ω : Type) [Fintype Ω] {n : ℕ}
    (p : Coord (n + 13) → ℝ) (q : Coord n → ℝ) (d : ℕ) : Prop where
  | intro (w : Ω → ℝ) (X : Ω → Coord (n + 13)) (Y : Ω → Coord n)
      (nonneg : ∀ z, 0 ≤ w z) (norm : ∑ z, w z = 1)
      (source : push w X = p) (target : push w Y = q)
      (bound : ∀ z, 0 < w z → ∃ c : ℤ, |c| ≤ 2 ^ d * 2 ^ 22 ∧
        high (Y z) = 2 ^ d * X z + (c : Coord (n + 13)))

variable {n d m M N : ℕ} {p : Coord (n + 13) → ℝ} {q : Coord n → ℝ}

theorem push_rescale {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} {X : Ω → Coord n}
    {r : Coord n → ℝ} (hr : push w X = r) (d : ℕ) :
    push w (fun z => 2 ^ d * X z) = rescale n d r :=
  push_scaled (n := n) hr d

private theorem dilate_high (hn : 1 ≤ n) (x : Coord n) (u : ℕ) :
    high (2 ^ u * x) = 2 ^ u * high x := by
  have h : (((2 ^ u : ℤ) * x.val : ℤ) : Coord n) = 2 ^ u * x := by simp
  rw [high_int hn h]
  push_cast
  unfold high
  ring

private theorem offset (hn : 1 ≤ n) {x : Coord (n + 13)} {y : Coord n}
    {c : ℤ} (hc : |c| ≤ 2 ^ d * 2 ^ 22)
    (he : high y = 2 ^ d * x + (c : Coord (n + 13))) (u : ℕ) :
    ∃ k : ℕ, k ≤ 2 * (2 ^ (d + u) * 2 ^ 22) ∧
      high (2 ^ u * y) + k • (1 : Coord (n + 13)) =
        2 ^ (d + u) * x + (2 ^ (d + u) * 2 ^ 22 : ℕ) • 1 := by
  let K : ℕ := 2 ^ (d + u) * 2 ^ 22
  have h : |(2 : ℤ) ^ u * c| ≤ (K : ℕ) := by
    rw [abs_mul, abs_of_pos (show 0 < (2 : ℤ) ^ u by positivity)]
    refine (mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℤ) ≤ 2 ^ u)).trans_eq ?_
    unfold K
    push_cast
    rw [pow_add]
    ring
  obtain ⟨ha,hb⟩ := abs_le.mp h
  let k := ((K : ℤ) - 2 ^ u * c).toNat
  have hk : (2 : ℤ) ^ u * c + k = K := by unfold k; omega
  refine ⟨k, show k ≤ 2 * K by unfold k; omega, ?_⟩
  have hcast := congrArg (fun a : ℤ => (a : Coord (n + 13))) hk
  simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast] at hcast
  rw [dilate_high hn, he, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one, mul_add, add_assoc,
    hcast, ← mul_assoc, ← pow_add, Nat.add_comm u]

/-- The quotient interval on the lower group can lose at most the offset budget. -/
def Fits (M N d : ℕ) : Prop :=
  0 < N ∧ 1594323 * N ≤ 2 ^ d * M ∧
    2 ^ d * M ≤ 1594323 * N + 2 ^ d * 2 ^ 22

def sectionLength (M : ℕ) : ℕ := 2 ^ 91 * M / 1594323

theorem section_large (hM : 2 ^ 64 ≤ M) : 2 ^ 134 ≤ sectionLength M := by
  unfold sectionLength
  omega

theorem section_fits (hM : 2 ^ 64 ≤ M) : Fits M (sectionLength M) 91 := by
  have h := section_large hM
  unfold Fits
  unfold sectionLength at h ⊢
  omega

theorem Fits.extend (h : Fits M N d) (u : ℕ) : Fits M (2 ^ u * N) (d + u) := by
  obtain ⟨hN,h₁,h₂⟩ := h
  unfold Fits
  rw [Nat.add_comm d u, pow_add]
  rw [Nat.mul_left_comm 1594323 (2 ^ u), Nat.mul_assoc (2 ^ u) (2 ^ d) M,
    Nat.mul_assoc (2 ^ u) (2 ^ d) (2 ^ 22), ← Nat.left_distrib]
  exact ⟨by positivity, Nat.mul_le_mul_left _ h₁, Nat.mul_le_mul_left _ h₂⟩

set_option maxHeartbeats 500000 in
-- Rewrites both marginals and the entropy of the reinstated low digit.
private theorem entropy_comparison_of {Ω : Type*} [Fintype Ω]
    {w : Ω → ℝ} {X : Ω → Coord (n + 13)} {Y : Ω → Coord n}
    (hn : 1 ≤ n) (hsize : n + 13 ≤ 12000)
    (hM : 2 ^ 64 ≤ M) (hN : Fits M N d)
    (hw : ∀ z, 0 ≤ w z) (hs : ∑ z, w z = 1) (hx : push w X = p) (hy : push w Y = q)
    (hd : ∀ z, 0 < w z → ∃ c : ℤ, |c| ≤ 2 ^ d * 2 ^ 22 ∧
      high (Y z) = 2 ^ d * X z + (c : Coord (n + 13))) (u : ℕ) :
    |ent (convolve (rescale (n + 13) (d + u) p) (interval 1 (2 ^ (d + u) * M))) -
      (ent (convolve (rescale n u q) (interval 1 (2 ^ u * N))) + log 1594323)| ≤
      log 2 / 10000000 := by
  obtain ⟨hpos,h₁,h₂⟩ := hN.extend u
  have hbig : 2 ^ 42 * (2 ^ (d + u) * 2 ^ 22) ≤ 2 ^ (d + u) * M := by
    rw [Nat.mul_left_comm, ← pow_add]
    exact Nat.mul_le_mul_left _ hM
  obtain ⟨c,hc,hsc,hp,hq⟩ := shared_interval hw hs
    (fun z => 2 ^ (d + u) * X z) (fun z => high (2 ^ u * Y z)) 1
    (by positivity : 0 < 2 ^ (d + u) * (2 : ℕ) ^ 22) hbig h₁ h₂
    (fun z hz => by obtain ⟨_, hb, he⟩ := hd z hz; exact offset hn hb he u)
  rw [push_rescale hx] at hp
  rw [push_twice w (fun z => 2 ^ u * Y z) high, push_rescale hy] at hq
  have hsp : ∑ x, p x = 1 := by rw [← hx, sum_push, hs]
  have hsq : ∑ x, q x = 1 := by rw [← hy, sum_push, hs]
  have hsp' : ∑ x, convolve (rescale (n + 13) (d + u) p)
      (interval 1 (2 ^ (d + u) * M)) x = 1 := by
    have hpM : 0 < M := (by positivity : 0 < (2 : ℕ) ^ 64).trans_le hM
    rw [sum_convolve, sum_interval 1 (by positivity), sum_rescale, hsp, one_mul]
  have hsq' : ∑ x, convolve (push (rescale n u q) high)
      (interval 1 (1594323 * (2 ^ u * N))) x = 1 := by
    rw [sum_convolve, sum_interval 1 (by positivity), sum_push, sum_rescale, hsq, one_mul]
  have hlo := common_ent hc hsc hsp' hsq' hp hq (coord_size hsize)
  have hhi := common_ent hc hsc hsq' hsp' hq hp (coord_size hsize)
  rw [restored hn ((sum_rescale n u q).trans hsq) hpos] at hlo hhi
  exact abs_le.mpr ⟨by linarith only [hhi], by linarith only [hlo]⟩

variable {Ω : Type} [Fintype Ω]

private theorem entropy_comparison (hn : 1 ≤ n) (hsize : n + 13 ≤ 12000)
    (hM : 2 ^ 64 ≤ M) (hN : Fits M N d) (h : Matches Ω p q d) (u : ℕ) :
    |ent (convolve (rescale (n + 13) (d + u) p) (interval 1 (2 ^ (d + u) * M))) -
      (ent (convolve (rescale n u q) (interval 1 (2 ^ u * N))) + log 1594323)| ≤
      log 2 / 10000000 := by
  cases h with
  | intro w X Y hw hs hx hy hd =>
    exact entropy_comparison_of (w := w) (X := X) (Y := Y) hn hsize hM hN hw hs hx hy hd u

theorem compare_probe (hn : 1 ≤ n) (hsize : n + 13 ≤ 12000)
    (hM : 2 ^ 64 ≤ M) (hN : Fits M N d) (h : Matches Ω p q d) (u : ℕ) :
    |probe p M (d + u) - probe q N u| ≤ 65536 / 10000000 := by
  have he := entropy_comparison hn hsize hM hN h u
  have hlog : log ((3 : ℝ) ^ (n + 13 - 1)) = log 1594323 + log ((3 : ℝ) ^ (n - 1)) := by
    have hh : (3 : ℝ) ^ (n + 13 - 1) = 1594323 * 3 ^ (n - 1) := by
      exact_mod_cast size_next hn
    rw [hh, log_mul (by positivity) (by positivity)]
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨h₁,h₃⟩ := abs_le.mp he
  unfold probe loss
  rw [hlog, abs_le]
  constructor <;> field_simp <;> linarith only [h₁,h₃]

theorem Aligned.move {F : ℕ → ℝ} {i k : ℕ}
    (h : Aligned F p M i k) (hn : 1 ≤ n) (hsize : n + 13 ≤ 12000)
    (hM : 2 ^ 64 ≤ M) (hN : Fits M N d) (hc : Matches Ω p q d) :
    Aligned F q N (i + 1) (k + d) := by
  intro u
  rw [Nat.add_assoc k, Nat.cast_succ]
  have hprev := abs_le.mp (h (d + u))
  have hloc := abs_le.mp (compare_probe hn hsize hM hN hc u)
  exact abs_le.mpr ⟨by linarith only [hprev.1, hloc.2], by linarith only [hprev.2, hloc.1]⟩

end CollatzLocal.Narrow.Sweep
end

/-!
# A local block implies an aligned step

The same coupling is used twice. For the unperturbed comparison only its
first marginal matters. For the next state the physical displacement on
each positive edge enters the estimate.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Sweep

open Finset Real FourRoute FourRoute.Smooth
open Block (Coord)

variable {n m D s t : ℕ} {G : Finset ℕ}
variable {p : Coord (n + 13) → ℝ} {w : Fin 1594323 → ℝ}
variable {A V : Fin 1594323 → Coord n → ℝ}

/-- After reinstating the low digits, the displacement is small relative
to the initial interval of 2^64 or more positions. -/
def Tame (d : ℕ) (v : Fin 1594323) (z : Coord n) : Prop :=
  ∃ a : ℤ, (a : Coord n) = z ∧ |1594323 * a - 2 ^ d * (v.val : ℤ)| ≤ 2 ^ d * 2 ^ 22

structure Motion (m s t : ℕ) (p : Coord (n + 13) → ℝ) (w : Fin 1594323 → ℝ)
    (A V : Fin 1594323 → Coord n → ℝ) : Prop where
  weights : ∀ v, 0 ≤ w v
  normalized : ∑ v, w v = 1
  nn : ∀ v x, 0 ≤ A v x
  dst : ∀ v x, 0 ≤ V v x
  split : ∀ v x, p (pack v x) = w v * A v x
  input : ent p ≤ log 1594323 + (∑ v, w v * ent (A v))
  joint : ∃ M : Fin 1594323 → Coord n → Coord n → ℝ, ∀ v,
    Transport (fun x y => Tame (m + 91) v (y - x)) (rescale n (m + 91) (A v)) (V v) (M v)
  bill : ∀ L : ℕ, 2 ^ 134 ≤ L → ∀ v,
    let U := rescale n (m + 91) (A v)
    let W := convolve U (interval (2 ^ m) L)
    ((t : ℝ) / (s + t)) * (ent (convolve W (interval 1 (2 ^ m))) - ent W) ≤
      ent (V v) - ent (A v) + log 2 / 16000

def LocalBlocks (G : Finset ℕ) : Prop :=
  ∀ {n e D m s t : ℕ} {p : Coord (n + 13) → ℝ},
    2400 ≤ n → n + 13 ≤ 12000 → m + 91 ≤ e → m ≤ D →
    0 < s → CubeGain D 8 s t → State G (n + 13) e p →
    ∃ w A V, Motion m s t p w A V ∧ State G n (e - (m + 91)) (mix w V)

private theorem zero_shift (hn : 1 ≤ n) (v : Fin 1594323) (x : Coord n) :
    ∃ c : ℤ, |c| ≤ 2 ^ 91 * 2 ^ 22 ∧
      high (2 ^ 91 * x) = 2 ^ 91 * pack v x + (c : Coord (n + 13)) := by
  refine ⟨-(2 ^ 91 * (v.val : ℤ)), ?_, ?_⟩
  · have hv : (v.val : ℤ) ≤ 2 ^ 22 := by have h := v.isLt; omega
    rw [abs_neg, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 ^ 91 * (v.val : ℤ))]
    exact mul_le_mul_of_nonneg_left hv (by positivity)
  have h : (((2 ^ 91 : ℤ) * x.val : ℤ) : Coord n) = 2 ^ 91 * x := by
    rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [high_int hn h, pack_eq]
  unfold high
  push_cast
  ring

private theorem tame_shift (hn : 1 ≤ n) {v : Fin 1594323} {d : ℕ} {x y : Coord n}
    (ht : Tame d v (y - 2 ^ d * x)) :
    ∃ c : ℤ, |c| ≤ 2 ^ d * 2 ^ 22 ∧
      high y = 2 ^ d * pack v x + (c : Coord (n + 13)) := by
  obtain ⟨a, ha, hb⟩ := ht
  refine ⟨_, hb, ?_⟩
  have h : (((2 ^ d : ℤ) * x.val + a : ℤ) : Coord n) = y := by
    push_cast
    rw [ZMod.natCast_zmod_val, ha, add_sub_cancel]
  rw [high_int hn h, pack_eq]
  unfold high
  push_cast
  ring

private theorem match_from_sample {ι : Type} [Fintype ι] {a d : ℕ}
    {B U : Coord n → ℝ} (pack : ι → Coord n → Coord (n + 13))
    (R : ι → Coord n → Coord n → Prop)
    (low : ∀ v x, ∃ c : ℤ, |c| ≤ 2 ^ a * 2 ^ 22 ∧
      high (2 ^ a * x) = 2 ^ a * pack v x + (c : Coord (n + 13)))
    (actual : ∀ v x y, R v (2 ^ d * x) y →
      ∃ c : ℤ, |c| ≤ 2 ^ d * 2 ^ 22 ∧ high y = 2 ^ d * pack v x + (c : Coord (n + 13)))
    (h : ∃ f : ι × Coord n × Coord n → ℝ,
      (∀ z, 0 ≤ f z) ∧ (∑ z, f z = 1) ∧
      push f (fun z => pack z.1 z.2.1) = p ∧
      push f (fun z => z.2.1) = B ∧ push f (fun z => z.2.2) = U ∧
      ∀ z, 0 < f z → R z.1 (2 ^ d * z.2.1) z.2.2) :
    Matches (ι × Coord n × Coord n) p (rescale n a B) a ∧
      Matches (ι × Coord n × Coord n) p U d := by
  obtain ⟨f,hf,hfs,hp,hA,hV,hedge⟩ := h
  constructor
  · exact ⟨f, fun z => pack z.1 z.2.1, fun z => 2 ^ a * z.2.1, hf, hfs, hp,
      push_rescale (n := n) hA a, fun z _ => low z.1 z.2.1⟩
  · exact ⟨f, fun z => pack z.1 z.2.1, fun z => z.2.2, hf, hfs, hp, hV,
      fun z hz => actual z.1 z.2.1 z.2.2 (hedge z hz)⟩

theorem Motion.matches (h : Motion m s t p w A V) (hn : 1 ≤ n) (hs : ∑ x, p x = 1) :
    Matches (Sample n) p (rescale n 91 (mix w A)) 91 ∧
      Matches (Sample n) p (mix w V) (m + 91) := by
  obtain ⟨M,ht⟩ := h.joint
  exact match_from_sample (a := 91) (d := m + 91) (p := p) (B := mix w A) (U := mix w V)
    pack (fun v x y => Tame (m + 91) v (y - x)) (zero_shift hn)
    (fun v x y => tame_shift (v := v) (d := m + 91) (x := x) (y := y) hn)
    (sample_law hn h.weights hs h.split ht)

theorem Motion.gain (h : Motion m s t p w A V) (hn : 1 ≤ n) (hs : 0 < s)
    {L : ℕ} (hL : 2 ^ 134 ≤ L) :
    (t : ℝ) * (probe (rescale n 91 (mix w A)) L m - probe (rescale n 91 (mix w A)) L 0) ≤
      (s + (t : ℝ)) * (loss p - loss (mix w V) + 65536 / 16000) := by
  have hg := average_gain (A := A) (V := V) (U := fun v => rescale n (m + 91) (A v))
    h.weights h.normalized (fun v => rescale_nonneg _ (h.nn v)) h.dst
    (interval_nonneg (2 ^ m) L) (interval_nonneg 1 (2 ^ m))
    (sum_interval 1 (by positivity)) (by positivity : 0 ≤ (t : ℝ) / (s + t)) (h.bill L hL)
  have hstep := interval_step (mix w A) 91 m L
  rw [Nat.add_comm 91 m] at hstep
  rw [mix_scaled, ← hstep] at hg
  have hid : log ((3 : ℝ) ^ (n + 13 - 1)) = log 1594323 + log (3 ^ (n - 1)) := by
    have hh : (3 : ℝ) ^ (n + 13 - 1) = 1594323 * 3 ^ (n - 1) := by
      exact_mod_cast size_next hn
    rw [hh, log_mul (by positivity) (by positivity)]
  unfold probe loss
  rw [hid, rescale_rescale, rescale_rescale, Nat.add_comm 91 m, Nat.add_zero, pow_zero, one_mul]
  exact scaled_gain (by exact_mod_cast hs) (Nat.cast_nonneg _) h.input hg

noncomputable def increments (F : ℕ → ℝ) (j : ℕ) : ℝ := F (j + 1) - F j

theorem aligned_rule (hb : LocalBlocks G) (F : ℕ → ℝ)
    (hs : 0 < s) (hg : CubeGain D 8 s t) :
    ActiveRule (checkpoint G F) (increments F) (D + 91) s t := by
  intro n e i k d u hn hmax hi hd hlim he hstate
  obtain ⟨p,M,hp,hM,rfl,ha⟩ := hstate
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, d = m + 91 := ⟨d - 91, by omega⟩
  obtain ⟨w,A,V,hmove,hnext⟩ := hb hn hmax he (by omega : m ≤ D) hs hg hp
  have hn' : 1 ≤ n := by omega
  obtain ⟨hpre,hpost⟩ := hmove.matches hn' hp.sum
  have hfit := section_fits hM
  have hlarge := section_large hM
  have hbefore := ha.move hn' hmax hM hfit hpre
  have hend : Fits M (2 ^ m * sectionLength M) (m + 91) := by
    rw [Nat.add_comm m 91]
    exact hfit.extend m
  have hafter := ha.move hn' hmax hM hend hpost
  have hlength : 2 ^ 64 ≤ 2 ^ m * sectionLength M :=
    (show 2 ^ 64 ≤ sectionLength M by omega).trans
      (Nat.le_mul_of_pos_left _ (by positivity))
  refine ⟨_, ⟨_, _, hnext, hlength, rfl, hafter⟩, ?_⟩
  have h₀ := hbefore 0
  have h₁ := hbefore m
  rw [Nat.add_zero] at h₀
  rw [Nat.add_assoc, Nat.add_comm 91 m] at h₁
  unfold increments
  rw [piece_eq F k (by omega : 91 ≤ m + 91)]
  exact charge_aligned (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by omega) h₀ h₁
    (hmove.gain hn' hs hlarge)

end CollatzLocal.Narrow.Sweep
end
