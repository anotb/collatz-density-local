module

public import FourthWitnesses
public import Level.Five.GateNarrowFourthTime
public import Level.Five.GateNarrowLateSeedLift

/-!
# Finishing a crossing

An entry is the prefix immediately before the one in the least legal
crossing exponent. The short completion can replace that one by a longer
binary word. Its leading zeros choose the exponent in the same parity
class. Each of the retained suffixes decreases the clock excess.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth

open Finset CollatzPosDens.Level.FixedTime Five Completion

set_option exponentiation.threshold 2500

variable {N t : ℕ} {p v : BWord}

noncomputable def canonical (p : BWord) : ℝ := (bwt p : ℝ) * (3 / 2)

theorem canonical_pos (p : BWord) : 0 < canonical p :=
  mul_pos (Rat.cast_pos.mpr (bwt_pos p)) (by norm_num)

/-- Local conditions at the last doubling before the crossing one. -/
structure Entry (N t : ℕ) (p : BWord) : Prop where
  valid : BValid (t : ℚ) p
  source : clockSrc t p % 3 = 2
  offset : (boff p : ℝ) ≤ 63 / 64
  lower : 16 * (t : ℝ) < canonical p * N
  upper : canonical p * N ≤ 64 * t
  clock : 2 * ones p ≤ p.length + 1959

/-- The exact integer ticket reconstructs the true weight of every completion. -/
theorem ticket_weight (p : BWord) (ho : 1 ≤ ones v) (hl : v.length ≤ 13) :
    4096 * (bwt (p ++ v) : ℝ) = canonical p * ticket v := by
  have h₁ : (3 : ℝ) ^ ones v = 3 * 3 ^ (ones v - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel ho]
  have h₂ : (2 : ℝ) ^ (13 - v.length) * 2 ^ v.length = 8192 := by
    rw [← pow_add, Nat.sub_add_cancel hl]
    norm_num
  have hw : (bwt v : ℝ) * 2 ^ v.length = 3 ^ ones v := by
    exact_mod_cast bwt_mul_two_pow v
  rw [canonical, ticket, bwt_append, Rat.cast_mul]
  push_cast
  apply mul_right_cancel₀ (by positivity : (2 : ℝ)^v.length ≠ 0)
  calc
    _ = 4096 * (bwt p : ℝ) * ((bwt v : ℝ) * 2 ^ v.length) := by ring
    _ = (bwt p : ℝ) * (3 / 2) * 3 ^ (ones v - 1) *
          (2 ^ (13 - v.length) * 2 ^ v.length) := by rw [hw, h₁, h₂]; ring
    _ = _ := by ring

def Finished (N t : ℕ) (v : BWord) : Prop :=
  BValid (t : ℚ) v ∧ v.getLast? = some true ∧ (boff v : ℝ) ≤ 1 ∧
    (t : ℝ) < (bwt v : ℝ) * N ∧ (bwt v : ℝ) * N ≤ 2.5 * t ∧
    2 * (ones v : ℝ) - v.length ≤ 1958

private theorem Entry.small (h : Entry N t p) (ht : 0 < t) (hN : 2 ^ 1200 * t ≤ N) :
    (bwt p : ℝ) * 8192 ≤ 1 / 64 := by
  have ha : 2 ^ 26 * t ≤ N := (Nat.mul_le_mul_right t
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 26 ≤ 1200))).trans hN
  have hb : (2 : ℝ)^26 * t ≤ N := by exact_mod_cast ha
  have hc := (mul_le_mul_of_nonneg_left hb (canonical_pos p).le).trans h.upper
  rw [canonical] at hc
  apply (mul_le_mul_iff_of_pos_right (Nat.cast_pos.mpr ht : (0 : ℝ) < t)).mp
  linarith only [hc, Nat.cast_nonneg (α := ℝ) t]

private theorem Entry.off (h : Entry N t p) (ht : 0 < t) (hN : 2 ^ 1200 * t ≤ N)
    (hl : v.length ≤ 13) : (boff (p ++ v) : ℝ) ≤ 1 := by
  have hc : (boff v : ℝ) ≤ 8192 := by
    have h₀ := Rat.cast_le (K := ℝ) |>.mpr (boff_le v)
    push_cast at h₀
    exact h₀.trans ((sub_le_self _ zero_le_one).trans
      ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3/2) hl).trans (by norm_num)))
  rw [boff_append, Rat.cast_add, Rat.cast_mul]
  linarith only [h.offset, h.small ht hN, mul_le_mul_of_nonneg_left hc
    (Rat.cast_nonneg.mpr (bwt_pos p).le)]

private theorem Entry.size (h : Entry N t p) :
    320 ≤ 20480 * (t : ℝ) / (canonical p * N) ∧
    20480 * (t : ℝ) / (canonical p * N) < 1280 := by
  have hp : 0 < canonical p * N :=
    lt_of_le_of_lt (by positivity) h.lower
  rw [le_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> linarith only [h.upper, h.lower]

theorem Entry.finish (h : Entry N t p) (ht : 0 < t) (hN : 2 ^ 1200 * t ≤ N) :
    ∃ S : Finset BWord, (573/4096 : ℝ) * canonical p ≤ ∑ v ∈ S, (bwt (p ++ v) : ℝ) ∧
      ∀ v ∈ S, Finished N t (p ++ v) := by
  obtain ⟨S, hm, hs⟩ := supply h.source h.size.1 h.size.2
  refine ⟨S, ?_, ?_⟩
  · have hw (v : BWord) (hv : v ∈ S) := ticket_weight p (hs v hv).2.2.1 (hs v hv).2.2.2.2.1
    have hw' := sum_congr (s₁ := S) rfl hw
    rw [← mul_sum, ← mul_sum] at hw'
    have ha : (573 : ℝ) ≤ ∑ v ∈ S, (ticket v : ℝ) := by exact_mod_cast hm
    linarith only [hw', mul_le_mul_of_nonneg_left ha (canonical_pos p).le]
  intro v hv
  obtain ⟨hv', he, ho, _, hl, hc, h₁, h₂⟩ := hs v hv
  have hp : 0 < canonical p * N := lt_of_le_of_lt (by positivity) h.lower
  rw [le_div_iff₀ hp] at h₁
  rw [div_lt_iff₀ hp] at h₂
  have hw := congrArg (fun x : ℝ => x * N) (ticket_weight p ho hl)

  refine ⟨?_, ?_, h.off ht hN hl, by linarith only [hw, h₂], by linarith only [hw, h₁], ?_⟩
  · rw [BValid, bsrc_append, clockSrc_eq ht h.valid]
    exact hv'
  · exact List.getLast?_append_of_ne_nil p (by intro hz; simp [hz] at he) |>.trans he
  rw [ones_append, List.length_append]
  have hb : 2 * (ones p + ones v) ≤ p.length + v.length + 1958 := by
    have := h.clock
    omega
  have hb' : 2 * ((ones p + ones v : ℕ) : ℝ) ≤ (↑(p.length + v.length : ℕ) : ℝ) + 1958 :=
    by exact_mod_cast hb
  linarith only [hb']

/-- Sum the completed words by their unique entry. -/
theorem visit_of_entries {A : Finset BWord} (ht : 0 < t) (hN : 2 ^ 1200 * t ≤ N)
    (hp : BPrefixFree A) (he : ∀ p ∈ A, Entry N t p)
    (hm : 3 / 2 ^ 120 ≤ (573/4096 : ℝ) * ∑ p ∈ A, canonical p) : Visit 1959 120 N t := by
  classical
  choose! S hs using fun p hp => (he p hp).finish ht hN
  refine ⟨A.biUnion (fun p => (S p).image (fun v => p ++ v)), ?_, ?_⟩
  · rw [seed_prefix_sum hp]
    rw [mul_sum] at hm
    exact hm.trans (sum_le_sum fun p h => (hs p h).1)
  intro w hw
  obtain ⟨p, ha, hm⟩ := mem_biUnion.mp hw
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hm
  obtain ⟨a,b,c,d,e,f⟩ := (hs p ha).2 v hv
  exact ⟨a,b,c,d,e,by rw [show ((1959 : ℕ) : ℝ) - 1 = 1958 by norm_num]; exact f⟩

#print axioms ticket_weight
#print axioms Entry.finish
#print axioms visit_of_entries

end CollatzLocal.Narrow.Fourth
end

