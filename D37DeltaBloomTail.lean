module
public import D37DeltaWinterBrook
public import D37VisitDigits

/-! Count the event of reaching the required number of marks by a fixed
time. The digits enumerate the number of *unmarked* positions. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Source.Contact.Brook
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime LowProof
open Pulse (rich weight total)
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 250000

def amount (s h : ℕ) : ℕ :=
  let B := 2^(s+2)
  ((1+B)^s &&& ((1 <<< ((s+2)*(s-h+1))) - 1)) % (B-1)

theorem amount_eq {s h : ℕ} (hh : h ≤ s) : amount s h = (rich h s).card := by
  let B := 2^(s+2)
  have fact : 2^s < B-1 := by
    have e : B = 2^s*4 := by unfold B; rw [pow_add]; rfl
    have := Nat.two_pow_pos s
    omega
  have hB : 1 < B := by have := Nat.two_pow_pos s; omega
  let d := fun x => s-J x s
  have hr : (range (2^s)).filter (fun x => d x < s-h+1) = rich h s := by
    ext x
    simp only [rich,mem_filter,d,Nat.lt_succ_iff]
    apply and_congr_right
    intro _
    rw [Nat.sub_le_iff_le_add]
    constructor
    · intro e
      have t : s-h+h=s := Nat.sub_add_cancel hh
      exact Nat.le_of_add_le_add_left (by rw [t];exact e : s-h+h ≤ s-h+J x s)
    · intro e
      have := Nat.add_le_add_left e (s-h)
      rwa [Nat.sub_add_cancel hh] at this
  have he : (1+B)^s % B^(s-h+1) = Calendar.Digits.code B (rich h s) d := by
    have h := Calendar.Digits.low (A:=range (2^s)) (f:=fun _ => 1) (Nat.le_of_lt hB)
      (by simpa using fact.trans_le (Nat.sub_le _ _)) d (s-h+1)
    rw [hr] at h
    rw [← total]
    simpa only [weight,one_pow,one_mul,Calendar.Digits.code,d] using h
  have ht := Calendar.Digits.mass_code hB
    (lt_of_le_of_lt (card_filter_le _ _) ((card_range _).le.trans_lt fact) : (rich h s).card < B-1) d
  rw [amount,Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod,pow_mul]
  exact (congrArg (· % (B-1)) he).trans ht

def bonus (j : Fin 33) := if j.val=0 then 0 else if j.val=1 then 2 else if j.val<6 then 3 else 4

theorem test : ∀ j : Fin 33, let r := row j
    r.h ≤ r.s ∧ amount r.s r.h * 2^(r.k+bonus j) ≤ 2^r.s := by decide +kernel

theorem thin (j : Fin 33) :
    (rich (row j).h (row j).s).card*2^((row j).k+bonus j) ≤ 2^(row j).s := by
  rw [← amount_eq (test j).1]
  exact (test j).2

#print axioms amount_eq
#print axioms thin
end CollatzLocal.Narrow.DensityRoute.Port.Source.Contact.Brook
end
