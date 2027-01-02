module
public import FanGaleDefs
import Mathlib.Data.Nat.ModEq

/-! A binary prefix, an observed address and a fixed lap determine one
decoder slice. The common offset is unique modulo the product of the
two observation moduli. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Gale
open Finset Forecast
set_option maxHeartbeats 1500000

variable {A : Finset ℕ} {b J R l : ℕ}

private theorem offset_exists {x n c : ℕ} (hr : x < 2^(b+J)) (hj : 2^J ≤ 3^R)
    (hc : (n + (3^R-1) - x / 2^b) / 3^R = c) :
    ∃ Z, x + 2^b*(c*3^R) = Z + 2^b*n ∧ Z < 2^b*3^R ∧ Z%2^b = x%2^b := by
  have hq : x / 2^b < 3^R := by
    apply lt_of_lt_of_le _ hj
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),Nat.mul_comm,← Nat.pow_add]
    exact hr
  let m := n + (3^R-1) - x / 2^b
  have ht : m % 3^R < 3^R := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have he : m % 3^R + c*3^R = m := by
    rw [← hc,Nat.mul_comm]
    exact Nat.mod_add_div _ _
  let u := x / 2^b + c*3^R - n
  have hu : u < 3^R ∧ u + n = x / 2^b + c*3^R := by
    unfold m at ht he
    unfold u
    omega
  refine ⟨x%2^b + 2^b*u,?_,?_,Nat.add_mul_mod_self_left _ _ _ |>.trans (Nat.mod_mod _ _)⟩
  · rw [Nat.add_assoc,← Nat.mul_add,hu.2,Nat.mul_add,← Nat.add_assoc,Nat.mod_add_div]
  · have h := Nat.mul_le_mul_left (2^b) (Nat.succ_le_of_lt hu.1)
    rw [Nat.mul_succ] at h
    have := Nat.mod_lt x (Nat.two_pow_pos b)
    omega

private theorem trit_address {a : Item} {k z Z c : ℕ} (hl : R ≤ l)
    (hw : sound J a) (hk : rank a.2 = k)
    (hz : walk a.1 a.2 % 3^level R k = z)
    (he : code l (b+J) a.1 + 2^b*(c*3^R) = Z + 2^b*num a.2) :
    Z ≡ 2^b*(3^k*z) [MOD 3^R] := by
  have hh : Z + 2^b*num a.2 ≡ code l (b+J) a.1 [MOD 3^R] := by
    rw [← he,← Nat.mul_assoc]
    unfold Nat.ModEq
    rw [Nat.add_mul_mod_self_right]
  have ha : code l (b+J) a.1 ≡ 2^b*(3^k*walk a.1 a.2 + num a.2) [MOD 3^R] := by
    rw [← hk,affine hw.1,hw.2,← Nat.mul_assoc,← Nat.pow_add]
    exact (Nat.mod_modEq _ _).of_dvd (Nat.pow_dvd_pow _ hl)
  rw [Nat.mul_add] at ha
  have ht : 3^k*walk a.1 a.2 ≡ 3^k*z [MOD 3^R] := by
    have h := (Nat.mod_modEq (walk a.1 a.2) (3^level R k)).symm.mul_left' (3^k)
    rw [hz,← Nat.pow_add] at h
    exact h.of_dvd (Nat.pow_dvd_pow _ (by unfold level; omega))
  exact (Nat.ModEq.add_right_cancel' _ (hh.trans ha)).trans (ht.mul_left _)

theorem row_bound {S : Finset Item} {k z p c : ℕ}
    (hr : ∀ x ∈ A, code l (b+J) x < 2^(b+J))
    (hx : ∀ x ∈ A, x%3 ≠ 0) (hj : 2^J ≤ 3^R) (hl : R ≤ l)
    (hs : ∀ a ∈ S, a.1 ∈ A ∧ sound J a ∧
      view R a = (k,z) ∧ code l (b+J) a.1%2^b = p ∧
      lap (code l (b+J)) b R a = c) :
    (∑ a ∈ S, Read.amount A (code l (b+J)) b J a) ≤
      ((A.filter (fun x => code l (b+J) x%2^b = p)).card : ℝ) := by
  rcases S.eq_empty_or_nonempty with h|⟨a,ha⟩
  · rw [h,sum_empty]
    exact Nat.cast_nonneg _
  have locate (q : Item) (hq : q ∈ S) :
      ∃ Z, Read.Slice A (code l (b+J)) b J k Z (2^b*(c*3^R)) z q ∧
        Z < 2^b*3^R ∧ Z%2^b = p ∧ Z ≡ 2^b*(3^k*z) [MOD 3^R] := by
    obtain ⟨hmem,hw,hv,hp,hc⟩ := hs q hq
    obtain ⟨hk,hz⟩ := Prod.mk.inj hv
    change rank q.2 = k at hk
    change walk q.1 q.2 % 3^level R (rank q.2) = z at hz
    rw [hk] at hz
    obtain ⟨Z,he,hlt,hmod⟩ := offset_exists (n:=num q.2) (hr _ hmem) hj hc
    have hd : 243 ∣ 3^level R k := Nat.pow_dvd_pow 3 (show 5 ≤ level R k from le_max_left _ _)
    refine ⟨Z,⟨⟨hmem,hw.2,hk,he⟩,hx _ hmem,hw.1,?_⟩,hlt,hmod.trans hp,
      trit_address hl hw hk hz he⟩
    rw [← hz,Nat.mod_mod_of_dvd _ hd]
  obtain ⟨Z,hZ,hlt,hp,ht⟩ := locate a ha
  have all_in : ∀ q ∈ S, Read.Slice A (code l (b+J)) b J k Z (2^b*(c*3^R)) z q := by
    intro q hq
    obtain ⟨W,hW,hsmall,hprefix,htrit⟩ := locate q hq
    have hmod : W ≡ Z [MOD 2^b*3^R] :=
      (Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.pow b R (by decide : Nat.Coprime 2 3))).mp
        ⟨hprefix.trans hp.symm,htrit.trans ht.symm⟩
    exact hmod.eq_of_lt_of_lt hsmall hlt ▸ hW
  have pin := (Prefix.pin_code hZ.eqn).trans (hs a ha).2.2.2.1
  simpa only [Prefix.slots,pin,Predict.cohort] using Read.budget all_in

#print axioms row_bound
end CollatzLocal.TritCube.Path.Fan.Tide.Gale
end
end

