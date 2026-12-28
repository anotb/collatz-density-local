module
public import D37MeanBuild

/-! Sufficient checks for a whole row of integer numerators. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Intake
open FourRoute hiding H
open Finset Peel CollatzPosDens CollatzPosDens.Level.FixedTime
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000
variable {n k t q : ℕ} {f g : ℕ → ℕ}

theorem rep_eq (n : ℕ) : rep n = pack n (fun _ => 1) :=
  (one_mul (rep n)).symm.trans (pack_const 1 n)

theorem as_lanes (hx : q < B^n) : q = pack n (fun i => lane i q) := by
  have hf : Bounded n (fun i => lane i q) := fun i _ => Nat.mod_lt _ B_pos
  exact ext_lane hx (packed_lt hf) fun i hi => (lane_read hf hi).symm

theorem lane_small (hq : (q &&& (4095*rep n)) = q) :
    q < B^n ∧ ∀ i < n, lane i q ≤ 4095 := by
  have h4 : Bounded n (fun _ => 4095) := fun _ _ => (by decide +kernel : 4095 < B)
  rw [pack_const] at hq
  have hb : q < B^n := hq.symm.trans_lt (Nat.and_le_right.trans_lt (packed_lt h4))
  refine ⟨hb,fun i hi => ?_⟩
  have hv : Bounded n (fun i => lane i q) := fun i _ => Nat.mod_lt _ B_pos
  have ht : Bounded n (fun i => lane i q &&& 4095) :=
    fun _ _ => Nat.and_le_right.trans_lt (by decide +kernel : 4095 < B)
  have he := congrArg (lane i) hq
  conv_lhs at he => rw [as_lanes hb,pack_and hv h4,lane_read ht hi]
  exact he.symm.le.trans Nat.and_le_right

theorem compare {f g : ℕ → ℕ}
    (hf : ∀ i < n, f i < H) (hg : ∀ i < n, g i < H)
    (hw : leVec (H*rep n) (pack n f) (pack n g) = true) :
    ∀ i < n, f i ≤ g i := by
  have hc : Bounded n (fun _ => H) := fun _ _ => HB
  have hle (i : ℕ) (hi : i<n) : f i ≤ H + g i := (hf i hi).le.trans (Nat.le_add_right ..)
  have hb : Bounded n (fun i => H+g i-f i) := by
    intro i hi
    have hh := hg i hi
    dsimp only
    rw [← BH]
    omega
  have ha : Bounded n (fun i => (H+g i-f i) &&& H) := fun _ _ => Nat.and_le_right.trans_lt HB
  rw [leVec,beq_iff_eq,pack_const,pack_add,pack_sub hle, pack_and hb hc] at hw
  intro i hi
  have h := congrArg (lane i) hw
  rw [lane_read hc hi,lane_read ha hi] at h
  have h' : H ≤ H + g i - f i := h.symm.le.trans Nat.and_le_left
  have hH : 0 < H := by decide +kernel
  omega

theorem from_strip (hk : k ≤ 37)
    (hf : ∀ i < n, f i ≤ 3*2^136)
    (ht : ∀ i < n, f i < 2^t)
    (hc : strip (rep n) (H*rep n) k (pack n f) = true) :
    ∀ i < n, Has t k (f i) := by
  have limit : 3*2^136 < H := by decide +kernel
  have hm : ∀ i < n, f i < H := fun i hi => (hf i hi).trans_lt limit
  have hb : Bounded n f := fun i hi => (hm i hi).trans HB
  induction k generalizing f with
  | zero =>
    rw [strip,beq_iff_eq] at hc
    intro i hi
    have hz : f i = 0 := by rw [←lane_read hb hi,hc]; simp [lane]
    have he : ∀ r, classNum (List.replicate r false) = 0 := by
      intro r
      induction r with
      | zero => rfl
      | succ r ih => simp [List.replicate_succ,classNum,ih]
    exact ⟨List.replicate t false,by simp,by apply List.count_eq_zero.mpr; simp,(he t).trans hz.symm⟩
  | succ k ih =>
    let d i := 3^k*trailing 195 (f i)
    have hd (i : ℕ) (hi : i<n) : d i < H := by
      exact lt_of_le_of_lt (Nat.mul_le_mul
        (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : k ≤ 36))
        (Nat.and_le_left.trans (hf i hi))) component
    have hbb : Bounded n (fun i => H-f i) := fun _ _ => (Nat.sub_le ..).trans_lt HB
    have hd' : 3^k*(pack n f &&& (H*rep n-pack n f)) = pack n d := by
      rw [pack_const,pack_sub (show ∀ i < n, f i ≤ H from fun i hi => (hm i hi).le),
        pack_and hb hbb, pack_mul]
      rfl
    rw [strip,hd',Bool.and_eq_true,Bool.and_eq_true] at hc
    have hpos := hc.1.1
    conv_lhs at hpos => arg 2; rw [rep_eq]
    have hp := compare (fun _ _ => by decide +kernel : ∀ _i < n, (1:ℕ) < H) hm hpos
    have hl := compare hd hm hc.1.2
    have hs := hc.2
    rw [pack_sub hl] at hs
    specialize ih (f:=fun i => f i-d i) (by omega)
      (fun i hi => (Nat.sub_le ..).trans (hf i hi))
      (fun i hi => (Nat.sub_le ..).trans_lt (ht i hi)) hs
      (fun i hi => (Nat.sub_le ..).trans_lt (hm i hi))
      (fun i hi => (Nat.sub_le ..).trans_lt (hb i hi))
    intro i hi
    obtain ⟨v,hv,hw,he⟩ := ih i hi
    rw [← hv]
    exact add_mark v hw (hp i hi) (by rw [hv];exact ht i hi) (hm i hi)
      (by rw [he,Nat.sub_add_cancel (hl i hi)])

#print axioms compare
#print axioms from_strip
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Intake
end
