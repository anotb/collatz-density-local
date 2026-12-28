module
public import D37NoiseBands

/-! A residue histogram at the stopping bit. A strict real margin
recovers the integer rounding of the spacing estimate. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000

def heads (d : Datum) (s i : ℕ) := guarded d.origin d.h d.lo d.hi s i i
def rate (q H : ℕ) : ℝ := 3*2^65*3^q/2^H
def head (d : Datum) (s i q u : ℕ) : ℝ :=
  rate q (d.h+s) * ∑ w ∈ heads d s i, hit q u w
def spacing (q H J : ℕ) : Prop := 4097*2^H ≤ 2^79 * 3^q * J

instance (q H J : ℕ) : Decidable (spacing q H J) := by unfold spacing; infer_instance

theorem head_nonneg (d : Datum) (s i q u : ℕ) : 0 ≤ head d s i q u := by
  unfold head
  refine mul_nonneg (by unfold rate; positivity) (sum_nonneg fun w _ => ?_)
  unfold hit
  split <;> norm_num

theorem strict_span {q H J : ℕ} (hc : spacing q H J) :
    (1/2^67+1/2^79-500/2^100 : ℝ)*2^H/3^q < J := by
  unfold spacing at hc
  have h : (4097:ℝ)*2^H ≤ 2^79 * 3^q * J := by exact_mod_cast hc
  rw [div_lt_iff₀ (by positivity : (0:ℝ) < 3^q)]
  linarith only [h,show (0:ℝ) < 2^H by positivity]

theorem guard_count {d : Datum} {q J s : ℕ} (hc : spacing q (d.h+s) J)
    (hs : s ≤ 3000) (i u : ℕ) : (∑ w ∈ heads d s i, hit q u w) ≤ J := by
  let H := heads d s i
  have ha (w : BWord) (hw : w ∈ H) :
      w.length = d.h+s ∧ ones w = i ∧ d.origin ≤ (boff w:ℝ) ∧
      (boff w:ℝ) ≤ d.origin+(1/2^67+1/2^79-500/2^100) := by
    obtain ⟨hl,h1,h2,h3,h4⟩ := guarded_shape hw hs
    exact ⟨hl,le_antisymm h2 h1,h3,by linarith only [h4]⟩
  have ht := head_strip_mass (n:=q) (α:=fun _ => 1) (by norm_num :
    (0:ℝ) ≤ 1/2^67+1/2^79-500/2^100) ha (fun _ _ => le_rfl) (↑(site u))
  have he : (∑ w ∈ H, hit q u w) = ((H.filter fun w => headResidue q w = ↑(site u)).card:ℝ) := by
    simp only [hit,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have hj : (∑ w ∈ H, hit q u w) < (J:ℝ)+1 :=
    lt_of_le_of_lt ht (add_lt_add_left (strict_span hc) 1)
  change (∑ w ∈ H, hit q u w) ≤ (J:ℝ)
  rw [he] at hj ⊢
  rw [← Nat.cast_one (R:=ℝ),← Nat.cast_add,Nat.cast_lt] at hj
  exact Nat.cast_le.mpr (Nat.le_of_lt_succ hj)

theorem height {d : Datum} {q J s : ℕ} (hc : spacing q (d.h+s) J)
    (hs : s ≤ 3000) (i u : ℕ) :
    head d s i q u ≤ rate q (d.h+s)*J :=
  mul_le_mul_of_nonneg_left (guard_count hc hs i u) (by unfold rate; positivity)

def mass (d : Datum) (s i : ℕ) : ℝ := scale * (heads d s i).card / 2^(d.h+s)

theorem native_bound (d : Datum) (s i : ℕ) {q : ℕ} (hq : 37 ≤ q) :
    ∑ u ∈ indices q, head d s i q u ≤ (indices q).card * mass d s i := by
  simp only [head,← mul_sum]
  rw [sum_comm]
  refine le_trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun w _ => hit_total hq (Subset.refl (indices q)) w)
    (show 0 ≤ rate q (d.h+s) by unfold rate; positivity)) ?_
  rw [sum_const,nsmul_eq_mul,mul_one,mass,rate,indices,card_range,Nat.cast_pow,Nat.cast_ofNat]
  have hpow : (3:ℝ)^q = 3^37*3^(q-37) := by rw [← pow_add,Nat.add_sub_of_le hq]
  rw [hpow,scale]
  exact le_of_eq (by ring)

#print axioms guard_count
#print axioms height
#print axioms native_bound
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation
end
