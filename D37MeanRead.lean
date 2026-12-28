module
public import D37MeanAnchor

/-! A clipped integer primitive at an arbitrary strip endpoint. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
open Finset
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

variable {b t i k a : ℕ} {v : ℕ → ℕ}

def physical (t i k : ℕ) : ℝ := ((positive t k:ℝ)-negative t i)/((G:ℝ)*Z)
def normal : ℝ := (volume:ℝ)*2^38*Z
theorem Gpos : (0:ℝ)<G := by norm_num [G]
theorem Zpos : (0:ℝ)<Z := by exact_mod_cast scale_pos
theorem Vpos : (0:ℝ)<volume := by norm_num [volume]
theorem normal_pos : 0 < normal := mul_pos (mul_pos Vpos (by positivity)) Zpos

theorem low_credit (h : Stationary profile) (e : Edges v) (ha : Location v t i k a)
    (hz : clip t i k = 0) (b : ℕ) :
    endpointCredit v b t a = 0 := by
  have he := anchored h e ha b
  obtain ⟨hi,h1,_,_,_⟩ := ha
  rw [hz] at h1
  have hh : pos profile (foot a) = 0 :=
    Nat.eq_zero_of_le_zero (Nat.le_of_mul_le_mul_right (by rw [Nat.zero_mul]; exact h1) scale_pos)
  have hc := (pos_le h hi.le (Nat.zero_le N)).mp (hh.trans h.start.symm).le
  rw [he,hz,Nat.eq_zero_of_le_zero hc,area,sum_range_zero,Nat.mul_zero,Nat.zero_sub,
    Nat.zero_mul,Nat.add_zero]

theorem high_credit (h : Stationary profile) (e : Edges v) (ha : Location v t i k a)
    (hz : clip t i k = 2^30*Z) (b : ℕ) :
    endpointCredit v b t a = Z*area profile b 37 t N := by
  have he := anchored h e ha b
  obtain ⟨hi,_,h1,_,_⟩ := ha
  rw [hz] at h1
  have hh : pos profile N ≤ pos profile (foot a+1) := by
    rw [pos,h.stop]
    exact Nat.le_of_mul_le_mul_right h1 scale_pos
  have hc : N = foot a+1 := le_antisymm ((pos_le h le_rfl hi).mp hh) (show foot a+1≤N from hi)
  have hm : clip t i k = pos profile (foot a+1)*Z := by rw [←hc,pos,h.stop,hz]
  rw [he,hm, ← Nat.sub_mul]
  conv_rhs => rw [hc,area,sum_range_succ,← area]
  rw [Nat.mul_add,Nat.mul_comm (_-_) Z,Nat.mul_assoc]

private theorem normalized (s z A W x q : ℝ) (hs : 0<s) (hz : 0<z) :
    (z*A+(q-x*z)*W)/(s*2^38*z) = A/(s*2^38) +
      (q/(2^17*z)-x/2^17)*(W/(s*2^21)) := by field_simp

theorem center_read (h : Stationary profile) (e : Edges v) (ha : Location v t i k a)
    (hq : negative t i ≤ positive t k) (hu : positive t k-negative t i ≤ 2^30*Z) (b : ℕ) :
    (mesh h b).Reads 37 t (physical t i k) ((endpointCredit v b t a:ℝ)/normal) := by
  have he := anchored h e ha b
  obtain ⟨hi,h1,h2,_,_⟩ := ha
  have hc : (clip t i k:ℝ) = (positive t k:ℝ)-negative t i := by
    rw [clip,min_eq_right hu,Nat.cast_sub hq]
  have hp := Gpos
  have hz := Zpos
  have hv := Vpos
  rw [physical,←hc]
  refine Or.inr (Or.inr ⟨foot a,hi,?_,?_,?_⟩)
  · change (pos profile (foot a):ℝ)/G ≤ _
    rw [show (clip t i k:ℝ)/((G:ℝ)*Z)=((clip t i k:ℝ)/Z)/G by field_simp,div_le_div_iff_of_pos_right hp,le_div_iff₀ hz]
    exact_mod_cast h1
  · change _ ≤ (pos profile (foot a+1):ℝ)/G
    rw [show (clip t i k:ℝ)/((G:ℝ)*Z)=((clip t i k:ℝ)/Z)/G by field_simp,div_le_div_iff_of_pos_right hp,div_le_iff₀ hz]
    exact_mod_cast h2
  change pos profile (foot a)*Z ≤ clip t i k at h1
  rw [he,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h1,Nat.cast_mul,
    accum_area h hi.le, Mesh.height,read_mesh h b _ _ hi.le]
  simp only [normal, mesh, Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have hg : (G:ℝ)=2^17 := by norm_num [G]
  rw [hg]
  exact normalized _ _ _ _ _ _ hv hz

theorem read_endpoint (h : Stationary profile) (e : Edges v)
    (ha : Location v t i k a) (b : ℕ) :
    (mesh h b).Reads 37 t (physical t i k) ((endpointCredit v b t a:ℝ)/normal) := by
  have hz := Zpos
  have hp := Gpos
  rcases le_total (positive t k) (negative t i) with hlo|hlo
  · refine Or.inl ⟨?_,?_⟩
    · rw [physical]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast hlo)) (mul_pos hp hz).le
    rw [low_credit h e ha (by simp [clip,Nat.sub_eq_zero_of_le hlo]),Nat.cast_zero,zero_div]
  rcases le_total (positive t k-negative t i) (2^30*Z) with hu|hu
  · exact center_read h e ha hlo hu b
  refine Or.inr (Or.inl ⟨?_,?_⟩)
  · have hh : (2:ℝ)^30*Z ≤ (positive t k:ℝ)-negative t i := by
      rw [← Nat.cast_sub hlo];exact_mod_cast hu
    rw [physical,le_div_iff₀ (mul_pos hp hz),show (G:ℝ)=2^17 by norm_num [G]]
    linarith only [hh]
  change _ = (mesh h b).accum 37 t N
  rw [high_credit h e ha (min_eq_left hu), Nat.cast_mul, accum_area h le_rfl,normal]
  rw [mul_comm (Z:ℝ), mul_div_mul_right _ _ hz.ne']

#print axioms high_credit
#print axioms read_endpoint
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
