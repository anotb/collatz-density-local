module
public import D37MeanReach

/-! The stationary profile times each conditional multiplier is a lower
solution for every possible fine-cell branch. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
open Finset
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

variable {b i j t u v : ℕ} {f : ℕ → ℕ}

def scaled (f : ℕ → ℕ) (b j t i : ℕ) := ht f i * atCount b t j (partOf f i)

theorem flow (h : Stationary f) (hb : b < 2) (hi : i<N)
    (hl : 67 ≤ t) (ht' : t < stage j)
    (hu : touches (pos f) N 1 0 (2*pos f i) (2*pos f (i+1)) u)
    (hv : touches (pos f) N 3 G (2*pos f i) (2*pos f (i+1)) v) :
    3*scaled f b j t i ≤ 3*scaled f b j (t+1) u + scaled f b (j+1) (t+1) v := by
  let c := partOf f i
  have hc : c < M := (inside h hi).1
  have hi' : part (f i) = c := (ite_eq_left hi : partOf f i = part (f i)).symm
  obtain ⟨_,hq,hq',h0,h1⟩ := grid_ok hc
  obtain ⟨_,_,_,_,_,hu',hv',he,hp0,hp1⟩ := h.checked i hi
  rw [hi'] at hp0 hp1
  have h0' : w0 (grid c) ≤ 3 := ((Nat.mod_lt _ (by decide : 0 < 2)).le.trans (by decide))
  have hI : j0 (f i) ≤ 3 := ((Nat.mod_lt _ (by decide : 0 < 2)).le.trans (by decide))
  have hJ : j1 (f i) ≤ 3 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide : 0<4))
  have hu0 := get4 (x_lt h) (f:=ht f) h.last hI hu' hu
  have hv0 := get4 (x_lt h) (f:=ht f) h.last hJ hv' hv
  have hu1 := get4 y_lt (f:=atCount b (t+1) j) (at_outside _ _ _ le_rfl)
    h0' h0 (coarsen h hi hu)
  have hv1 := get4 y_lt (f:=atCount b (t+1) (j+1)) (at_outside _ _ _ le_rfl)
    (hq'.trans (by decide)) h1 (coarsen h hi hv)
  have hr := linear_bound hq he hp0 hp1 (propagate hb hl ht' hc)
  unfold scaled
  rw [← Nat.mul_assoc,← Nat.mul_assoc]
  exact hr.trans (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ hu0) hu1)
    (Nat.mul_le_mul hv0 hv1))

def mesh (h : Stationary f) (b : ℕ) : Mesh where
  size := N
  x i := (pos f i:ℝ)/G
  denom := volume*2^21
  value := scaled f b
  start := by rw [pos,h.start,Nat.cast_zero,zero_div]
  stop := by rw [pos,h.stop];norm_num [G]
  asc i hi := div_lt_div_of_pos_right (by exact_mod_cast x_lt h i hi) (by norm_num [G])
  pos := by decide +kernel

theorem read_mesh (h : Stationary f) (b j t : ℕ) (hu : u ≤ N) :
    (mesh h b).z j t u = scaled f b j t u := by
  rcases lt_or_eq_of_le hu with hu|rfl
  · exact ite_eq_left hu
  rw [Mesh.z,ite_eq_right (show ¬N < (mesh h b).size from lt_irrefl N),scaled,ht,h.last,zero_mul]

theorem meets_left (h : Stationary f) (b : ℕ)
    (hm : (mesh h b).meets (2*(mesh h b).x i) (2*(mesh h b).x (i+1)) u) :
    touches (pos f) N 1 0 (2*pos f i) (2*pos f (i+1)) u := by
  rcases hm with ⟨hu,h1,h2⟩|⟨hu,h1|h2⟩
  · simp only [mesh,G] at h1 h2
    push_cast at h1 h2
    refine Or.inl ⟨hu,?_,?_⟩
    · exact_mod_cast (by linarith only [h1] : 1*(pos f u:ℝ)+0 < 2*pos f (i+1))
    exact_mod_cast (by linarith only [h2] : 2*(pos f i:ℝ) < 1*pos f (u+1)+0)
  · simp only [mesh,G] at h1
    exact (not_lt.mpr (by positivity) h1).elim
  refine Or.inr ⟨hu,Or.inr ?_⟩
  have he : pos f N = 2^30 := h.stop
  simp only [mesh,G] at h2
  push_cast at h2
  rw [he]
  exact_mod_cast (by linarith only [h2] : 1*(2:ℝ)^30+0 < 2*pos f (i+1))

theorem meets_right (h : Stationary f) (b : ℕ)
    (hm : (mesh h b).meets ((2*(mesh h b).x i-1)/3) ((2*(mesh h b).x (i+1)-1)/3) v) :
    touches (pos f) N 3 G (2*pos f i) (2*pos f (i+1)) v := by
  rcases hm with ⟨hv,h1,h2⟩|⟨hv,h1|h2⟩
  · simp only [mesh,G] at h1 h2
    push_cast at h1 h2
    refine Or.inl ⟨hv,?_,?_⟩
    · unfold G
      exact_mod_cast (by linarith only [h1] : 3*(pos f v:ℝ)+131072 < 2*pos f (i+1))
    unfold G
    exact_mod_cast (by linarith only [h2] : 2*(pos f i:ℝ) < 3*pos f (v+1)+131072)
  · simp only [mesh,G] at h1
    push_cast at h1
    refine Or.inr ⟨hv,Or.inl ?_⟩
    unfold G
    exact_mod_cast (by linarith only [h1] : 2*(pos f i:ℝ) < 131072)
  refine Or.inr ⟨hv,Or.inr ?_⟩
  have he : pos f N = 2^30 := h.stop
  simp only [mesh,G] at h2
  push_cast at h2
  rw [he]
  unfold G
  exact_mod_cast (by linarith only [h2] : 3*(2:ℝ)^30+131072 < 2*pos f (i+1))

theorem branches (h : Stationary f) (hb : b<2) (hl : 67 ≤ t) (ht : t < stage j) :
    (mesh h b).Branches j t := by
  intro i hi u hu v hv h0 h1
  rw [read_mesh h b j t (show i≤N from Nat.le_of_lt hi),read_mesh h b _ _ hu,read_mesh h b _ _ hv]
  exact flow h hb hi hl ht (meets_left h b h0) (meets_right h b h1)

#print axioms flow
#print axioms branches
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
