module
public import D37TrimAngular

/-! A virtual low prefix changes the high carry by less than one
ternary period. Its residue vanishes in the normalized output group. -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Trim
open Finset _root_.CollatzLocal.Narrow.LiftReplay Bellman
open scoped Pointwise
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

open Opening
variable {d m n x y e U : ℕ} {cost : ℕ → ℕ} {slots : List ℕ}

theorem bound_period (hn : 0 < n) (hm : Lite.mWidth n = 36+m) :
    (3:ℕ)^(n-1) ≤ 22*2^m := by
  have h : (3:ℕ)^n ≤ 2^(m+6) := by
    apply (Nat.pow_le_pow_iff_left (show (200:ℕ) ≠ 0 by decide)).mp
    rw [← pow_mul,mul_comm n,pow_mul,← pow_mul (2:ℕ)]
    apply (Nat.pow_le_pow_left (by decide +kernel : (3:ℕ)^200 ≤ 2^317) n).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by unfold Lite.mWidth at hm; omega)
  rw [show 3^n=3*3^(n-1) by rw [← pow_succ',Nat.sub_add_cancel hn],pow_add] at h
  omega

private theorem cancel_trits {a : ℤ} (h : (3:ℤ)^14*a ≡ 0 [ZMOD (2:ℤ)^d]) :
    (2:ℤ)^d ∣ a := by
  obtain ⟨k,hk⟩ := Int.mod_coprime (((show Nat.Coprime 3 2 by decide).pow_left 14).pow_right d)
  push_cast at hk
  have he := h.mul_left k
  rw [← mul_assoc,mul_comm k,mul_zero] at he
  apply Int.modEq_zero_iff_dvd.mp
  simpa only [one_mul] using (hk.symm.mul_right a).trans he

private theorem quotient {P X Y l H M : ℤ} (hp : 0 ≤ P) (hl : 0 ≤ l)
    (hl' : l < 2^d) (hx : 0 ≤ X) (hx' : X < 2^d*M) (hy : 0 ≤ Y)
    (hy' : Y < 2^d*M)
    (he : (2:ℤ)^d*H + 3^14*(P*l+(Y-X)) ≡ 0 [ZMOD 2^d*M]) :
    ∃ v : ℤ, 2^d*v = P*l+(Y-X) ∧ -M < v ∧ v < M+P ∧
      H+3^14*v ≡ 0 [ZMOD M] := by
  have hh := he.of_dvd (dvd_mul_right ((2:ℤ)^d) M)
  have h₀ : (2:ℤ)^d*H ≡ 0 [ZMOD 2^d] := Int.modEq_zero_iff_dvd.mpr (dvd_mul_right ..)
  have h₁ := h₀.add_left_cancel (show (2:ℤ)^d*H+3^14*(P*l+(Y-X)) ≡ 0+0 [ZMOD 2^d] from hh)
  obtain ⟨v,hv⟩ := cancel_trits h₁
  have hr : (0:ℤ)<2^d := by positivity
  refine ⟨v,hv.symm,?_,?_,?_⟩
  · apply lt_of_mul_lt_mul_left _ hr.le
    linarith only [hv,mul_nonneg hp hl,hy,hx']
  · apply lt_of_mul_lt_mul_left _ hr.le
    linarith only [hv,mul_le_mul_of_nonneg_left hl'.le hp,hx,hy']
  · rw [hv,mul_left_comm ((3:ℤ)^14),← mul_add] at he
    exact Int.ModEq.mul_left_cancel' hr.ne' (show (2:ℤ)^d*(H+3^14*v) ≡
      2^d*0 [ZMOD 2^d*M] by rw [mul_zero];exact he)
private theorem choose_t {M base W : ℤ} {B : ℕ} (hm : 0 < M)
    (hb : 0 ≤ base) (hb' : base < M)
    (hw : -M < W) (hw' : W < M*(B+1)) (he : base ≡ W [ZMOD M]) :
    ∃ t : ℕ, t ≤ B+1 ∧ W + M*t = base + M*B := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp he
  have hl : -1 ≤ k := by
    by_contra! hh
    have := mul_le_mul_of_nonneg_left (show k ≤ -2 by omega) hm.le
    linarith only [hk,hw,hb',this]
  have hu : k ≤ ↑B := by
    by_contra! hh
    have := mul_le_mul_of_nonneg_left (show (B:ℤ)+1 ≤ k by omega) hm.le
    linarith only [hk,hw',hb,this]
  refine ⟨((B:ℤ)-k).toNat,by omega,?_⟩
  rw [Int.toNat_of_nonneg (by omega)]
  linarith only [hk]


def Pairs60 (x y m e U C : ℕ) : Prop :=
  ∀ t : ℕ, t ≤ 6*U+26 →
    ∃ H K, Slot 13 x y (m+e) 60 H ∧ Slot 13 x y (m+e) 60 K ∧ H+K = C + (2^m*3^14)*t

theorem exact_motion {C : ℕ} {out : List ℕ} {a : ℝ}
    (hn : 0 < n) (hm : Lite.mWidth n = 36+m) (ha : 0 ≤ a)
    (hclock : 60 ≤ cost 0) (hp : (0::0::slots).Perm out)
    (corr : Pairs60 x y m e U C)
    (h : Gauss.Expands (Gauss.shift a) (range (2^m)) (Displaced x y m e U cost slots)) :
    ∃ (c : ℤ) (R : ℕ → ℕ → Prop),
      Gauss.Expands (Gauss.shift a) (range (2^Lite.mWidth n)) R ∧
      ∀ i < 2^Lite.mWidth n, ∀ j < 2^Lite.mWidth n, R i j →
        ∃ (H : ℕ) (v : ℤ), Readings 13 x y (m+e) cost out H ∧
          (H:ℤ)+3^14*v=c ∧ (2:ℤ)^36*v ≡ (j:ℤ)-i [ZMOD (3:ℤ)^(n-1)] := by
  rw [hm]
  let F := fun H => Readings 13 x y (m+e) cost slots H ∧ H ≤ (2^m*3^14)*(6*U)
  have hg : Gauss.Expands (Gauss.shift a) (range (2^m))
      (fun i j => ∃ H, F H ∧ j ≡ i+H [MOD 2^m]) := by
    apply h.mono
    rintro i _ j _ ⟨H,hr,hu,hd⟩
    exact ⟨H,⟨hr,hu⟩,hd⟩
  let B := 6*U+22
  refine ⟨(C:ℤ)+correctionBase x y m e slots.length+(2:ℤ)^m*3^14*B,
    _,flip_expand (free_expand ha hg n 36),?_⟩
  intro i hi j hj hmove
  obtain ⟨_,⟨l,hl,H,⟨hr,hu⟩,rfl⟩,hd⟩ := hmove
  have hv := flip_move hi hj hd
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hv
  rw [pow_add (2:ℤ) 36 m,
    show (3:ℤ)^14*3^(n-1)*l+2^36*H+3^14*((j:ℤ)-i) =
      2^36*H+3^14*(3^(n-1)*l+((j:ℤ)-i)) by ring] at hv
  rw [pow_add] at hi hj
  obtain ⟨v,he,hlo,hhi,hv'⟩ := quotient (P:=(3:ℤ)^(n-1)) (d:=36) (M:=(2:ℤ)^m)
    (l:=l) (X:=i) (Y:=j) (by positivity) (by positivity) (by exact_mod_cast hl)
    (by positivity) (by exact_mod_cast hi) (by positivity) (by exact_mod_cast hj) hv
  obtain ⟨hb,hb'⟩ := base_bounds x y m e slots.length
  have hp' : (3:ℤ)^(n-1) ≤ 22*2^m := by exact_mod_cast bound_period hn hm
  have hu' : (H:ℤ) ≤ (2:ℤ)^m*3^14*(6*U:ℕ) := by exact_mod_cast hu
  obtain ⟨t,ht,ht'⟩ := choose_t (B:=B) (by positivity) hb hb'
    (by linarith only [hlo, Int.natCast_nonneg H])
    (by unfold B;push_cast at hu' ⊢;linarith only [hu',hp',hhi])
    (base_mod hr _ hv')
  obtain ⟨A,D,hh,hd',had⟩ := corr t (by unfold B at ht;omega)
  have hr' : Readings 13 x y (m+e) cost (0::0::slots) (A+(D+H)) :=
    .cons (widen hh hclock) (.cons (widen hd' hclock) hr)
  refine ⟨_,v,hr'.perm hp,?_,?_⟩
  · have he' := congrArg (fun n : ℕ => (n:ℤ)) had
    push_cast at he' ⊢
    linarith only [ht',he']
  · rw [he]
    have hz : (3:ℤ)^(n-1)*l ≡ 0 [ZMOD (3:ℤ)^(n-1)] :=
      Int.modEq_zero_iff_dvd.mpr (dvd_mul_right ..)
    simpa only [zero_add] using hz.add_right ((j:ℤ)-i)

#print axioms bound_period
#print axioms exact_motion

end CollatzLocal.Narrow.DensityRoute.Port.Trim
end
