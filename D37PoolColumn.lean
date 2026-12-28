module
public import D37PoolDefs
public import D37AnchorCore
public import Level.Dyadic.Bin

/-! Average the eight continuations before taking a norm. At the common
count the frequency vanishes, so each continuation gives the mass of its
own exact interval of suffix counts at the time of arrival. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Pool
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime
open _root_.CollatzLocal _root_.CollatzLocal.Five _root_.CollatzLocal.Narrow.Slide
open _root_.CollatzLocal.Five.Residual
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 70000

private theorem count_words (n : ℕ) (S : Finset ℕ) :
    ((allWords n).filter fun w => ones w ∈ S).card = ∑ j ∈ S, n.choose j := by
  simp only [← Binary.bin_card,card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun w _ => by rw [sum_ite_eq]

private theorem count_mass (n : ℕ) (S : Finset ℕ) :
    bmass ((allWords n).filter fun w => ones w ∈ S) =
      ((∑ j ∈ S, n.choose j : ℕ):ℝ) / 2^n := by
  rw [← count_words,bmass,div_eq_mul_inv,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun w hw => by rw [mem_allWords.mp (mem_filter.mp hw).1]

private theorem dates {r : ℕ} (hr : r<20) (k : Fin 8) :
    offset r ≤ (Calendar.first k).low ∧ 616+stop (r+1)+400 ≤ (Calendar.first k).date := by
  have hl := (Premium.early_grid r (by omega)).2.2.2.2 k
  have hd := (first_range k).1
  have ht := (by decide +kernel : ∀ m<20, stop (m+1) ≤ 310) r hr
  unfold offset PremiumRaw.start
  omega

private theorem suffix {r : ℕ} (hr : r<20) (t : ℕ) (k : Fin 8) :
    bmass (endings (616+stop (r+1)+(t+1)) (offset r) k) =
      ((∑ j ∈ counts r k, (span r t k).choose j : ℕ):ℝ) / 2^span r t k := by
  have hl := (dates hr k).1
  have hw := Hulls.first_width k
  have he : endings (616+stop (r+1)+(t+1)) (offset r) k =
      (allWords (span r t k)).filter fun w => ones w ∈ counts r k := by
    ext w
    simp only [endings,span,counts,mem_filter,mem_Icc]
    apply and_congr_right
    intro _
    omega
  rw [he]
  exact count_mass _ _

private theorem endpoint {Q b H i j t : ℕ} {k : Fin 8} (y : ResidueGroup Q)
    (hd : H+t ≤ (Calendar.first k).date) (hq : 1560 ≤ i+Q) (hb : Q-j ≤ b) :
    Hulls.flow H i k b y t j = (bmass (endings (H+t) (i+j) k):ℂ) := by
  have hz : Hulls.spin b y t j = 0 := by
    have hp : (3:ResidueGroup (Q-j))^b = 0 := by
      rw [show b = Q-j+(b-(Q-j)) from (Nat.add_sub_of_le hb).symm,
        pow_add,three_pow_self_residueGroup,zero_mul]
    rw [Hulls.spin,map_mul,map_pow,map_ofNat,hp,zero_mul]
  have ho : ∀ v ∈ endings (H+t) (i+j) k, ones v ≤ Q-j := fun _ hv =>
    (Hulls.ends_bound hv).trans (by omega)
  rw [Hulls.flow,ite_eq_left hd,hz,Hulls.pieceEnd,lawFT_zero]
  exact congrArg Complex.ofReal (residueAvg_sum_bT_refDensity _ ho)

private theorem average {s J : ℕ} {u : ResidueGroup s} (f : Fin 8 → ℕ → ℕ → ℂ)
    (hf : ∀ k, Flow u J (f k)) :
    Flow u J (fun t j => (1/8:ℂ) * ∑ k, f k t j) := by
  constructor
  · intro t j hj
    have he : (∑ k, 2*f k t j) =
        ∑ k, (f k (t+1) j + turn u t j * f k (t+1) (j+1)) :=
      sum_congr rfl fun k _ => (hf k).step t j hj
    rw [← mul_sum,sum_add_distrib,← mul_sum] at he
    change 2*((1/8:ℂ)*∑ k, f k t j) =
      (1/8:ℂ)*(∑ k, f k (t+1) j) + turn u t j*((1/8:ℂ)*∑ k, f k (t+1) (j+1))
    rw [mul_left_comm (2:ℂ) (1/8),he]
    ring
  · intro t j hj
    have he : (∑ k, ‖f k t j‖) ≤ ∑ _k : Fin 8, (1:ℝ) :=
      sum_le_sum fun k _ => (hf k).bound t j hj
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at he
    have hb := (norm_sum_le (univ : Finset (Fin 8)) (fun k => f k t j)).trans he
    change ‖(1/8:ℂ)*∑ k, f k t j‖ ≤ 1
    rw [norm_mul,show ‖(1/8:ℂ)‖ = (1/8:ℝ) by norm_num]
    linarith only [hb]

private def branch (r a i : ℕ) (x : Z) (k : Fin 8) :=
  Hulls.flow (616+stop (r+1)) i k (1560-a) (residueReduction (Nat.sub_le 1560 i) x)

variable {r a i : ℕ}

private theorem branch_flow (x : Z) (k : Fin 8) (hr : r<20) (hi : i≤a) (hu : a≤800)
    (hj : a-i≤depth r i) (he : i+depth r i = offset r) :
    Flow (x.val : ResidueGroup (a-i)) (depth r i) (branch r a i x k) := by
  have hl := (dates hr k).1
  have ha : a-i+(1560-a) = 1560-i := by omega
  have hf := Hulls.flow_frame ha (i:=i) (k:=k) (l:=depth r i-(a-i))
    (by omega) (by omega) (616+stop (r+1)) (residueReduction (Nat.sub_le 1560 i) x)
  rw [residueReduction_residueReduction] at hf
  have hz : residueReduction (by omega : a-i≤1560) x = (x.val : ResidueGroup (a-i)) := by
    rw [← ZMod.natCast_zmod_val x,residueReduction_natCast,ZMod.natCast_zmod_val]
  rw [hz] at hf
  exact ⟨fun t j h => hf.step t j (by omega),fun t j h => hf.bound t j (by omega)⟩

private theorem branch_end (x : Z) (k : Fin 8) (hr : r<20)
    (hj : a-i≤depth r i) (he : i+depth r i = offset r) {t : ℕ} (ht : t<400) :
    branch r a i x k (t+1) (depth r i) =
      (bmass (endings (616+stop (r+1)+(t+1)) (offset r) k):ℂ) := by
  have hd := (dates hr k).2
  have hh : 616+stop (r+1)+(t+1) ≤ (Calendar.first k).date := by omega
  have hq : 1560 ≤ i+(1560-i) := by omega
  have hb : 1560-i-depth r i ≤ 1560-a := by omega
  rw [branch,endpoint (H:=616+stop (r+1)) (t:=t+1) (i:=i) (j:=depth r i)
    (residueReduction (Nat.sub_le 1560 i) x) hh hq hb,he]

theorem column {r a i : ℕ} {x : Z} (hr : r < 20)
    (ha : mesh r < a) (hb : a ≤ mesh (r+1)) (hx : IsUnit x) (hi : i ∈ Twice.slots r) :
    ∃ F : ℕ → ℕ → ℂ, Flow (x.val : ResidueGroup (a-i)) (depth r i) F ∧
      F 0 0 = Hulls.joint (616+stop (r+1)) a x i ∧
      ∀ t < 400, F (t+1) (depth r i) = (window r t : ℂ) := by
  obtain ⟨y,rfl⟩ := hx
  have hr' : r<46 := by omega
  obtain ⟨hi',_,_,hd⟩ := Twice.depth hr' ha hb hi
  have hu := hb.trans (Premium.early_grid r hr').2.1
  have hmin := (Twice.slot_bounds hr' hi).2.1
  have hj : a-i ≤ depth r i := by unfold depth;omega
  have he := offset_eq (r:=r) (i:=i) (by omega)
  refine ⟨_,average (branch r a i (y : Z)) (fun k => branch_flow _ k hr hi' hu hj he),?_,?_⟩
  · unfold Hulls.joint
    refine congrArg ((1/8:ℂ)*·) (sum_congr rfl fun k _ => ?_)
    have ht := (dates hr k).2
    exact Hulls.start_flow (616+stop (r+1)) i k (1560-a)
      (residueReduction (Nat.sub_le 1560 i) (y : Z)) (by omega)
  · intro t ht
    rw [window,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_one,
      Complex.ofReal_ofNat,Complex.ofReal_sum]
    refine congrArg ((1/8:ℂ)*·) (sum_congr rfl fun k _ => ?_)
    rw [branch_end _ _ hr hj he ht,suffix hr]

#print axioms column
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Pool
end
