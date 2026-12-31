module
public import D37DeltaShift
public import D37ClipTypes
public import D37Cove
public import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Opening
open Finset _root_.CollatzLocal.Five _root_.CollatzLocal.Fold CollatzPosDens.Level.FixedTime

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

def Jump (r n v i j : ℕ) : Prop :=
  ∃ w : BWord, w.length = n ∧ ones w ≤ v ∧
    3^14*j + 3^(r-ones w)*numerator w ≡ 3^14*i [MOD 2^n]

theorem Jump.edge {r n v i j : ℕ} (a : ℕ) (u : ℤ) (h : Jump r n v i j) :
    Edge r a n v (Pass.pack a u i) (Pass.pack a u j) := by
  obtain ⟨w,hl,ho,he⟩ := h
  refine ⟨w,hl,ho,?_⟩
  have hh := Int.natCast_modEq_iff.mpr he
  push_cast at hh
  have hm := (hh.mul_left' (c:=(2:ℤ)^a)).add_left ((3:ℤ)^14*u)
  rw [← pow_add] at hm
  unfold Pass.pack
  rw [show (3:ℤ)^14*(u+2^a*j)+2^a*3^(r-ones w)*numerator w =
      3^14*u+2^a*(3^14*j+3^(r-ones w)*numerator w) by ring,
    mul_add ((3:ℤ)^14) u ((2:ℤ)^a*i),mul_left_comm ((3:ℤ)^14) ((2:ℤ)^a)]
  exact hm

theorem neighbors {L : Finset ℤ} {r n v : ℕ} {F : ℝ → ℝ} (a : ℕ)
    (grow : Gauss.Expands F (range (2^n)) (Jump r n v)) :
    ∃ nbr : ℤ → ℤ → Finset ℤ,
      (∀ u ∈ L.image (Pass.rem a), ∀ S ⊆ (Pass.fib L a u).image (Pass.rem (a+n)),
       (2:ℝ)^n * F (S.card / (2:ℝ)^n) ≤ (S.biUnion (nbr u)).card) ∧
      ∀ u X Y, Y ∈ nbr u X → Pass.rem a Y = u ∧
        Pass.rem (a+n) Y = Y ∧ Edge r a n v X Y := by
  classical
  let nbr (u X : ℤ) := ((range (2^n)).filter
    (fun j => u ∈ L.image (Pass.rem a) ∧ X = Pass.pack a u (Pass.slot a X) ∧
      Jump r n v (Pass.slot a X) j)).image (Pass.pack a u)
  have hab : a ≤ a+n := by omega
  refine ⟨nbr,?_,?_⟩
  · intro u hu S hs
    have hU : S.image (Pass.slot a) ⊆ range (2^n) := by
      intro i hi
      obtain ⟨X,hX,rfl⟩ := mem_image.mp hi
      have ht := Pass.slot_range hab (show X ∈ L.image (Pass.rem (a+n))
        from image_mono _ Pass.fib_sub (hs hX))
      rwa [Nat.add_sub_cancel_left] at ht
    have hin : Set.InjOn (Pass.slot a) ↑S := by
      intro X hX Y hY he
      exact (Pass.pack_slot hab (hs hX)).symm.trans
        ((congrArg (Pass.pack a u) he).trans (Pass.pack_slot hab (hs hY)))
    let V := (range (2^n)).filter (fun j => Pass.pack a u j ∈ S.biUnion (nbr u))
    have hm : V.card ≤ (S.biUnion (nbr u)).card := by
      apply card_le_card_of_injOn (Pass.pack a u)
      · exact fun _ h => (mem_filter.mp h).2
      · intro i _ j _ he
        rw [← (Pass.pack_rem hu i).2,he,(Pass.pack_rem hu j).2]
    have hb := grow _ hU V (filter_subset ..) (by
      intro i hi j hj he
      obtain ⟨X,hX,rfl⟩ := mem_image.mp hi
      exact mem_filter.mpr ⟨hj,mem_biUnion.mpr ⟨X,hX,mem_image.mpr
        ⟨j,mem_filter.mpr ⟨hj,hu,(Pass.pack_slot hab (hs hX)).symm,he⟩,rfl⟩⟩⟩)
    rw [card_image_of_injOn hin,card_range,Nat.cast_pow,Nat.cast_ofNat,
      le_div_iff₀ (by positivity),mul_comm] at hb
    exact hb.trans (Nat.cast_le.mpr hm)
  · intro u X Y hY
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hY
    obtain ⟨hj,hu,hX,hj'⟩ := mem_filter.mp hj
    have hr := Pass.pack_lt hab hu (show j < 2^(a+n-a) by
      rw [Nat.add_sub_cancel_left]; exact mem_range.mp hj)
    refine ⟨(Pass.pack_rem hu j).1,Int.emod_eq_of_lt hr.1 hr.2,?_⟩
    rw [hX]
    exact hj'.edge a u

#print axioms Jump.edge
#print axioms neighbors
end CollatzLocal.Narrow.DensityRoute.Port.Opening
end

/-! Mobile packets. At every boundary use the shortened output digit one. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Pass
open Finset Real

open Opening CollatzPosDens.Level.FixedTime _root_.CollatzLocal.Fold

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

variable {L C : Finset ℤ} {m e z R r a t n g v D : ℕ} {A : ℤ → ℤ}

theorem jump_growth {s : ℝ} (hn : 0 < n) (hv : v ≤ r)
    (g : Clip.Radius n v s) :
    Gauss.Expands (Gauss.shift s) (range (2^n)) (Opening.Jump r n v) := by
  obtain ⟨q,hq,he⟩ := odd_multiplier hn (r-v) 14
  apply (g q hq).mono
  intro x _ y _ hxy
  obtain ⟨w,hw,ho,hm⟩ := hxy
  refine ⟨w,hw,ho,Int.natCast_modEq_iff.mp ?_⟩
  have hh := Int.natCast_modEq_iff.mpr hm
  push_cast at hh ⊢
  refine (((hh.mul_left (3^14)).add_right _).trans ?_)
  rw [mul_add,← mul_assoc ((3:ℤ)^14) _ (numerator w:ℤ),
      ← mul_assoc ((3:ℤ)^14) _ (3^(v-ones w):ℤ)]
  have ht := ((he.mul_right (3^(v-ones w))).mul_right (numerator w:ℤ)).add_left (3^14*x)
  rw [neg_mul,← pow_add,show r-v+(v-ones w) = r-ones w by omega,neg_mul] at ht
  have h₀ := ht.add_right (3^(r-ones w)*(numerator w:ℤ))
  norm_num [neg_add_cancel_right] at h₀ ⊢
  exact h₀

def costEdge (m R t : ℕ) : ℤ := 3^R * 2^(min m t)

def Allowed (m R t : ℕ) (x : ℤ) : Prop :=
  costEdge m R t ≤ 2^20*x + 2^m ∧
  2^20*x + costEdge m R t < 2^20*2^m + 2^m

def Point (L : Finset ℤ) (z m e R t y : ℕ) (A : ℤ → ℤ) (u : ℤ) : Prop :=
  Allowed m R t u ∧
    (∃ x ∈ L, ∃ w : BWord, t+w.length = m+e ∧ ones w = R ∧
       3^14*u + 2^t*(numerator w:ℤ) = 3^14*x + A u) ∧
    3^R*(2^t*(y:ℤ)) ≡ 2^(m+e)*(z:ℤ) + 3^14*u - A u [ZMOD (3:ℤ)^(R+1)]

def State (L C : Finset ℤ) (z m e R t y : ℕ) (A : ℤ → ℤ) : Prop :=
  Reads ((3:ℤ)^(R-13)) A ∧ ∀ u ∈ C, Point L z m e R t y A u

theorem State.init (z m e : ℕ) (hl : ∀ u ∈ L, 0 ≤ u ∧ u < (2:ℤ)^m) :
    State L L z m e 0 (m+e) z (fun _ => 0) := by
  refine ⟨fun _ _ _ => rfl,?_⟩
  intro u hu
  obtain ⟨hu0,hu1⟩ := hl u hu
  refine ⟨?_,⟨u,hu,[],by simp [ones,numerator]⟩,?_⟩
  · simp only [Allowed,costEdge,pow_zero,one_mul,min_eq_left (Nat.le_add_right m e)]
    constructor <;> linarith
  · simp only [pow_zero,one_mul,sub_zero]
    exact Int.left_modEq_add_iff.mpr (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _)

theorem Allowed.box {x : ℤ} (h : Allowed m R t x) (hm : 20 ≤ m) :
    -(2:ℤ)^(m-20) ≤ x ∧ x < 2^m + 2^(m-20) := by
  have e : (2:ℤ)^20 * 2^(m-20) = 2^m := by rw [← pow_add,Nat.add_sub_of_le hm]
  have hp : 0 < costEdge m R t := by unfold costEdge; positivity
  unfold Allowed at h
  constructor <;> linarith

theorem Allowed.step {x d : ℤ} (h : Allowed m R t x)
    (hg : 21 ≤ g) (gap : a+n+g ≤ min m t)
    (reserve : 3^r*2 ≤ (2:ℕ)^g)
    (hd : -(2:ℤ)^(n+(g-21)) < d ∧ d < (2:ℤ)^(n+(g-21))) :
    Allowed m (R+r) a (x+3^R*2^a*d) := by
  have hp : 0 < (3:ℤ)^R*2^a := by positivity
  have h₁ : (3:ℤ)^r*2 ≤ (2:ℤ)^g := by exact_mod_cast reserve
  have h₂ : (2:ℤ)^g ≤ 2^(n+g) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h₃ : (3:ℤ)^R*2^a*2^(n+g) ≤ costEdge m R t := by
    unfold costEdge
    rw [mul_assoc,← pow_add,← Nat.add_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) gap) (by positivity)
  have h₄ : costEdge m (R+r) a * 2 ≤ costEdge m R t := by
    refine le_trans ?_ h₃
    unfold costEdge
    rw [min_eq_right (by omega : a ≤ m),pow_add]
    linarith only [mul_le_mul_of_nonneg_left (h₁.trans h₂) hp.le]
  have he : (2:ℤ)^21*2^(n+(g-21)) = 2^(n+g) := by
    rw [← pow_add,show 21+(n+(g-21)) = n+g by omega]
  rw [← he] at h₃
  have hp' : 0 < (3:ℤ)^R*2^a*2^21 := by positivity
  unfold Allowed at *
  constructor <;> linarith only [h.1,h.2,h₃,h₄,
    mul_lt_mul_of_pos_left hd.1 hp',mul_lt_mul_of_pos_left hd.2 hp']

variable {y : ℕ}

theorem State.classes (h : State L C z m e R t y A) (hy : ¬ 3 ∣ y)
    (hr : 13 ≤ r) (i : ℕ) :
    ∃ j : ℕ, ¬ 3 ∣ j ∧ ∀ u ∈ C, residue (3^(R+r-13)) u = i →
      3^R*(2^t*(j:ℤ)) ≡ 2^(m+e)*(z:ℤ)+3^14*u-A u [ZMOD (3:ℤ)^(R+r+1)] := by
  by_cases hi : ∃ v ∈ C, residue (3^(R+r-13)) v = i
  · obtain ⟨v,hv,hv'⟩ := hi
    have e₁ := (h.2 v hv).2.2
    obtain ⟨k,hk⟩ := Int.modEq_iff_add_fac.mp e₁
    obtain ⟨f,hf⟩ := aligned_representative (show 0 < (2:ℤ)^t by positivity)
      (show 0 < (3:ℤ)^r by positivity) (two_three t r)
    obtain ⟨u0,_,hd,hf'⟩ := hf k
    obtain ⟨l,hl⟩ := Int.modEq_zero_iff_dvd.mp hd
    rw [hl] at u0 hf'
    have hl' : 0 ≤ l := nonneg_of_mul_nonneg_right u0 (by positivity)
    refine ⟨y+3*l.toNat,by omega,?_⟩
    intro u hu hu'
    have huv : v ≡ u [ZMOD (3:ℤ)^(R+r-13)] := by
      have hq := congrArg (fun x : ℕ => (x:ℤ)) (hv'.trans hu'.symm)
      rw [residue_int (by positivity),residue_int (by positivity),Int.natCast_pow,Nat.cast_ofNat] at hq
      exact hq
    have hA := h.1 v u (huv.of_dvd (pow_dvd_pow _ (by omega)))
    have hh := ((huv.mul_left' (c:=(3:ℤ)^14)).add_left (2^(m+e)*(z:ℤ))).sub_right (A v)
    rw [← pow_add,show 14+(R+r-13)=R+r+1 by omega] at hh
    rw [← hA]
    refine Int.ModEq.trans ?_ hh
    rw [hk]
    have ht := (hf'.mul_left' (c:=(3:ℤ)^(R+1))).add_left (3^R*(2^t*(y:ℤ)))
    rw [← pow_add,show R+1+r=R+r+1 by omega] at ht
    push_cast
    rw [Int.toNat_of_nonneg hl',show (3:ℤ)^R*(2^t*((y:ℤ)+3*l)) =
      3^R*(2^t*(y:ℤ)) + 3^(R+1)*(2^t*l) by rw [pow_succ]; ring]
    exact ht
  · exact ⟨1,by decide,fun u hu he => (hi ⟨u,hu,he⟩).elim⟩

def upd (R r a : ℕ) (A : ℤ → ℤ) (B : ℕ → ℕ) (u : ℤ) :=
  A u + (3:ℤ)^R*2^a*B (residue (3^(R+r-13)) u)

theorem upd_reads (ha : Reads ((3:ℤ)^(R-13)) A) (B : ℕ → ℕ) :
    Reads ((3:ℤ)^(R+r-13)) (upd R r a A B) := by
  intro x y hxy
  have h := ha x y (hxy.of_dvd (pow_dvd_pow _ (by omega)))
  have he : residue (3^(R+r-13)) x = residue (3^(R+r-13)) y := by
    unfold residue
    rw [Nat.cast_pow,Nat.cast_ofNat,hxy.eq]
  rw [upd,upd,h,he]

theorem upd_add {u d : ℤ} (ha : Reads ((3:ℤ)^(R-13)) A) (B : ℕ → ℕ)
    (hr : 13 ≤ r) (hd : d ≡ 0 [ZMOD (3:ℤ)^(r-13)]) :
    upd R r a A B (u+3^R*2^a*d) = A u + 3^R*2^a*B (residue (3^(R+r-13)) u) := by
  have h := (hd.mul_left ((2:ℤ)^a)).mul_left' (c:=(3:ℤ)^R)
  rw [← pow_add,show R+(r-13) = R+r-13 by omega,← mul_assoc,mul_zero,mul_zero] at h
  have g := h.add_left u
  rw [add_zero] at g
  exact upd_reads (a:=a) ha B _ _ g

theorem State.add {u d : ℤ} {j : ℕ} {B : ℕ → ℕ} {w : BWord}
    (h : State L C z m e R t y A) (hu : u ∈ C)
    (hg : 21 ≤ g) (gap : a+n+g ≤ min m t) (ht : a+D=t)
    (hr : 13 ≤ r) (reserve : 3^r*2 ≤ (2:ℕ)^g)
    (hc : 3^R*(2^t*(j:ℤ)) ≡ 2^(m+e)*(z:ℤ)+3^14*u-A u [ZMOD (3:ℤ)^(R+r+1)])
    (hw : w.length = D) (ho : ones w = r)
    (he : numerator w + 3^r ≡ 2^D*j [MOD 3^(r+1)])
    (hd : (3:ℤ)^14*d + numerator w = B (residue (3^(R+r-13)) u))
    (hk : d ≡ 0 [ZMOD (3:ℤ)^(r-13)])
    (hs : -(2:ℤ)^(n+(g-21)) < d ∧ d < (2:ℤ)^(n+(g-21))) :
    Point L z m e (R+r) a 1 (upd R r a A B) (u+3^R*2^a*d) := by
  obtain ⟨hcost,⟨x,hx,p,hp,hop,hxp⟩,_⟩ := h.2 u hu
  refine ⟨hcost.step hg gap reserve hs,⟨x,hx,p++w,?_,?_,?_⟩,?_⟩
  · rw [List.length_append]; omega
  · rw [show ones (p++w) = ones p + ones w by simp [ones],hop,ho]
  · rw [upd_add h.1 B hr hk,← hd,Joined.append_value,hw,hop]
    push_cast
    rw [← ht,pow_add] at hxp
    linear_combination hxp
  · have he' := Int.natCast_modEq_iff.mpr he
    push_cast at he'
    have hm := (he'.mul_left ((2:ℤ)^a)).mul_left' (c:=(3:ℤ)^R)
    rw [← pow_add,show R+(r+1)=R+r+1 by omega,← mul_assoc ((2:ℤ)^a) (2^D),
      ← pow_add,ht] at hm
    have hn := (hm.trans hc).sub_right ((3:ℤ)^R*2^a*numerator w)
    rw [upd_add h.1 B hr hk,← hd,pow_add (3:ℤ) R r]
    convert! hn using 1 <;> ring

theorem State.move {F : ℝ → ℝ}
    (h : State L C z m e R t y A) (hy : ¬3 ∣ y) (hm : 20 ≤ m)
    (hg : 21 ≤ g) (gap : a+n+g ≤ min m t) (ht : a+D=t)
    (hr : 13 ≤ r) (hv : v ≤ r) (reserve : 3^r*2 ≤ (2:ℕ)^g)
    (close : Closes r D n v g)
    (grow : Gauss.Expands F (range (2^n)) (Opening.Jump (R+r) n v)) :
    ∃ (E : Finset ℤ) (A' : ℤ → ℤ), State L E z m e (R+r) a 1 A' ∧
      Move L C E a (a+n) (fun j => F ((j:ℝ)/2^n)) := by
  classical
  choose j hj hclass using h.classes hy hr
  choose B hB using fun i => close.choose hr (hj i)
  let A' := upd R r a A B
  let E := (Ico (-(2:ℤ)^(m-20)) (2^m + 2^(m-20))).filter (Point L z m e (R+r) a 1 A')
  obtain ⟨nbr,expand,valid⟩ := Opening.neighbors (L:=L) a grow
  refine ⟨E,A',⟨upd_reads h.1 B,fun _ hE => (mem_filter.mp hE).2⟩,?_⟩
  apply move_labels (residue (3^(R+r-13))) nbr (by omega)
  · simpa only [Nat.add_sub_cancel_left] using expand
  intro p _ X _ Y hY
  obtain ⟨h0,h1,w,hw,hw',hxy⟩ := valid p X Y hY
  choose w' d hd using fun i => (hB i).2.2 w hw hw'
  refine ⟨h0,fun i => 3^R*2^a*d i,?_⟩
  intro u hu
  obtain ⟨hu,hX⟩ := mem_filter.mp hu
  let i := residue (3^(R+r-13)) u
  obtain ⟨hl,ho,he,hM,hk,hw'',lb,ub⟩ := hd i
  have hp := h.add hu hg gap ht hr reserve (hclass i u hu rfl) hl ho he hM hk ⟨lb,ub⟩
  refine ⟨mem_filter.mpr ⟨mem_Ico.mpr (hp.1.box hm),hp⟩,?_,?_⟩
  · have hk' := hk.mul_left' (c:=(3:ℤ)^R)
    rw [← pow_add,show R+(r-13)=R+r-13 by omega,mul_zero] at hk'
    dsimp only
    rw [show (3:ℤ)^R*2^a*d i=2^a*(3^R*d i) by ring]
    exact Opening.class_preserved hk' a
  · have hw3 := hw''.mul_left ((3:ℤ)^R)
    rw [mul_add,mul_zero,mul_left_comm ((3:ℤ)^R) (3^14),
      ← mul_assoc ((3:ℤ)^R) (3^(r-ones w)),← pow_add,
      show R+(r-ones w)=R+r-ones w by omega] at hw3
    dsimp only
    rw [show (3:ℤ)^R*2^a*d i=2^a*(3^R*d i) by ring]
    exact Opening.Edge.image hX h1 hxy hw3

theorem State.shifted {u : ℤ} (h : State L C z m e R t 1 A) (hu : u ∈ C)
    (ht : t+D=m+e) :
    Shifted L z R t D 1 (fun i => A i) u := by
  obtain ⟨_,⟨x,hx,w,hl,ho,he⟩,hp⟩ := h.2 u hu
  have ha : A (residue (3^(R-13)) u) = A u := by
    apply h.1
    rw [residue_int (by positivity),Nat.cast_pow,Nat.cast_ofNat]
    exact Int.mod_modEq _ _
  refine ⟨x,hx,w,by omega,ho,by dsimp only; rw [ha]; exact he,?_⟩
  have h' := hp.add_left ((2:ℤ)^t*numerator w)
  rw [ht]
  convert! h' using 1
  · ring
  · linear_combination -he

#print axioms State.move
#print axioms State.shifted
#print axioms jump_growth

end CollatzLocal.Narrow.DensityRoute.Port.Pass
end
end
