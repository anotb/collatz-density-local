module
public import D37Wall29Count
public import D37DeltaShift
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.Interval

/-! Ternary projection and physical single-word costs of a corrected terminal window. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Pass
open Finset Real

open Opening _root_.CollatzLocal.Fold CollatzPosDens.Level.FixedTime
open scoped Pointwise
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

variable {G U : Finset ℕ} {L T : Finset ℤ}
    {P n m e q R C z d d' a D y : ℕ} {ref : ℤ}

def red (P : ℕ) := Int.castAddHom (ZMod P)

def along (P a : ℕ) (T : Finset ℤ) := T.image (fun t => red P (2^a*t))

theorem along_add (P a : ℕ) (S T : Finset ℤ) :
    along P a (S+T) = along P a S + along P a T := by
  ext z
  constructor
  · intro hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨s,hs,t,ht,rfl⟩ := mem_add.mp hu
    exact mem_add.mpr ⟨_,mem_image_of_mem _ hs,_,mem_image_of_mem _ ht,
      by rw [mul_add,map_add]⟩
  · intro hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨s+t,mem_add.mpr ⟨s,hs,t,ht,rfl⟩,by rw [mul_add,map_add]⟩

theorem along_scale (P a b : ℕ) (T : Finset ℤ) :
    along P a (scale b T) = along P (a+b) T := by
  unfold along scale
  rw [image_image,pow_add]
  exact image_congr (fun _ _ => by rw [Function.comp_apply,mul_assoc])

theorem along_sum {ι : Type} (P a : ℕ) (s : Finset ι) (T : ι → Finset ℤ) :
    along P a (∑ i ∈ s, T i) = ∑ i ∈ s, along P a (T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [along]; rfl
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,along_add,ih]

theorem shifted_row {x t : ℤ} (hr : Realized T z D y ref)
    (hx : x ∈ L) (ht : t ∈ T) (a : ℕ) :
    Shifted L z 13 a D y (fun _ => 2^a*ref) (x + 2^a*t) := by
  obtain ⟨w,hw,ho,he,hn⟩ := hr t ht
  refine ⟨x,hx,w,hw,ho,by rw [← he];ring,?_⟩
  have hm := (Int.natCast_modEq_iff.mpr hn).mul_left ((2:ℤ)^a)
  push_cast at hm
  rw [← mul_assoc,← pow_add] at hm
  exact hm.trans (Int.left_modEq_add_iff.mpr (dvd_mul_right _ _))

theorem projected_price {C' : ℕ}
    (s : Slice G q R C d z U) (ha : Opening.Aligned U (period q R) d m e L)
    (hq : 0 < q) (hD : a+D=m+e) (hc : C'+D ≤ C) (hy : y=1 ∨ y=2)
    (hp : Deficit G q R C' d') (hr : Realized T z D y ref) :
    ((L.image (red (period q R)) + along (period q R) a T).card : ℝ) ≤
      (period q R:ℝ)*2^(-(d':ℝ)/65536) := by
  classical
  let Z := L.image (red (period q R)) + along (period q R) a T
  let H := fun _ : ℕ => (2:ℤ)^a*ref
  let B := LiftReplay.failures G q R (C-D) y
  have hall : ∀ u ∈ Z, ∃ j ∈ B, ∃ w : ℤ, red (period q R) w = u ∧
      Destination q R m e 13 z a y H w j := by
    intro u hu
    obtain ⟨u₁,hu₁,u₂,hu₂,rfl⟩ := mem_add.mp hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu₁
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hu₂
    obtain ⟨j,hj,hd⟩ := s.output ha hq (R':=R) rfl hD (by omega) (shifted_row hr hx ht a)
    exact ⟨j,hj,x+2^a*t,map_add _ _ _,hd⟩
  choose! j hj hrep using hall
  have hcard : Z.card ≤ B.card := by
    apply card_le_card_of_injOn j hj
    intro x hx y hy he
    obtain ⟨x',hx',hu⟩ := hrep x hx
    obtain ⟨y',hy',hv⟩ := hrep y hy
    rw [he] at hu
    have hs := hu.same hv hq (by simp [residue])
    rw [← hx',← hy']
    apply (ZMod.intCast_eq_intCast_iff' _ _ _).mpr
    rw [← residue_int (by unfold period; positivity),← residue_int (by unfold period; positivity),hs]
  have hbad : (B.card : ℝ) ≤ (period q R:ℝ)*2^(-(d':ℝ)/65536) :=
    scaled_real.mp (Deficit.mono hp hq (by omega : C' ≤ C-D) le_rfl y hy)
  exact (Nat.cast_le.mpr hcard).trans hbad

def full (m : ℕ) := Ico (0:ℤ) (2^m)
def mult (P m : ℕ) := 2^m/P+1

theorem full_count (hp : 0 < P) (m : ℕ) (x : ZMod P) :
    ((full m).filter (fun z => red P z = x)).card ≤ mult P m := by
  have he : (1:ℕ)*(2^m/P+1) = mult P m := one_mul _
  rw [← he, ← card_singleton (a:=())]
  apply labelled (fun _ => ()) (c:=0) hp
  · intro z hz
    simpa only [zero_add,Nat.cast_pow,Nat.cast_ofNat] using mem_Ico.mp (mem_filter.mp hz).1
  · exact fun _ _ => mem_singleton_self _
  · intro z hz w hw _
    have h := (mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm
    exact congrArg Int.toNat ((ZMod.intCast_eq_intCast_iff' _ _ _).mp h)

theorem front_ratio {j : ℕ} (h : Opening.Aligned U P d m e L) (hp : P*2^30 ≤ 2^m) :
    (P:ℝ) * 2^(-(j:ℝ)/65536) ≤
      (2^(((d:ℝ)-j+1)/65536)*L.card) / (mult P m:ℝ) := by
  have hm : 0 < (mult P m:ℝ) := by unfold mult; positivity
  rw [le_div_iff₀ hm,mul_right_comm]
  have hm' : (P:ℝ)*mult P m ≤ 2^m+(P:ℝ) := by
    exact_mod_cast (show P*mult P m ≤ 2^m+P by
      rw [mult,Nat.mul_add,Nat.mul_one]
      exact Nat.add_le_add (Nat.mul_div_le _ _) le_rfl)
  have hv : (P:ℝ)*2^30 ≤ 2^m := by exact_mod_cast hp
  have hs : (P:ℝ)*mult P m ≤
      ((1-((2:ℝ)^30)⁻¹) * 2^((1:ℝ)/65536))*2^m := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right opening_ratio (by positivity))
    linarith only [hm',hv,show (0:ℝ) ≤ 2^m by positivity]
  refine (mul_le_mul_of_nonneg_right hs (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.lower (by positivity))
  rw [show ((d:ℝ)-j+1)/65536 = ((1:ℝ)/65536 + -(j:ℝ)/65536) - -(d:ℝ)/65536 by ring,
    Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_add (by norm_num : (0:ℝ)<2)]
  exact le_of_eq (by field_simp)

#print axioms projected_price
#print axioms full_count
#print axioms front_ratio

theorem front_product {r j : ℕ} {S : Fin (r+1) → Finset ℤ}
    {p : Fin (r+1) → ℕ} (ha : Opening.Aligned U P d m e L)
    (hp : P*2^30 ≤ 2^m)
    (hx : ∀ i, ((L.image (red P) + along P a (S i)).card : ℝ) ≤
      P * 2^(-(p i:ℝ)/65536))
    (havg : j*(r+1) ≤ ∑ i, p i) :
    (∏ i, ((L.image (red P) + along P a (S i)).card : ℝ)) ≤
      ((2^(((d:ℝ)-j+1)/65536)*L.card)/(mult P m:ℝ))^(r+1) := by
  refine le_trans (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hx i)) ?_
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (front_ratio (j:=j) ha hp) (r+1))
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2), ← Real.rpow_mul_natCast (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [← sum_div,sum_neg_distrib,← Nat.cast_sum]
  have hh : (j:ℝ)*((r+1:ℕ):ℝ) ≤ ((∑ i, p i : ℕ):ℝ) := by exact_mod_cast havg
  linarith only [hh]

theorem front_cost {r j : ℕ} {F : ℝ → ℝ} {w : ℕ → ℝ}
    {S : Fin (r+1) → Finset ℤ} {p : Fin (r+1) → ℕ}
    (ha : Opening.Aligned U P d m e L) (hP : 0 < P) (hp : P*2^30 ≤ 2^m)
    (hadd : a+n=m)
    (hx : ∀ i, ((L.image (red P) + along P a (S i)).card : ℝ) ≤
      P * 2^(-(p i:ℝ)/65536))
    (havg : j*(r+1) ≤ ∑ i, p i)
    (hw : ∀ j, 0 ≤ w j) (hpos : 0 < w 1) (hmono : Antitone w)
    (grow : Gauss.Expands F (range (2^n)) (fun x y => (y:ℤ)-x ∈ ∑ i, S i))
    (wt : ∀ k : ℕ, k ≤ 2^n →
      (k:ℝ) * (w k)^(r+1) ≤ 2^n * F ((k:ℝ)/2^n)) :
    (∑ u ∈ L.image (rem a), cost L a m m (fun k => (k:ℝ)*w k) u) ≤
      2^(((d:ℝ)-j+1)/65536)*L.card := by
  have hl (z : ℤ) (hz : z ∈ L) : rem m z = z := lift_fixed (ha.subset hz)
  have hz : L ⊆ full m := by
    intro z h
    obtain ⟨h0,h1,_⟩ := ha.projection hP h
    exact mem_Ico.mpr ⟨h0,h1⟩
  let B := fun i => along P a (S i)
  have ex : ∀ u : ℤ, ∀ T ⊆ fib L a u, (T.card : ℝ) * (w T.card)^(r+1) ≤
      ((fib (full m) a u).filter fun z => red P z ∈ T.image (red P) + ∑ i, B i).card := by
    have hsub : m-a = n := by omega
    rw [← hsub] at grow wt
    refine high_from_cube (prj:=red P) (by omega : a ≤ m) hl
      (fun _ h₀ h₁ => mem_Ico.mpr ⟨h₀,h₁⟩) grow wt ?_
    intro z h y _ hzy
    have hrem : z ∈ (fib L a (rem a z)).image (rem m) :=
      mem_image.mpr ⟨z,mem_filter.mpr ⟨h,rfl⟩,hl z h⟩
    unfold B
    rw [← along_sum,← map_sub]
    exact mem_image.mpr ⟨_,hzy,congrArg (red P) (by
      change (2:ℤ)^a*((y:ℤ)-slot a z) = pack a (rem a z) y - z
      have hpk := pack_slot (by omega : a ≤ m) hrem
      unfold pack at *
      linarith only [hpk])⟩

  have hb : ∀ i, (B i).Nonempty := by
    intro i
    obtain ⟨z,hz'⟩ := ha.pos
    have h₁ := ex (rem a z) {z} (singleton_subset_iff.mpr (mem_filter.mpr ⟨hz',rfl⟩))
    rw [card_singleton,Nat.cast_one,one_mul] at h₁
    have hc := (pow_pos hpos _).trans_le h₁
    obtain ⟨v,hv⟩ := card_pos.mp (Nat.cast_pos.mp hc)
    obtain ⟨_,_,w,hw',_⟩ := mem_add.mp (mem_filter.mp hv).2
    rw [← add_sum_erase _ B (mem_univ i)] at hw'
    obtain ⟨x,hx,_⟩ := mem_add.mp hw'
    exact ⟨x,hx⟩
  exact cost_high (A:=L.image (red P)) (prj:=red P) (ha.pos.image _) hb
    (by unfold mult;positivity) hl hz (fun _ h => mem_image_of_mem _ h) hw hmono
    (full_count hP m) ex (by positivity) (front_product ha hp hx havg)

#print axioms front_product
#print axioms front_cost

theorem line_factors {F : ℝ → ℝ} (hf : Gauss.Shape F) (n r : ℕ) :
    ∃ w : ℕ → ℝ, (∀ j, 1 ≤ w j) ∧ Antitone w ∧
      ∀ j : ℕ, j ≤ 2^n → (j:ℝ) * (w j)^(r+1) = 2^n * F ((j:ℝ)/2^n) := by
  let s := fun j : ℕ => ((max 1 (min j (2^n)) : ℕ) : ℝ) / 2^n
  have hs (j) : 0 < s j := by unfold s; positivity
  have hs' (j) : s j ≤ 1 := by
    unfold s
    rw [div_le_one (by positivity)]
    exact_mod_cast max_le (show 1 ≤ (2:ℕ)^n from Nat.succ_le_of_lt (by positivity)) (min_le_right j (2^n))
  have sm : Monotone s := by
    intro i j hij
    unfold s
    gcongr
  let f := fun j => F (s j) / s j
  have hf1 (j) : 1 ≤ f j := by
    simpa only [hf.one,div_one] using hf.gain (hs j) (hs' j) (le_refl 1)
  let w := fun j => (f j)^((1:ℝ)/(r+1:ℕ))
  refine ⟨w,fun j => Real.one_le_rpow (hf1 j) (by positivity),?_,?_⟩
  · intro i j hij
    exact Real.rpow_le_rpow (zero_le_one.trans (hf1 j))
      (hf.gain (hs i) (sm hij) (hs' j)) (by positivity)
  intro j hj
  by_cases hz : j = 0
  · simp [hz,hf.zero]
  have h₀ : 0 < (j:ℝ) := by positivity
  have h₁ : 0 < ((r+1:ℕ):ℝ) := by positivity
  have h₂ : s j = (j:ℝ)/2^n := by
    unfold s
    rw [min_eq_left hj, max_eq_right (by omega : 1 ≤ j)]
  unfold w
  rw [← Real.rpow_mul_natCast (zero_le_one.trans (hf1 j)),
    div_mul_cancel₀ _ h₁.ne',Real.rpow_one]
  unfold f
  rw [h₂]
  field_simp

theorem line_input {r : ℕ} {F : ℝ → ℝ} {w : ℕ → ℝ}
    (hw : ∀ j, 1 ≤ w j)
    (wt : ∀ j : ℕ, j ≤ 2^n → (j:ℝ) * (w j)^(r+1) = 2^n * F ((j:ℝ)/2^n)) :
    (∀ j : ℕ, j ≤ 2^n → (j:ℝ) ≤ j*w j) ∧
    ∀ j : ℕ, 0 < j → j ≤ 2^n →
      F ((j:ℝ)/2^n) ≤ ((j:ℝ)/2^n) * (j*w j/j)^(r+1) := by
  refine ⟨fun j _ => le_mul_of_one_le_right (by positivity) (hw j),?_⟩
  intro j hj hj'
  rw [mul_div_cancel_left₀ _ (by positivity : (j:ℝ) ≠ 0),div_mul_eq_mul_div,
    le_div_iff₀ (by positivity),mul_comm]
  exact (wt j hj').ge

#print axioms line_factors
#print axioms line_input

def Ticket (P a : ℕ) (L : Finset ℤ) (T : Finset ℤ) (j : ℕ) : Prop :=
  ((L.image (red P) + along P a T).card : ℝ) ≤ P * 2^(-(j:ℝ)/65536)

def Ledger (P a : ℕ) (L : Finset ℤ) (T : Finset ℤ) (r s : ℕ) : Prop :=
  ∃ l : List (Finset ℤ × ℕ), l.length = r ∧ (l.map Prod.fst).sum = T ∧
    (l.map Prod.snd).sum = s ∧ ∀ x ∈ l, Ticket P a L x.1 x.2

theorem Ticket.one {j : ℕ} (h : Ticket P a L T j) : Ledger P a L T 1 j := by
  refine ⟨[(T,j)],rfl,by simp,by simp,?_⟩
  intro x hx
  rw [List.mem_singleton.mp hx]
  exact h

theorem Ledger.add {T' : Finset ℤ} {r s r' s' : ℕ} (h : Ledger P a L T r s)
    (g : Ledger P a L T' r' s') :
    Ledger P a L (T + T') (r+r') (s+s') := by
  obtain ⟨l,hl,ht,hs,h⟩ := h
  obtain ⟨u,hu,ht',hs',g⟩ := g
  refine ⟨l++u,by simp [hl,hu],by simp [ht,ht'],by simp [hs,hs'],?_⟩
  intro x hx
  exact (List.mem_append.mp hx).elim (h x) (g x)

theorem Ledger.indexed {r s : ℕ} (h : Ledger P a L T r s) :
    ∃ (S : Fin r → Finset ℤ) (p : Fin r → ℕ), (∑ i, S i) = T ∧ (∑ i, p i) = s ∧
      ∀ i, Ticket P a L (S i) (p i) := by
  obtain ⟨l,rfl,ht,hs,h⟩ := h
  refine ⟨fun i => l[i.val].1,fun i => l[i.val].2,?_,?_,?_⟩
  · rw [← Fin.sum_ofFn]
    exact (congrArg List.sum (List.ofFn_getElem_eq_map l Prod.fst)).trans ht
  · rw [← Fin.sum_ofFn]
    exact (congrArg List.sum (List.ofFn_getElem_eq_map l Prod.snd)).trans hs
  · exact fun i => h _ (l.get_mem i)

theorem Ledger.factor {r s j : ℕ} {F : ℝ → ℝ}
    (ha : Opening.Aligned U P d m e L) (hP : 0 < P) (hp : P*2^30 ≤ 2^m)
    (hadd : a+n=m) (havg : j*(r+1) ≤ s)
    (hf : Gauss.Shape F) (h : Ledger P a L T (r+1) s)
    (grow : Gauss.Expands F (range (2^n)) (fun x y => (y:ℤ)-x ∈ T)) :
    ∃ W : ℕ → ℝ, (∀ k : ℕ, k ≤ 2^n → (k:ℝ) ≤ W k) ∧
      (∀ k : ℕ, 0 < k → k ≤ 2^n →
        F ((k:ℝ)/2^n) ≤ ((k:ℝ)/2^n) * (W k/k)^(r+1)) ∧
      (∑ u ∈ L.image (rem a), cost L a m m W u) ≤
        2^(((d:ℝ)-j+1)/65536)*L.card := by
  obtain ⟨w,hw,hmono,wt⟩ := line_factors hf n r
  obtain ⟨h₁,h₂⟩ := line_input hw wt
  obtain ⟨S,p,hS,hp',hprice⟩ := h.indexed
  rw [← hS] at grow
  rw [← hp'] at havg
  exact ⟨fun k => k * w k,h₁,h₂,front_cost (S:=S) (p:=p) ha hP hp hadd
    hprice havg (fun k => zero_le_one.trans (hw k)) (zero_lt_one.trans_le (hw 1))
    hmono grow (fun k hk => (wt k hk).le)⟩

#print axioms Ledger.factor

section Prices
variable {r c b o ζ l a' C' s : ℕ} {S : Finset ℕ}

theorem scaled_ticket (slice : Slice G q R C d z U)
    (ha : Opening.Aligned U (period q R) d m e L)
    (hq : 0 < q) (ht : a+b+D=m+e) (hc : C'+D ≤ C)
    (hy : y=1 ∨ y=2) (hp : Deficit G q R C' d') (hr : Realized T z D y ref) :
    Ticket (period q R) a L (scale b T) d' := by
  unfold Ticket
  rw [along_scale]
  exact projected_price slice ha hq ht hc hy hp hr

theorem row_ticket (slice : Slice G q R C d z U)
    (ha : Opening.Aligned U (period q R) d m e L)
    (hq : 0 < q) (ht : a+b+n=m) (hc : C'+(n+e) ≤ C)
    (hp : Deficit G q R C' d') (hr : r < 3^14)
    (hs : ¬3 ∣ s) (hz : r + 3^13*s ≡ 2^e*z [MOD 3^14]) (c : ℕ) :
    Ticket (period q R) a L (scale b (rows n e r c)) d' := by
  obtain ⟨y,hy,h⟩ := row_target n hs hz
  exact scaled_ticket slice ha hq (by omega) hc hy hp (row_realized hr h)

theorem scale_zero (T : Finset ℤ) : scale 0 T = T := by simp [scale]

theorem scale_add (a : ℕ) (S T : Finset ℤ) :
    scale a (S+T) = scale a S + scale a T := by
  ext z
  constructor
  · intro hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨s,hs,t,ht,rfl⟩ := mem_add.mp hu
    exact mem_add.mpr ⟨_,mem_image_of_mem _ hs,_,mem_image_of_mem _ ht,(mul_add _ _ _).symm⟩
  · intro hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨s+t,mem_add.mpr ⟨s,hs,t,ht,rfl⟩,mul_add _ _ _⟩

theorem Ledger.repair (slice : Slice G q R C d z U)
    (ha : Opening.Aligned U (period q R) d m e L)
    (hq : 0 < q) (ht : a+n=m) (hb : b ≤ n) (he : e+b=a')
    (hc : C'+a' ≤ C) (hp : Deficit G q R C' d')
    (key : Correction z a' ζ o b l S)
    (h : Ledger (period q R) a L T r s) (c : ℕ) :
    Ledger (period q R) a L (corrected n b o c S T) (r+2) (s+d'+d') := by
  have hT (J : ℤ) := scaled_ticket (a:=a) (b:=n-b) slice ha hq
    (show a+(n-b)+a'=m+e by omega) hc key.target hp (key.realized J)
  exact (h.add (hT 0).one).add (hT (offset o b c)).one

#print axioms row_ticket
#print axioms Ledger.repair
end Prices

end CollatzLocal.Narrow.DensityRoute.Port.Pass
end
end
