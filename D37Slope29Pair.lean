module
public import D37ClipLiteScale
public import Level.Five.GateJoinedInput
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-! Two independent words with a common odd multiplier. A one-bit split
spends one unit except when the remaining capacities differ by one and
both are positive. In that case two bits cost at most 1.414 units. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Slope29
namespace PairMethod
open Clip

open Finset Gauss CollatzPosDens.Level.FixedTime _root_.CollatzLocal.Fold
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

/-- Two rows can have unequal residual capacities. -/
def pay (i q : ℕ) (u : BWord) := q * 3^(i-ones u) * numerator u

def TwinRow (m i j q x y : ℕ) : Prop :=
  ∃ u v : BWord, u.length = m ∧ v.length = m ∧ ones u ≤ i ∧ ones v ≤ j ∧
    y ≡ x + pay i q u + pay j q v [MOD 2^m]

def Twin (m i j : ℕ) (s : ℝ) : Prop :=
  ∀ q : ℕ, Odd q → Expands (shift s) (range (2^m)) (TwinRow m i j q)

variable {m i j b q x y : ℕ} {a d s t : ℝ}

theorem twin_thin (e : s ≤ t) (h : Twin m i j t) : Twin m i j s :=
  fun z hz => (h z hz).weaken ⟨0,mem_range.mpr (by positivity)⟩
    (fun p _ => shift_le e p)

theorem twin_swap (h : Twin m i j t) : Twin m j i t := by
  intro z hz
  apply (h z hz).mono
  rintro u _ v _ ⟨l,r,hl,hr,cl,cr,e⟩
  exact ⟨r,l,hr,hl,cr,cl,by rwa [Nat.add_right_comm]⟩

theorem pay_append {u v : BWord} (h : ones u + ones v ≤ i) :
    pay i q (u++v) = 2^v.length * pay (i-ones v) q u + pay i q v := by
  have he : i-(ones u+ones v)+ones u = i-ones v := by omega
  have hf : i-(ones u+ones v) = i-ones v-ones u := by omega
  have hz : (3:ℕ)^(i-ones v) = 3^(i-(ones u+ones v))*3^ones u := by
    rw [←pow_add,he]
  unfold pay
  rw [Joined.append_value,ones_append,hz,hf]
  ring

/-- The high address is translated by the carry from the two low masks. -/
theorem digit_lift {u v : BWord} (hl : u.length = b) (hr : v.length = b)
    (cl : ones u ≤ i) (cr : ones v ≤ j) (hy : y < 2^b)
    (lo : y ≡ x + pay i q u + pay j q v [MOD 2^b])
    (hi : Expands (shift s) (range (2^m)) (TwinRow m (i-ones u) (j-ones v) q)) :
    Expands (shift s) (range (2^m))
      (fun p r => TwinRow (b+m) i j q (pack b (x,p)) (pack b (y,r))) := by
  let carry := (x + pay i q u + pay j q v) / 2^b
  have key : y + 2^b * carry = x + pay i q u + pay j q v := by
    have h : y = (x + pay i q u + pay j q v) % 2^b :=
      (Nat.mod_eq_of_lt hy).symm.trans lo
    rw [h]
    exact Nat.mod_add_div _ _
  apply hi.transport id (fun z => (z+carry)%2^m) (Set.bijOn_id _) (rotate_bij m carry)
  rintro p _ r _ ⟨w,z,hw,hz,cw,cz,e⟩
  have h₁ : ones w + ones u ≤ i := by omega
  have h₂ : ones z + ones v ≤ j := by omega
  refine ⟨w++u,z++v,by rw [List.length_append,hw,hl,add_comm],
    by rw [List.length_append,hz,hr,add_comm],by rwa [ones_append],by rwa [ones_append],?_⟩
  rw [pay_append h₁, pay_append h₂, hl, hr, pow_add]
  have h := (((Nat.mod_modEq _ _).trans (e.add_right carry)).mul_left' (2^b)).add_left y
  refine h.trans ?_
  apply congrArg (fun z => z % (2^b * 2^m))
  simp only [pack,id_eq]
  rw [mul_add, ← add_assoc, add_right_comm y, key]
  ring

def toll (a : ℝ) (x y : ℕ) := if x=y then (0:ℝ) else a

theorem toll_ok (b : ℕ) (ha : 0 ≤ a) (hs : 0 < s)
    (he : a^2 ≤ 4*(1-s^2)) : DigitBound (range (2^b)) (toll a) s := by
  refine DigitBound.of_range (S:=range (2^b)) (c:=toll a)
    ⟨0,mem_range.mpr (by positivity)⟩ hs ?_ ?_ ?_ he
  · intro x _
    simp [toll]
  · intro x _ y _ z _
    unfold toll
    split_ifs <;> first | linarith | grind
  · intro x _ y _
    unfold toll
    split <;> simp_all

/-- A certificate for a single low-digit comparison. -/
def Options (m i j b : ℕ) (a d : ℝ) : Prop :=
  ∀ q : ℕ, Odd q → ∀ x < 2^b, ∀ y < 2^b,
    ∃ u v : BWord, u.length = b ∧ v.length = b ∧ ones u ≤ i ∧ ones v ≤ j ∧
      (y ≡ x + pay i q u + pay j q v [MOD 2^b]) ∧
      Twin m (i-ones u) (j-ones v) (d-toll a x y)

theorem twin_split (ha : 0 ≤ a) (hd : 0 < d) (ht : 0 < t)
    (hs : t^2 ≤ d^2*(1-a^2/4))
    (h : Options m i j b a d) : Twin (b+m) i j t := by
  intro q hq
  have hb : a^2 ≤ 4*(1-(t/d)^2) := by
    rw [div_pow]
    field_simp
    linarith only [hs]
  have H := toll_ok b ha (div_pos ht hd) hb
  let M (x y p r : ℕ) := TwinRow (b+m) i j q (pack b (x,p)) (pack b (y,r))
  have hm : ∀ x ∈ range (2^b), ∀ y ∈ range (2^b),
      Expands (shift (d-toll a x y)) (range (2^m)) (M x y) := by
    intro x hx y hy
    obtain ⟨u,v,hl,hr,cl,cr,lo,hi⟩ := h q hq x (mem_range.mp hx) y (mem_range.mp hy)
    exact digit_lift hl hr cl cr (mem_range.mp hy) lo (hi q hq)
  have r := H.product (T:=range (2^m)) (H:=M) ⟨0, mem_range.mpr (by positivity)⟩ hd.le hm
  rw [div_mul_cancel₀ _ hd.ne'] at r
  exact r.transport _ _ (pack_bij b m) (pack_bij b m) fun _ _ _ _ e => e

theorem twin_base (h : (i=0 ∧ j=0 ∧ t ≤ 0) ∨ m=0) : Twin m i j t := by
  intro z _
  have hc : ∀ p, p ∈ range (2^m) → TwinRow m i j z p p := by
    intro p _
    obtain ⟨w,hw,hk,_⟩ := row_diag m 0 z p
    have hn : numerator w = 0 := by
      have b := numerator_bound w
      rw [show ones w = 0 from Nat.eq_zero_of_le_zero hk, pow_zero, pow_zero, one_mul,one_mul] at b
      omega
    refine ⟨w,w,hw,hw,hk.trans (Nat.zero_le _),hk.trans (Nat.zero_le _),?_⟩
    simp [pay, hn,Nat.ModEq]
  intro U hu V hv hUV
  have hsub : U ⊆ V := fun p hp => hUV p hp p (hu hp) (hc p (hu hp))
  rcases h with h|h
  · apply (shift_le h.2.2 _).trans
    rw [zero_shift]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) (by positivity)
  rcases U.eq_empty_or_nonempty with rfl | ⟨p,hp⟩
  · simp
    positivity
  have eq : U = range (2^m) := by
    apply Subset.antisymm hu
    intro z hz
    have h₁ := mem_range.mp (hu hp)
    have h₂ := mem_range.mp hz
    rw [h,pow_zero] at h₁ h₂
    rwa [show z = p by omega]
  have eq' : V = range (2^m) := Subset.antisymm hv (eq ▸ hsub)
  rw [eq,eq',div_self (by rw [card_range]; positivity),shift_one]

theorem one_options (hi : 1 ≤ i)
    (leave : Twin m i j d) (mark : Twin m (i-1) j (d-a)) :
    Options m i j 1 a d := by
  intro q hq x hx y hy
  by_cases e : x=y
  · subst y
    refine ⟨[false],[false],rfl,rfl,by simp [ones],by simp [ones],?_,?_⟩
    · simp [pay,numerator,Nat.ModEq]
    · simpa [toll,ones] using leave
  · have h : Odd (q*3^(i-1)) := hq.mul ((show Odd (3:ℕ) from ⟨1,rfl⟩).pow)
    obtain ⟨r,hr⟩ := h
    refine ⟨[true],[false],rfl,rfl,by simpa [ones] using hi,by simp [ones],?_,?_⟩
    · simp [pay,ones,numerator,Nat.ModEq]
      omega
    · simpa [toll,e,ones] using mark

theorem two_options (hj : 1 ≤ j)
    (leave : Twin m (j+1) j d) (left : Twin m j j (d-a))
    (right : Twin m (j+1) (j-1) (d-a)) :
    Options m (j+1) j 2 a d := by
  intro q hq x hx y hy
  by_cases e : x = y
  · subst y
    refine ⟨[false,false],[false,false],rfl,rfl,by simp [ones],by simp [ones],?_,?_⟩
    · simp [pay,numerator,Nat.ModEq]
    · simpa [toll,ones] using leave
  · have ho : Odd (q*3^(j-1)) := hq.mul ((show Odd (3:ℕ) from ⟨1,rfl⟩).pow)
    obtain ⟨r,hr⟩ := ho
    have hf : q*3^j=3*(2*r+1) := by
      rw [← hr]
      conv_lhs => rw [← Nat.sub_add_cancel hj, pow_succ]
      ring
    have key : (y ≡ x + q*3^j [MOD 4]) ∨ (y ≡ x + q*3^(j-1) [MOD 4]) ∨
        (y ≡ x + q*3^j*2 [MOD 4]) := by
      unfold Nat.ModEq
      rw [hf,hr]
      rcases Nat.even_or_odd r with ⟨k,rfl⟩ | ⟨k,rfl⟩ <;> omega
    rcases key with h|h|h
    · refine ⟨[false,true],[false,false],rfl,rfl,by simp [ones],by simp [ones],?_,?_⟩
      · simpa [pay,ones,numerator] using h
      · simpa [toll,e,ones] using left
    · refine ⟨[false,false],[false,true],rfl,rfl,by simp [ones],by simpa [ones] using hj,?_,?_⟩
      · simpa [pay,ones,numerator] using h
      · simpa [toll,e,ones] using right
    · refine ⟨[true,false],[false,false],rfl,rfl,by simp [ones],by simp [ones],?_,?_⟩
      · simpa [pay,ones,numerator] using h
      · simpa [toll,e,ones] using left


/-- Radius in thousandths of a mark. -/
def pairRad (i j : ℕ) : ℕ := 1000*(i+j)+414*min (min i j) ((i+j-1)/2)

def gain (r m : ℕ) := (r:ℝ)/1000 * alpha m

private theorem gain_pos {r : ℕ} (hr : 0 < r) (hm : m ≤ 3400) : 0 < gain r m :=
  mul_pos (div_pos (by exact_mod_cast hr) (by norm_num)) (alpha_pos hm)

private theorem drop {r s c : ℕ} (hm : m ≤ 3400) (h : r ≤ s+c) :
    gain r m - gain c m ≤ gain s m := by
  have h' : (r:ℝ) ≤ (s:ℝ)+c := by exact_mod_cast h
  unfold gain
  linarith only [mul_le_mul_of_nonneg_right h' (alpha_pos hm).le]

private theorem scaled {n c : ℕ}
    (hs : alpha n ^ 2 ≤ alpha m ^ 2 * (1 - (gain c m)^2/4)) (r : ℕ) :
    (gain r n)^2 ≤ (gain r m)^2 * (1 - (gain c m)^2/4) := by
  have h := mul_le_mul_of_nonneg_left hs (sq_nonneg ((r:ℝ)/1000))
  unfold gain at *
  linarith only [h]

private theorem initial (hi : 1 ≤ i) :
    Twin 1 i j (gain (pairRad i j) 1) := by
  have h := gain_pos (show 0 < pairRad i j by unfold pairRad; omega) (by decide : 1 ≤ 3400)
  change Twin (1+0) _ _ _
  apply twin_split (a:=0) (d:=gain (pairRad i j) 1) le_rfl h h (by simp)
  exact one_options hi (twin_base (Or.inr rfl)) (twin_base (Or.inr rfl))

private theorem one (hl : 1 ≤ m) (hm : m+1 ≤ 3400) (hj : j ≤ i) (hi : 1 ≤ i)
    (hgap : i ≠ j+1 ∨ j=0)
    (ih : ∀ i j, Twin m i j (gain (pairRad i j) m)) :
    Twin (m+1) i j (gain (pairRad i j) (m+1)) := by
  have hp : 0 < pairRad i j := by unfold pairRad; omega
  have hx : m ≤ 3400 := by omega
  have hs : alpha (m+1)^2 ≤ alpha m^2 * (1 - (gain 1000 m)^2/4) := by
    simpa [gain] using alpha_step hl hm
  conv => arg 1; rw [Nat.add_comm m 1]
  apply twin_split (a:=gain 1000 m) (d:=gain (pairRad i j) m)
    (gain_pos (by decide) hx).le (gain_pos hp hx) (gain_pos hp hm) (scaled hs _)
  exact one_options hi (ih i j) (twin_thin
    (drop hx (by unfold pairRad; omega)) (ih (i-1) j))

private theorem two (hm : m+2 ≤ 3400) (hj : 1 ≤ j)
    (ih : ∀ i j, Twin m i j (gain (pairRad i j) m)) :
    Twin (m+2) (j+1) j (gain (pairRad (j+1) j) (m+2)) := by
  have hp : 0 < pairRad (j+1) j := by unfold pairRad; omega
  have hx : m ≤ 3400 := by omega
  have hs : alpha (m+2)^2 ≤ alpha m^2 * (1 - (gain 1414 m)^2/4) := by
    unfold gain
    norm_num
    linarith only [alpha_pair hm,sq_nonneg ((alpha m)^2)]
  conv => arg 1; rw [Nat.add_comm m 2]
  apply twin_split (a:=gain 1414 m) (d:=gain (pairRad (j+1) j) m)
    (gain_pos (by decide) hx).le (gain_pos hp hx) (gain_pos hp hm) (scaled hs _)
  exact two_options hj (ih _ _)
    (twin_thin (drop hx (by unfold pairRad; omega)) (ih j j))
    (twin_thin (drop hx (by unfold pairRad; omega)) (ih (j+1) (j-1)))

theorem all_widths (m : ℕ) (hm : m ≤ 3400) :
    ∀ i j, Twin m i j (gain (pairRad i j) m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have ordered : ∀ i j, j ≤ i → Twin m i j (gain (pairRad i j) m) := by
      intro i j hj
      by_cases hz : i=0
      · have h : j=0 := by omega
        exact twin_base (Or.inl ⟨hz,h,by simp [gain,pairRad,hz,h]⟩)
      cases m with
      | zero => exact twin_base (Or.inr rfl)
      | succ n =>
        by_cases hn : n=0
        · subst n
          exact initial (by omega)
        by_cases gap : i ≠ j+1 ∨ j=0
        · exact one (by omega) hm hj (by omega) gap (ih n (by omega) (by omega))
        have e : i=j+1 := by omega
        subst i
        obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        exact two hm (by omega) (ih n (by omega) (by omega))
    intro i j
    rcases le_total j i with h|h
    · exact ordered _ _ h
    · have e : pairRad i j = pairRad j i := by unfold pairRad; rw [min_comm i,add_comm i]
      rw [e]
      exact twin_swap (ordered _ _ h)

theorem target : (1360:ℝ)/512 ≤ gain (pairRad 5 5) 64 := by
  apply le_of_sq_le_sq _ (gain_pos (by decide) (by decide)).le
  rw [show pairRad 5 5 = 11656 by decide,gain]
  norm_num
  linarith only [alpha_upper]

end PairMethod

open PairMethod

theorem pair64_strong : Clip.Radius2 64 5 ((1360:ℝ)/512) :=
  twin_thin target (all_widths 64 (by decide) 5 5)

theorem pair64 : Clip.Radius2 64 5 ((1359:ℝ)/512) :=
  twin_thin (by norm_num : (1359:ℝ)/512 ≤ 1360/512)
    (twin_thin target (all_widths 64 (by decide) 5 5))

#print axioms PairMethod.all_widths
#print axioms pair64_strong
#print axioms pair64
end CollatzLocal.Narrow.DensityRoute.Port.Slope29
end
end
