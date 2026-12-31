module
public import D37DeltaNovMasksDefs
public import D37Wire29Masks

/-! Unit headers for longer inverse masks. One extra mark in four positions
can lift a ternary unit by one trit. Fill unused low marks immediately above
the moving word so that the upper header has a fixed weight. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.NovMasks
open CollatzPosDens.Level.FixedTime _root_.CollatzLocal.Fold

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

private theorem choice9 {x y : ℕ} (hx : ¬3 ∣ x) (hy : ¬3 ∣ y) :
    ∃ e < 4, 2^e*y%3 = x%3 ∧ 2^e*y%9 ≠ x%9 := by
  by_cases h₀ : y%3 = x%3 ∧ y%9 ≠ x%9
  · exact ⟨0, by decide, by simpa only [pow_zero,one_mul] using h₀⟩
  by_cases h₁ : 2*y%3 = x%3 ∧ 2*y%9 ≠ x%9
  · exact ⟨1, by decide, by simpa only [pow_one] using h₁⟩
  by_cases h₂ : 4*y%3 = x%3 ∧ 4*y%9 ≠ x%9
  · exact ⟨2, by decide, h₂⟩
  exact ⟨3, by decide, show 8*y%3 = x%3 ∧ 8*y%9 ≠ x%9 by omega⟩

theorem raiseOne {L s p : ℕ} (hp : 0 < p) (h : _root_.CollatzLocal.Fold.Header.Full L s p) :
    _root_.CollatzLocal.Fold.Header.Full (L+4) (s+1) (p+1) := by
  intro x hx
  have hy : ¬3 ∣ 2^L := fun h₂ => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h₂)
  obtain ⟨e,he,h3,h9⟩ := choice9 hx hy
  rw [← pow_add] at h3 h9
  let a := 2^(e+L)
  let b := 3^(p+1)*a + x - a
  have hle : a ≤ 3^(p+1)*a + x :=
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < 3^(p+1))).trans (Nat.le_add_right ..)
  have eq : a+b = 3^(p+1)*a+x := by unfold b; omega
  have hc : 9 ∣ 3^(p+1)*a :=
    dvd_mul_of_dvd_left (show 3^2 ∣ 3^(p+1) from pow_dvd_pow _ (by omega)) _
  change a%3 = x%3 at h3
  change a%9 ≠ x%9 at h9
  have hb : 3 ∣ b := by omega
  have hu : ¬3 ∣ b/3 := by omega
  obtain ⟨u,ul,uo,um⟩ := h _ hu
  obtain ⟨v,vl,vo,vm⟩ := Block.pad_word u (e+L) (by omega)
  have hw : (true::v).length ≤ L+4 := by rw [List.length_cons,vl];omega
  obtain ⟨w,wl,wo,wn⟩ := Block.pad_word (true::v) (L+4) hw
  refine ⟨w,wl,?_,?_⟩
  · rw [wo]
    simp [ones] at vo uo ⊢
    omega
  rw [wn,numerator,vl,vm,pow_succ']
  have hm := (um.mul_left' 3).add_left a
  rw [Nat.mul_div_cancel' hb,eq,pow_succ'] at hm
  exact hm.trans Nat.ModEq.modulus_mul_add

private theorem residual {z a : ℕ} (hz : ¬3 ∣ z) (ha : 3 ∣ a) (r D m : ℕ) :
    ∃ x : ℕ, ¬3 ∣ x ∧ 2^m*x + a ≡ 2^D*z [MOD 3^(r+1)] := by
  let b := 3^(r+1)*a + 2^D*z - a
  have hb : b+a ≡ 2^D*z [MOD 3^(r+1)] := by
    unfold b
    rw [Nat.sub_add_cancel ((Nat.le_mul_of_pos_left a (by positivity : 0<3^(r+1))).trans
      (Nat.le_add_right ..))]
    exact Nat.ModEq.modulus_mul_add
  have hu : ¬3 ∣ 2^D*z := by
    intro h
    rcases Nat.prime_three.dvd_mul.mp h with h|h
    · exact (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
    exact hz h
  have hb' : ¬3 ∣ b := fun h => hu ((hb.dvd_iff (dvd_pow_self 3 (Nat.succ_ne_zero r))).mp
    (dvd_add h ha))
  obtain ⟨e,_,he⟩ := _root_.CollatzLocal.Fold.Header.cycle r m hb'
  exact ⟨2^e,fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h),
    (he.add_right a).trans hb⟩

private theorem bound {s r L v f : ℕ} {u : BWord}
    (hu : u.length = L) (ho : ones u = s)
    (price : 2^v*(3^s*2^L + 2^s*3^r) < 2^s*(3^14*2^(f-21))) :
    2^v*(numerator u+3^r) < 3^14*2^(f-21) := by
  have hb := numerator_bound u
  rw [hu,ho] at hb
  apply Nat.lt_of_mul_lt_mul_left (a := 2^s)
  rw [Nat.mul_left_comm,Nat.mul_add (2^s)]
  have hh : 2^s*numerator u ≤ 3^s*2^L :=
    (Nat.mul_le_mul_left _ (Nat.le_add_right ..)).trans hb
  exact (Nat.mul_le_mul_left _ (Nat.add_le_add_right hh _)).trans_lt price

theorem close {s v r L f D n : ℕ} (hs : 0 < s) (hr : s+v = r)
    (h : _root_.CollatzLocal.Fold.Header.Full L s (r+1)) (hlen : L+v ≤ f)
    (price : 2^v*(3^s*2^L + 2^s*3^r) < 2^s*(3^14*2^(f-21)))
    (hD : f+n ≤ D) : Opening.Closes r D n v f := by
  intro z hz w hw hj
  let k := v-ones w
  let b := List.replicate k true
  let a := b ++ w
  have bl : b.length = k := List.length_replicate
  have bo : ones b = k := by simp [b,ones]
  have ao : ones a = v := by rw [show a = b++w from rfl,ones_append,bo]; unfold k; omega
  have al : a.length = k+n := by rw [show a = b++w from rfl,List.length_append,bl,hw]
  have hk : k ≤ v := Nat.sub_le _ _
  have hd : 3 ∣ 3^s*numerator a + 3^r :=
    dvd_add (dvd_mul_of_dvd_left (dvd_pow_self _ hs.ne') _)
      (dvd_pow_self _ (by omega))
  obtain ⟨x,hx,he⟩ := residual hz hd r D a.length
  obtain ⟨u,ul,uo,un⟩ := h x hx
  obtain ⟨t,tl,to',tn⟩ := Block.pad_word (u ++ a) D
    (by rw [List.length_append,ul,al];omega)
  rw [ones_append,uo,ao,hr] at to'
  rw [Joined.append_value,uo] at tn
  refine ⟨t,tl,to',?_,?_,?_⟩
  · rw [tn,add_assoc]
    exact ((un.mul_left _).add_right _).trans he
  · have hq : ones (u ++ b) = r-ones w := by
      rw [ones_append,uo,bo]
      unfold k
      omega
    have hc : numerator t = numerator ((u++b)++w) := by
      rw [List.append_assoc,Joined.append_value,uo]
      exact tn
    rw [hc,Joined.append_value,hq,hw]
    exact Nat.ModEq.modulus_mul_add
  · have ha : numerator a ≤ 3^v*2^a.length := by
      have ha' := numerator_bound a
      rw [ao] at ha'
      exact (Nat.le_add_right ..).trans
        ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^v)).trans ha')
    have ha' : 3^s*numerator a ≤ 2^a.length*3^r := by
      refine (Nat.mul_le_mul_left _ ha).trans_eq ?_
      rw [← mul_assoc,← pow_add,hr,mul_comm]
    rw [tn]
    apply (Nat.add_le_add_left ha' _).trans_lt
    rw [← Nat.mul_add,al,Nat.add_comm k,pow_add,mul_assoc]
    apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hk)).trans_lt
      (bound ul uo price)

#print axioms raiseOne
#print axioms close

end CollatzLocal.Narrow.DensityRoute.Port.NovMasks
end
