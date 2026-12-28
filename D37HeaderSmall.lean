module

public import Level.Five.GateNarrowCompactMore
public import Level.Five.GateNarrowBudgetWords

/-! Exact universal completions for the direct rank-thirteen lower windows. -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Header

open CollatzPosDens.Level.FixedTime _root_.CollatzLocal.Fold
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

/-- A bounded mask fits any prescribed width for which the bound is below
the first unavailable power. Removing leading zeroes changes no numerator. -/
theorem fit (D : ℕ) (w : BWord) (h : numerator w < 2^D) :
    ∃ u : BWord, u.length = D ∧ ones u = ones w ∧ numerator u = numerator w := by
  induction w with
  | nil => exact Block.pad_word [] D (by simp)
  | cons b v ih =>
    by_cases hlen : (b :: v).length ≤ D
    · exact Block.pad_word _ _ hlen
    have hD : D ≤ v.length := by rw [List.length_cons] at hlen; omega
    cases b with
    | false =>
      rw [numerator] at h
      obtain ⟨u,hu,ho,he⟩ := ih h
      exact ⟨u,hu,by simpa [ones] using ho,he⟩
    | true =>
      have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hD
      rw [numerator] at h
      omega

/-- Two budgeted marks suffice for the 58-bit reserve. -/
theorem six (x : ℕ) (hx : ¬3 ∣ x) :
    ∃ w : BWord, w.length = 60 ∧ ones w = 6 ∧
      numerator w ≡ x [MOD 3^14] ∧ numerator w ≤ 600000000000000000 :=
  Compact.exact_of_complete (k := 2) (by decide) (by decide) (by decide)
    (by decide +kernel) x hx

def capBound (r : ℕ) : ℕ :=
  if r = 5 then 211 * 2^86
  else if r = 6 then 600000000000000000
  else if r = 7 then 71000000000000
  else if r = 8 then 551000000000
  else 22000000000

def capWidth (r : ℕ) : ℕ :=
  if r = 5 then 91 else if r = 6 then 60 else if r = 7 then 47
  else if r = 8 then 40 else 35

def capGuard (r : ℕ) : ℕ :=
  if r = 5 then 93 else if r = 6 then 58 else if r = 7 then 45
  else if r = 8 then 38 else 34

theorem small {r : ℕ} (hr : 5 ≤ r) (hr' : r ≤ 13) (x : ℕ) (hx : ¬3 ∣ x) :
    ∃ w : BWord, w.length = capWidth r ∧ ones w = r ∧
      numerator w ≡ x [MOD 3^14] ∧ numerator w ≤ capBound r := by
  rcases (show r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ 9 ≤ r by omega) with
    rfl | rfl | rfl | rfl | h
  · obtain ⟨w,hw,ho,he⟩ := Compact.full91 x hx
    have hb := numerator_bound w
    rw [hw,ho] at hb
    exact ⟨w,hw,ho,he,by change numerator w ≤ 211*2^86; omega⟩
  · exact six x hx
  · obtain ⟨w,_,ho,he,hb⟩ := Compact.bounded7 x hx
    obtain ⟨v,hv,hvo,hve⟩ := fit 47 w (hb.trans_lt (by decide))
    exact ⟨v,hv,hvo.trans ho,by rw [hve]; exact he,hve.le.trans hb⟩
  · obtain ⟨w,_,ho,he,hb⟩ := Compact.bounded8 x hx
    obtain ⟨v,hv,hvo,hve⟩ := fit 40 w (hb.trans_lt (by decide))
    exact ⟨v,hv,hvo.trans ho,by rw [hve]; exact he,hve.le.trans hb⟩
  · obtain ⟨w,_,ho,he,hb⟩ := Compact.bounded9to13 h hr' x hx
    obtain ⟨v,hv,hvo,hve⟩ := fit 35 w (hb.trans_lt (by decide))
    have hw : capWidth r = 35 := by unfold capWidth; split_ifs <;> omega
    have heq : capBound r = 22000000000 := by unfold capBound; split_ifs <;> omega
    rw [hw, heq]
    exact ⟨v,hv,hvo.trans ho,by rw [hve]; exact he,hve.le.trans hb⟩

private theorem monotone {r s : ℕ} (hr : 5 ≤ r) (hs : r ≤ s) :
    capWidth s ≤ capWidth r ∧ capBound s ≤ capBound r := by
  unfold capWidth capBound
  split_ifs <;> omega

theorem cap_margin {r f : ℕ} (h : capGuard r ≤ f) :
    capBound r < 2^(f+38) ∧ capBound r + 2*3^14 < 3^14*2^(f-21) := by
  have e : capBound r < 2^(capGuard r + 38) ∧
      capBound r + 2*3^14 < 3^14*2^(capGuard r - 21) := by
    unfold capGuard capBound
    split_ifs <;> decide
  exact ⟨e.1.trans_le (Nat.pow_le_pow_right (by decide) (by omega)),
    e.2.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))⟩

theorem low {v j f x : ℕ} (hv : v ≤ 8) (hj : j ≤ v) (hf : capGuard (13-v) ≤ f)
    (hx : ¬3 ∣ x) :
    ∃ w : BWord, w.length = capWidth (13-v) ∧ ones w = 13-j ∧
      numerator w ≡ x [MOD 3^14] ∧ numerator w < 2^(f+38) ∧
      numerator w + 2*3^14 < 3^14*2^(f-21) := by
  obtain ⟨w,hw,ho,he,hb⟩ := small (r := 13-j) (by omega) (by omega) x hx
  obtain ⟨hd,hc⟩ := monotone (r := 13-v) (s := 13-j) (by omega) (by omega)
  obtain ⟨u,hu,uo,ue⟩ := Block.pad_word w _ (hw.le.trans hd)
  have hp := cap_margin hf
  have h' := hb.trans hc
  refine ⟨u, hu, uo.trans ho, ?_⟩
  rw [ue]
  exact ⟨he,h'.trans_lt hp.1,(Nat.add_le_add_right h' _).trans_lt hp.2⟩

/-- Any low word with the allowed count can be closed at the prescribed
unit, retaining its low binary displacement and the real guard. -/
theorem align {v f z D : ℕ} {w : BWord} (hv : v ≤ 8) (hj : ones w ≤ v)
    (hf : capGuard (13-v) ≤ f) (hz : ¬3 ∣ z)
    (hD : capWidth (13-v) + w.length ≤ D) (y : ℕ) :
    ∃ t : BWord, t.length = D ∧ ones t = 13 ∧
      numerator t + 3^13*y ≡ 2^D*z [MOD 3^14] ∧
      numerator t ≡ 3^(13-ones w)*numerator w [MOD 2^w.length] ∧
      numerator t + 2^w.length*3^14 < 2^w.length*(3^14*2^(f-21)) := by
  let k := 13-ones w
  have hk : 0 < k := by unfold k; omega
  have hd : 3 ∣ 3^k*numerator w + 3^13*y :=
    dvd_add (dvd_mul_of_dvd_left (dvd_pow_self _ hk.ne') _)
      (dvd_mul_of_dvd_left (by decide) _)
  obtain ⟨x,hx,he⟩ := Block.shifted_residue hz hd D w.length
  obtain ⟨u,ul,uo,un,_,ub⟩ := low hv hj hf hx
  obtain ⟨t,tl,to',tn⟩ := Block.pad_word (u ++ w) D (by rw [List.length_append,ul];exact hD)
  rw [ones_append,uo] at to'
  rw [Joined.append_value,uo] at tn
  have ge : 3^k*numerator w ≤ 2^w.length*3^14 := by
    have h : numerator w ≤ 3^ones w * 2^w.length :=
      (Nat.le_add_right _ _).trans ((Nat.le_mul_of_pos_left _
        (show 0 < 2 ^ ones w by positivity)).trans (numerator_bound w))
    refine (Nat.mul_le_mul_left (3^k) h).trans ?_
    rw [← Nat.mul_assoc, ← pow_add, show k+ones w=13 by unfold k;omega, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (by decide)
  refine ⟨t,tl,by omega,?_,?_,?_⟩
  · rw [tn, add_assoc]
    exact ((un.mul_left _).add_right _).trans he
  · rw [tn]
    exact Nat.ModEq.modulus_mul_add
  · rw [tn]
    have ht := Nat.mul_lt_mul_of_pos_left ub (by positivity : 0 < 2^w.length)
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (2^w.length) 2, Nat.mul_assoc] at ht
    unfold k at ge
    omega

def Upper (r0 c : ℕ) : Prop :=
  ∀ k, 8 ≤ k → k ≤ 13 → ∀ x : ℕ, x < 3^14 → x ≡ r0 [MOD 3^8] →
    ∃ u : BWord, ones u = k ∧ numerator u ≡ x [MOD 3^14] ∧
      numerator u ≤ 3^14*(c-1)

theorem upper_of_eight {r0 c : ℕ} (hr : ¬3 ∣ r0) (hc : 4601 ≤ c)
    (h : ∀ x : ℕ, x < 3^14 → x ≡ r0 [MOD 3^8] →
      ∃ u : BWord, ones u = 8 ∧ numerator u ≡ x [MOD 3^14] ∧
        numerator u ≤ 3^14*(c-1)) : Upper r0 c := by
  intro k hk hk' x hx he
  rcases hk.eq_or_lt with rfl | ht
  · exact h x hx he
  have hu : ¬3 ∣ x := fun e => hr ((he.dvd_iff (by decide : 3 ∣ 3^8)).mp e)
  obtain ⟨w,_,wo,wn,wb⟩ := Compact.bounded9to13 ht hk' x hu
  exact ⟨w,wo,wn,by omega⟩

private theorem mobile_bound {k h : ℕ} {w : BWord} (hl : w.length = h) (hk : k+ones w=13) :
    3^k*numerator w < 2^h*3^14 := by
  have hp : numerator w ≤ 3^ones w * 2^h := by
    rw [← hl]
    exact (Nat.le_add_right _ _).trans ((Nat.le_mul_of_pos_left _
      (show 0 < 2 ^ ones w by positivity)).trans (numerator_bound w))
  refine (Nat.mul_le_mul_left (3^k) hp).trans_lt ?_
  rw [← mul_assoc, ← pow_add, hk, Nat.mul_comm]
  exact Nat.mul_lt_mul_of_pos_left (by decide) (by positivity)

private theorem close {D h z x k L : ℕ} {u w : BWord}
    (hl : w.length = h) (hk : k+ones w=13) (hu : ones u = k)
    (hD : u.length + h ≤ D) (hb : numerator u + 3^14 ≤ L)
    (hme : numerator u ≡ x [MOD 3^14])
    (hx : 2^h*x + 3^k*numerator w ≡ z [MOD 3^14]) :
    ∃ t : BWord, t.length = D ∧ ones t = 13 ∧
      numerator t ≡ z [MOD 3^14] ∧
      numerator t ≡ 3^(13-ones w)*numerator w [MOD 2^h] ∧
      numerator t < 2^h*L := by
  obtain ⟨t,tl,to',tn⟩ := Block.pad_word (u ++ w) D (by rw [List.length_append,hl];exact hD)
  rw [ones_append,hu,hk] at to'
  rw [Joined.append_value,hl,hu] at tn
  refine ⟨t,tl,to',?_⟩
  rw [tn, show 13-ones w=k by omega]
  refine ⟨((hme.mul_left _).add_right _).trans hx, Nat.ModEq.modulus_mul_add, ?_⟩
  refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_left (2^h) hb)
  rw [mul_add]
  exact Nat.add_lt_add_left (mobile_bound hl hk) _

theorem upper {e r0 c h : ℕ} {w : BWord} (he : 38 ≤ e) (hr : ¬3 ∣ r0)
    (hc : 1 ≤ c) (hc' : c ≤ 57000) (hu : Upper r0 c)
    (hl : w.length = h) (ho : ones w ≤ 5) :
    ∃ t : BWord, t.length = h+e ∧ ones t = 13 ∧
      numerator t ≡ 2^h*r0 [MOD 3^14] ∧
      numerator t ≡ 3^(13-ones w)*numerator w [MOD 2^h] ∧
      numerator t < 2^h*(3^14*c) := by
  let k := 13-ones w
  have hk : 8 ≤ k := by unfold k; omega
  have hd : 3^8 ∣ 3^k*numerator w := dvd_mul_of_dvd_left (pow_dvd_pow _ hk) _
  obtain ⟨t,_,ht⟩ := Block.shifted_residue hr
    ((show 3 ∣ 3^8 by decide).trans hd) h h
  have hsmall : 2^h*t ≡ 2^h*r0 [MOD 3^8] :=
    (Nat.add_modEq_left_iff.mpr hd).symm.trans (ht.of_dvd (by decide : 3^8 ∣ 3^14))
  have hm : t ≡ r0 [MOD 3^8] := Nat.ModEq.cancel_left_of_coprime
    (((show Nat.Coprime 3 2 by decide).pow_left 8).pow_right h) hsmall
  have ht' : t%3^14 ≡ t [MOD 3^14] := Nat.mod_modEq _ _
  obtain ⟨g,go,gn,gb⟩ := hu k hk (by unfold k;omega) _ (Nat.mod_lt _ (by positivity))
    ((ht'.of_dvd (by decide : 3^8 ∣ 3^14)).trans hm)
  have hb : numerator g < 2^e := by
    refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide) he)
    omega
  obtain ⟨u,ul,uo,un⟩ := fit e g hb
  exact close hl (by unfold k;omega) (uo.trans go) (by omega)
    (by rw [un];omega) (by rw [un];exact gn.trans ht') ht

theorem lower {e r0 h : ℕ} {w : BWord} (he : 38 ≤ e) (hr : ¬3 ∣ r0)
    (hl : w.length = h) (ho : ones w ≤ 8) :
    ∃ t : BWord, t.length = h+64+e ∧ ones t = 13 ∧
      numerator t ≡ 2^(h+64)*r0 [MOD 3^14] ∧
      numerator t ≡ 3^(13-ones w)*numerator w [MOD 2^h] ∧
      numerator t < 2^(h+64)*(3^14*186) := by
  let k := 13-ones w
  have hk : 5 ≤ k := by unfold k;omega
  have hd : 3 ∣ 3^k*numerator w := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  obtain ⟨x,hx,ht⟩ := Block.shifted_residue hr hd (h+64) h
  obtain ⟨u,ul,uo,un,ub⟩ := small hk (by unfold k;omega) x hx
  have hw : capWidth k ≤ 91 := by unfold capWidth;split_ifs <;> decide
  have hb : capBound k + 3^14 ≤ 2^64*(3^14*186) := by
    unfold capBound
    split_ifs <;> decide
  rw [show 2^(h+64)*(3^14*186) = 2^h*(2^64*(3^14*186)) by
    rw [pow_add, Nat.mul_assoc]]
  exact close hl (by unfold k;omega) uo (by omega)
    ((Nat.add_le_add_right ub _).trans hb) un ht

theorem upper_four {e r0 h : ℕ} {w : BWord} (he : 35 ≤ e) (hr : ¬3 ∣ r0)
    (hl : w.length = h) (ho : ones w ≤ 4) :
    ∃ t : BWord, t.length = h+e ∧ ones t = 13 ∧
      numerator t ≡ 2^h*r0 [MOD 3^14] ∧
      numerator t ≡ 3^(13-ones w)*numerator w [MOD 2^h] ∧
      numerator t < 2^h*(3^14*4601) := by
  let k := 13-ones w
  have hk : 9 ≤ k := by unfold k;omega
  have hd : 3 ∣ 3^k*numerator w := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  obtain ⟨x,hx,ht⟩ := Block.shifted_residue hr hd h h
  obtain ⟨g,_,go,gn,gb⟩ := Compact.bounded9to13 hk (by unfold k;omega) x hx
  obtain ⟨u,ul,uo,un⟩ := fit 35 g (gb.trans_lt (by decide))
  exact close hl (by unfold k;omega) (uo.trans go) (by omega)
    (by rw [un];omega) (by rw [un];exact gn) ht

private theorem prepend {s : BWord} {i n : ℕ} (hs : s.length ≤ i) (hi : i < n) :
    ∃ w : BWord, w.length = n ∧ ones w = ones s + 1 ∧
      numerator w = 2^i + 3*numerator s := by
  obtain ⟨u,ul,uo,un⟩ := Block.pad_word s i hs
  obtain ⟨w,wl,wo,wn⟩ := Block.pad_word (true :: u) n (by rw [List.length_cons,ul];omega)
  have ho : ones (true :: u) = ones s + 1 := by rw [← uo]; simp [ones]
  exact ⟨w,wl,wo.trans ho,by rw [wn,numerator,ul,un]⟩

theorem correction {u c w i j a : ℕ} (hw : w ≤ j) (hj : j < i) (hi : i < a)
    (h : ∃ x : BWord, x.length = w ∧ ones x = 11 ∧ numerator x = c+3^12*u) :
    ∃ t : BWord, t.length = a ∧ ones t = 13 ∧
      numerator t = 2^i+3*2^j+9*c+3^14*u := by
  obtain ⟨x,xl,xo,xn⟩ := h
  obtain ⟨y,yl,yo,yn⟩ := prepend (xl.le.trans hw) hj
  obtain ⟨t,tl,to',tn⟩ := prepend yl.le hi
  refine ⟨t,tl,by rw [to', yo, xo],?_⟩
  rw [tn, yn, xn]
  ring

#print axioms fit
#print axioms six
#print axioms small
#print axioms cap_margin
#print axioms low
#print axioms align
#print axioms upper_of_eight
#print axioms upper_four
#print axioms upper
#print axioms lower
#print axioms correction

end CollatzLocal.Narrow.DensityRoute.Port.Header
end

