module

public import Level.Count.Lift.LiftSlot
public import Level.Count.Forecast.BudgetWords
public import Level.Count.Comparison.CompactWide

/-!
# Closing a marked row at its assigned deadline

The low marks have already been chosen in increasing order inside the
allowed interval. Their integer numerator is retained below the cut,
and a header completes the prescribed number of odd steps.
-/

@[expose] public section
namespace CollatzLocal.Narrow.LiftReplay

open CollatzPosDens.Level.FixedTime CollatzLocal.Fold

variable {r x y D L b t k B n : ℕ} {w : BWord}

def HeaderBound (r k n B : ℕ) : Prop :=
  ∀ x : ℕ, ¬3 ∣ x → ∃ u : BWord, u.length ≤ n ∧ ones u = k ∧
    numerator u ≡ x [MOD 3 ^ (r+1)] ∧ numerator u ≤ B

theorem residue (hx : ¬3 ∣ x) {a : ℕ} (ha : 3 ∣ a) (r D t : ℕ) :
    ∃ z : ℕ, ¬3 ∣ z ∧ 2 ^ t * z + a ≡ 2 ^ D * x [MOD 3 ^ (r+1)] := by
  let u := 3 ^ (r+1) * a + 2 ^ D * x - a
  have hv : a ≤ 3 ^ (r+1) * a + 2 ^ D * x :=
    (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_add_right _ _)
  have hu : u + a ≡ 2 ^ D * x [MOD 3 ^ (r+1)] := by
    unfold u
    rw [Nat.sub_add_cancel hv]
    exact Nat.ModEq.modulus_mul_add
  have hp : ¬3 ∣ 2 ^ D * x := by
    intro he
    rcases Nat.prime_three.dvd_mul.mp he with he | he
    · exact (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow he)
    exact hx he
  have hunit : ¬3 ∣ u := fun h => hp ((hu.dvd_iff (dvd_pow_self _ (by omega))).mp
    (dvd_add h ha))
  obtain ⟨e, _, he⟩ := Header.cycle r t hunit
  exact ⟨2 ^ e, fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h),
    (he.add_right _).trans hu⟩

theorem close_row (hx : ¬3 ∣ x) (hw : w.length + b = t) (hk : ones w = k)
    (hr : k < r) (hd : t+n ≤ D) (hl : D ≤ L+b)
    (hu : HeaderBound r (r-k) n B) (y : ℕ) :
    ∃ H : ℕ, Slot r x y D L H ∧
      H ≡ 2 ^ b * (3 ^ (r-k) * numerator w) [MOD 2 ^ t] ∧
      H ≤ 2 ^ t * (B + 3 ^ (r+1)) := by
  let a := 2 ^ b * (3 ^ (r-k) * numerator w) + 3 ^ r * y
  have ha : 3 ∣ a := dvd_add
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _) _)
    (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
  obtain ⟨z, hz, hc⟩ := residue hx ha r D t
  obtain ⟨v, hv, hvr, he, hb⟩ := hu z hz
  obtain ⟨u, hu, hones, heq⟩ := Block.pad_word v (D-t) (by omega)
  let H := 2 ^ t * numerator v + 2 ^ b * (3 ^ (r-k) * numerator w)
  refine ⟨H, ⟨?_, b, u ++ w, ?_, ?_, ?_, ?_⟩, Nat.ModEq.modulus_mul_add, ?_⟩
  · unfold H
    rw [add_assoc]
    exact ((he.mul_left _).add_right _).trans hc
  · rw [List.length_append]; omega
  · rw [List.length_append]; omega
  · rw [show ones (u ++ w) = ones u + ones w by simp [ones], hones, hvr, hk]
    omega
  · rw [Joined.append_value, heq, hones, hvr]
    unfold H
    rw [mul_add, ← mul_assoc, ← pow_add, show b + w.length = t by omega]
  have hm := numerator_bound w
  rw [hk] at hm
  have h₁ : numerator w ≤ 3 ^ k * 2 ^ w.length :=
    (Nat.le_add_right _ _).trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans hm)
  have h₂ : 2 ^ b * (3 ^ (r-k) * numerator w) ≤ 2 ^ t * 3 ^ (r+1) := by
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₁)).trans ?_
    rw [← mul_assoc (3 ^ (r-k)), ← pow_add, Nat.sub_add_cancel hr.le,
      mul_comm (3 ^ r), ← mul_assoc, ← pow_add, show b + w.length = t by omega]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  rw [mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hb) h₂

private theorem ordinary13 {k : ℕ} (hk : 5 ≤ k) (hk' : k ≤ 13) :
    HeaderBound 13 k 91 (211 * 2 ^ 86) := by
  intro x hx
  by_cases h5 : k = 5
  · subst k
    obtain ⟨w, hw, ho, he⟩ := Compact.full91 x hx
    have hb := numerator_bound w
    rw [hw, ho] at hb
    exact ⟨w, hw.le, ho, he, by omega⟩
  let v := List.replicate (k - 6) true
  have hv : v.length = k - 6 := List.length_replicate
  have hv' : ones v = k - 6 := by simp [v, ones]
  obtain ⟨t, ht, hh⟩ := Block.shifted_residue (a := 3 ^ 6 * numerator v) hx
    (dvd_mul_of_dvd_left (by decide) _) 0 v.length
  rw [pow_zero, one_mul] at hh
  obtain ⟨u, hu, ho, he⟩ := Compact.full60 t ht
  have hlen : (u ++ v).length ≤ 67 := by rw [List.length_append, hu, hv]; omega
  have hw : ones (u ++ v) = k := by
    rw [show ones (u ++ v) = ones u + ones v by simp [ones], ho, hv']
    omega
  refine ⟨u ++ v, by omega, hw, ?_, ?_⟩
  · rw [Joined.append_value, ho]
    exact ((he.mul_left _).add_right _).trans hh
  have hb := numerator_bound (u ++ v)
  rw [hw] at hb
  have hc := hb.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) hk')
    (Nat.pow_le_pow_right (by decide : 0 < 2) hlen))
  have hd := Nat.le_mul_of_pos_left (numerator (u ++ v) + 2 ^ (u ++ v).length)
    (by positivity : 0 < 2 ^ k)
  exact (Nat.le_add_right _ _).trans (hd.trans (hc.trans (by decide +kernel)))

theorem HeaderBound.weaken (h : HeaderBound r k n B) {n' B' : ℕ} (hn : n ≤ n') (hb : B ≤ B') :
    HeaderBound r k n' B' := by
  intro x hx
  obtain ⟨w, hw, ho, he, hv⟩ := h x hx
  exact ⟨w, hw.trans hn, ho, he, hv.trans hb⟩

private theorem early13 {k : ℕ} (hk : 3 ≤ k) (hk' : k ≤ 13) :
    HeaderBound 13 k 600 (3 ^ 4 * 2 ^ 600) := by
  by_cases h5 : 5 ≤ k
  · exact (ordinary13 h5 hk').weaken (by decide) (by decide +kernel)
  intro x hx
  have h (w : BWord) (hw : w.length ≤ 600) (ho : ones w = k) :
      numerator w ≤ 3 ^ 4 * 2 ^ 600 := by
    have hd := Nat.le_mul_of_pos_left (numerator w + 2 ^ w.length)
      (by positivity : 0 < 2 ^ ones w)
    exact (Nat.le_add_right _ _).trans (hd.trans ((numerator_bound w).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
        (Nat.pow_le_pow_right (by decide) hw))))
  rcases (by omega : k = 3 ∨ k = 4) with rfl | rfl
  · obtain ⟨u,hu,ho,he⟩ := Compact.full600 x hx
    exact ⟨u,hu.le,ho,he,h u hu.le ho⟩
  obtain ⟨u,hu,ho,he⟩ := Compact.full185 x hx
  exact ⟨u,by omega,ho,he,h u (by omega) ho⟩

theorem close13_low (hx : ¬3 ∣ x) (hw : w.length + b = t) (hk : ones w = k)
    (hbudget : k ≤ 8) (hd : t+91 ≤ D) (hl : D ≤ L+b) (y : ℕ) :
    ∃ H : ℕ, Slot 13 x y D L H ∧
      H ≡ 2 ^ b * (3 ^ (13-k) * numerator w) [MOD 2 ^ t] ∧
      H ≤ 2 ^ (t+64) * 3 ^ 14 * 186 := by
  obtain ⟨H,hs,he,hb⟩ := close_row (r := 13) hx hw hk (by omega) hd hl
    (ordinary13 (by omega) (by omega)) y
  refine ⟨H, hs, he, hb.trans ?_⟩
  rw [pow_add (2 : ℕ) t 64, mul_assoc (2 ^ t), mul_assoc (2 ^ t)]
  exact Nat.mul_le_mul_left _ (by decide +kernel)

theorem close13_early (hx : ¬3 ∣ x) (hw : w.length + b = t) (hk : ones w = k)
    (hbudget : k ≤ 10) (hd : t+600 ≤ D) (hl : D ≤ L+b) (y : ℕ) :
    ∃ H : ℕ, Slot 13 x y D L H ∧
      H ≡ 2 ^ b * (3 ^ (13-k) * numerator w) [MOD 2 ^ t] ∧
      H ≤ 2 ^ (t+584) * 3 ^ 14 * 186 := by
  obtain ⟨H,hs,he,hb⟩ := close_row (r := 13) hx hw hk (by omega) hd hl
    (early13 (by omega) (by omega)) y
  refine ⟨H, hs, he, hb.trans ?_⟩
  rw [pow_add (2 : ℕ) t 584, mul_assoc (2 ^ t), mul_assoc (2 ^ t)]
  exact Nat.mul_le_mul_left _ (by decide +kernel)

theorem close13_high (hx : ¬3 ∣ x) (hw : w.length + b = t) (hk : ones w = k)
    (hbudget : k ≤ 4) (hd : t+91 ≤ D) (hl : D ≤ L+b) (y : ℕ) :
    ∃ H : ℕ, Slot 13 x y D L H ∧
      H ≡ 2 ^ b * (3 ^ (13-k) * numerator w) [MOD 2 ^ t] ∧
      H ≤ 2 ^ t * 3 ^ 14 * 4601 := by
  have h : HeaderBound 13 (13-k) 91 22000000000 :=
    Compact.bounded9to13 (by omega) (by omega)
  obtain ⟨H,hs,he,hb⟩ := close_row (r := 13) hx hw hk (by omega) hd hl h y
  refine ⟨H, hs, he, hb.trans ?_⟩
  rw [mul_assoc (2 ^ t)]
  exact Nat.mul_le_mul_left _ (by decide +kernel)

end CollatzLocal.Narrow.LiftReplay
end

/-!
# Closing the lower positions of a 26-letter summand

A 12-letter header suffices when ten through fourteen marks remain
in the lower part. At nine or fewer marks, two independent headers
at modulus 3^14 are shorter. The early cases need one extra header
per capacity, followed by at most three fixed terms.
-/

@[expose] public section
namespace CollatzLocal.Narrow.LiftReplay

open CollatzPosDens.Level.FixedTime CollatzLocal.Fold

variable {r n k j x t b D L : ℕ} {w : BWord}

private theorem trim (n : ℕ) (w : BWord) (h : numerator w < 2 ^ n) :
    ∃ v : BWord, v.length = n ∧ ones v = ones w ∧ numerator v = numerator w := by
  induction w with
  | nil => exact Block.pad_word [] n (by simp)
  | cons a w ih =>
    by_cases hk : (a :: w).length ≤ n
    · exact Block.pad_word _ _ hk
    cases a with
    | true =>
      have hlen : n ≤ w.length := by simp at hk; omega
      have hm := Nat.pow_le_pow_right (by decide : 0 < 2) hlen
      rw [numerator] at h
      omega
    | false =>
      obtain ⟨v,hv,ho,he⟩ := ih h
      exact ⟨v,hv,by simpa [ones] using ho,he⟩

private theorem full35 : Header.Full 35 13 14 := by
  intro x hx
  obtain ⟨w,_,hw,he,hb⟩ := Compact.bounded13 x hx
  obtain ⟨v,hv,ho,hh⟩ := trim 35 w (hb.trans_lt (by decide))
  exact ⟨v,hv,ho.trans hw,by rw [hh]; exact he⟩

private theorem extra185 (hk : 4 ≤ k) (hk' : k ≤ 13) : Header.Full 185 k 14 := by
  by_cases h : k = 4
  · subst k
    exact Compact.full185
  intro x hx
  obtain ⟨w,hw,ho,he,_⟩ := Block.header Compact.full91 Compact.full60
    (by omega : 5 ≤ k) hk' hx
  exact Header.Realizes.pad ⟨w,hw,ho,he⟩ (by decide : 91 ≤ 185)

private theorem extra220 (hk : 17 ≤ k) (hk' : k ≤ 26) : Header.Full 220 k 27 := by
  have h : Header.Writes 185 (k-13) 1 13 1 := by
    intro i hi
    apply extra185 (by omega) (by omega)
    norm_num <;> omega
  rw [show k = 13 + (k-13) by omega]
  exact Header.combine (by decide : 0 < 13) (k := 1) full35 h

private theorem head_bound (h : Header.Full n k 27) (hn : k ≤ n) :
    HeaderBound 26 k n (3 ^ k * 2 ^ (n-k)) := by
  intro x hx
  obtain ⟨w, hw, ho, he⟩ := h x hx
  refine ⟨w,hw.le,ho,he,?_⟩
  have hb := numerator_bound w
  rw [ho, hw] at hb
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2 ^ k)
  rw [mul_left_comm _ (3 ^ k), ← pow_add, Nat.add_sub_of_le hn]
  exact (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans hb

/-- Append fixed terms to a full header. Their residue is removed before
the header is chosen. -/
private theorem add_terms {g : ℕ} (h : Header.Full n k 27)
    (hn : k ≤ n) (hk : 0 < k) (hj : k ≤ j) (hg : j ≤ k + g) :
    HeaderBound 26 j (n+g)
      (2 ^ g * (3 ^ k * 2 ^ (n-k)) + 3 ^ k * (3 ^ g * 2 ^ g)) := by
  intro x hx
  let v := List.replicate (j-k) true
  have hv : v.length = j-k := List.length_replicate
  have hv' : ones v = j-k := by simp [v, ones]
  have ha : 3 ∣ 3 ^ k * numerator v := dvd_mul_of_dvd_left (dvd_pow_self _ hk.ne') _
  obtain ⟨z,hz,he⟩ := residue hx ha 26 0 v.length
  rw [pow_zero, one_mul] at he
  obtain ⟨w,hw,ho,hc,hb⟩ := head_bound h hn z hz
  refine ⟨w ++ v, by rw [List.length_append]; omega, ?_, ?_, ?_⟩
  · rw [show ones (w ++ v) = ones w + ones v by simp [ones],ho,hv',Nat.add_sub_of_le hj]
  · rw [Joined.append_value,ho]
    exact ((hc.mul_left _).add_right _).trans he
  have hlen : v.length ≤ g := by omega
  have hlow : numerator v ≤ 3 ^ g * 2 ^ g := by
    have h₁ := Nat.le_mul_of_pos_left (numerator v + 2 ^ v.length)
      (by positivity : 0 < 2 ^ ones v)
    exact (Nat.le_add_right _ _).trans (h₁.trans ((numerator_bound v).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
        (Nat.pow_le_pow_right (by decide) hlen))))
  rw [Joined.append_value,ho]
  exact Nat.add_le_add (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hlen) hb)
    (Nat.mul_le_mul_left _ hlow)

def allowance26 (s : ℕ) : ℕ := 2 ^ (s+192) * 3 ^ 27 * 154000 - 3 ^ 27

private theorem normal26 (h : Header.Full 241 12 27) (hk : 12 ≤ k) (hk' : k ≤ 26) :
    HeaderBound 26 k 245 (allowance26 0) := by
  rcases le_or_gt 17 k with h17 | h17
  · have a := head_bound (extra220 h17 hk') (by omega)
    refine a.weaken (by decide) ?_
    have h₁ : 3 ^ k * 2 ^ (220-k) ≤ 3 ^ 26 * 2 ^ (220-17) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hk')
        (Nat.pow_le_pow_right (by decide) (by omega))
    exact h₁.trans (by decide +kernel)
  exact (add_terms (g := 4) h (by decide) (by decide) hk (by omega)).weaken
    (by decide) (by decide +kernel)

private theorem early17 (h : Header.Full 241 12 27) (h' : Header.Full 935 9 27)
    (hk : 9 ≤ k) (hk' : k ≤ 26) :
    HeaderBound 26 k 937 (allowance26 710) := by
  rcases le_or_gt 12 k with h12 | h12
  · exact (normal26 h h12 hk').weaken (by decide) (by decide +kernel)
  exact (add_terms (g := 2) h' (by decide) (by decide) hk (by omega)).weaken
    (by decide) (by decide +kernel)

private theorem early18 (h : Header.Full 241 12 27) (h' : Header.Full 1550 8 27)
    (hk : 8 ≤ k) (hk' : k ≤ 26) :
    HeaderBound 26 k 1553 (allowance26 1325) := by
  rcases le_or_gt 12 k with h12 | h12
  · exact (normal26 h h12 hk').weaken (by decide) (by decide +kernel)
  exact (add_terms (g := 3) h' (by decide) (by decide) hk (by omega)).weaken
    (by decide) (by decide +kernel)

def Closed26 (x y D L b t s k : ℕ) (w : BWord) : Prop :=
  ∃ H : ℕ, Slot 26 x y D L H ∧
    H ≡ 2 ^ b * (3 ^ (26-k) * numerator w) [MOD 2 ^ t] ∧
    H ≤ 2 ^ (t+s+192) * 3 ^ 27 * 154000

private theorem close26 {s : ℕ} (hx : ¬3 ∣ x) (hw : w.length+b = t) (hk : ones w = k)
    (hr : k < 26) (hd : t+n ≤ D) (hl : D ≤ L+b)
    (hu : HeaderBound 26 (26-k) n (allowance26 s)) (y : ℕ) : Closed26 x y D L b t s k w := by
  obtain ⟨H,hs,he,hb⟩ := close_row hx hw hk hr hd hl hu y
  refine ⟨H, hs, he, hb.trans ?_⟩
  have ha : 3 ^ 27 ≤ 2 ^ (s+192) * 3 ^ 27 * 154000 :=
    (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_right _ (by decide))
  unfold allowance26
  rw [show 26 + 1 = 27 by decide, Nat.sub_add_cancel ha,
    add_assoc t s 192, pow_add (2 : ℕ) t (s+192)]
  exact le_of_eq (by simp only [mul_assoc])

theorem close26_low (h : Header.Full 241 12 27) (hx : ¬3 ∣ x)
    (hw : w.length+b = t) (hk : ones w = k)
    (hmarks : k ≤ 14) (hd : t+245 ≤ D) (hl : D ≤ L+b) (y : ℕ) :
    Closed26 x y D L b t 0 k w :=
  close26 hx hw hk (by omega) hd hl (normal26 h (by omega) (by omega)) y

theorem close26_17 (h : Header.Full 241 12 27) (h' : Header.Full 935 9 27)
    (hx : ¬3 ∣ x) (hw : w.length+b = t) (hk : ones w = k)
    (hmarks : k ≤ 17) (hd : t+937 ≤ D) (hl : D ≤ L+b) (y : ℕ) :
    Closed26 x y D L b t 710 k w :=
  close26 hx hw hk (by omega) hd hl (early17 h h' (by omega) (by omega)) y

theorem close26_18 (h : Header.Full 241 12 27) (h' : Header.Full 1550 8 27)
    (hx : ¬3 ∣ x) (hw : w.length+b = t) (hk : ones w = k)
    (hmarks : k ≤ 18) (hd : t+1553 ≤ D) (hl : D ≤ L+b) (y : ℕ) :
    Closed26 x y D L b t 1325 k w :=
  close26 hx hw hk (by omega) hd hl (early18 h h' (by omega) (by omega)) y

end CollatzLocal.Narrow.LiftReplay
end
