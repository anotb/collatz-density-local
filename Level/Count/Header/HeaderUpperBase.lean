module

public import Level.Count.Header.HeaderBase

/-!
# Upper positions in a 26-mark comparison

A fixed 12-mark prefix determines the translation used on every input.
The 47-bit block returns the altered row to the required residue, while
the prescribed last 192 bits remain unchanged.
-/

@[expose] public section
namespace CollatzLocal.Fold.Header
open CollatzPosDens.Level.FixedTime

def HighTable (v c B : ℕ) : Prop :=
  ∀ {k z : ℕ}, k ≤ v → z ≡ c [MOD 3 ^ (14 - v)] →
    ∃ g : BWord, g.length = 47 ∧ ones g = 14 - k ∧
    numerator g ≡ z [MOD 3 ^ 15] ∧ numerator g ≤ B * 3 ^ 15

namespace Upper

variable {c v B m x y k : ℕ} {f g w : BWord}

private theorem unit_scale (a : ℕ) (hx : ¬3 ∣ x) : ¬3 ∣ 2 ^ a * x := by
  intro h
  rcases Nat.prime_three.dvd_mul.mp h with h | h
  · exact (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  · exact hx h

private theorem solve (p a t : ℕ) (hx : ¬3 ∣ x) (ht : 3 ∣ t) :
    ∃ u, ¬3 ∣ u ∧ 2 ^ a * u + t ≡ x [MOD 3 ^ (p + 1)] := by
  have hle : t ≤ 3 ^ (p + 1) * t + x :=
    (Nat.le_mul_of_pos_left t (by positivity : 0 < 3 ^ (p + 1))).trans (Nat.le_add_right _ _)
  let z := 3 ^ (p + 1) * t + x - t
  have he : z + t ≡ x [MOD 3 ^ (p + 1)] := by
    unfold z
    rw [Nat.sub_add_cancel hle]
    exact Nat.ModEq.modulus_mul_add
  have hz : ¬3 ∣ z := fun h => hx
    ((he.dvd_iff (dvd_pow_self 3 (Nat.succ_ne_zero p))).mp (dvd_add h ht))
  obtain ⟨e, _, hv⟩ := cycle p a hz
  exact ⟨2 ^ e, fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h),
    (hv.add_right t).trans he⟩

private theorem fixed_prefix (full : Full 241 12 27) (m y c : ℕ) (hx : ¬3 ∣ x) :
    ∃ f : BWord, f.length = 242 ∧ ones f = 12 ∧
      2 ^ (m + 192) * (2 ^ 47 * numerator f + 3 ^ 12 * c) + 3 ^ 26 * y ≡
        2 ^ (m + 192 + 289) * x [MOD 3 ^ 27] := by
  let t := 2 ^ (m + 192) * (3 ^ 12 * c) + 3 ^ 26 * y
  have ht : 3 ∣ t := dvd_add
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by decide) _) _)
    (dvd_mul_of_dvd_left (by decide) _)
  obtain ⟨u, hu, hv⟩ := solve 26 (m + 192 + 47) t (unit_scale (m + 192 + 289) hx) ht
  obtain ⟨f, hl, hr, hf⟩ := (full u hu).pad (by decide : 241 ≤ 242)
  refine ⟨f, hl, hr, ?_⟩
  rw [mul_add, ← mul_assoc, ← pow_add, add_assoc]
  exact ((hf.mul_left _).add_right t).trans hv

private theorem inner_word (h : HighTable v c B) (hv : v ≤ 7) (hc : ¬3 ∣ c)
    (hk : k ≤ v) (W : ℕ) :
    ∃ g : BWord, g.length = 47 ∧ ones g = 14 - k ∧
      2 ^ 192 * numerator g + 3 ^ (14 - k) * W ≡ 2 ^ 192 * c [MOD 3 ^ 15] ∧
      numerator g ≤ B * 3 ^ 15 := by
  let t := 3 ^ (14 - k) * W
  have ht : 3 ∣ t := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
  obtain ⟨z, _, hz⟩ := solve 14 192 t (unit_scale 192 hc) ht
  have hl : 3 ^ (14 - v) ∣ t := dvd_mul_of_dvd_left (pow_dvd_pow 3 (by omega)) _
  have hr := hz.of_dvd (pow_dvd_pow 3 (by omega : 14 - v ≤ 14 + 1))
  have he : 2 ^ 192 * z + t ≡ 2 ^ 192 * z [MOD 3 ^ (14 - v)] :=
    Nat.add_modEq_left_iff.mpr hl
  have hzc : z ≡ c [MOD 3 ^ (14 - v)] := Nat.ModEq.cancel_left_of_coprime
    (((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _) (he.symm.trans hr)
  obtain ⟨g, hgl, hgo, hge, hgb⟩ := h hk hzc
  exact ⟨g, hgl, hgo, ((hge.mul_left _).add_right t).trans hz, hgb⟩

private theorem tail_bound (hw : w.length = 192) (hk : ones w = k) (hv : k ≤ 14) :
    3 ^ (14 - k) * numerator w ≤ 2 ^ 192 * 3 ^ 15 := by
  have hb := numerator_bound w
  rw [hw, hk] at hb
  have hs : numerator w ≤ 3 ^ k * 2 ^ 192 :=
    (Nat.le_add_right _ _).trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans hb)
  refine (Nat.mul_le_mul_left _ hs).trans ?_
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hv, mul_comm]
  exact Nat.mul_le_mul_left _ (by decide)

private theorem bounds (hw : w.length = 192) (hk : ones w = k) (hv : k ≤ 14)
    (hg : numerator g ≤ B * 3 ^ 15) :
    3 ^ 12 * (2 ^ 192 * numerator g + 3 ^ (14 - k) * numerator w) ≤
      2 ^ 192 * 3 ^ 27 * (B + 1) := by
  have h := Nat.add_le_add (Nat.mul_le_mul_left (2 ^ 192) hg) (tail_bound hw hk hv)
  exact (Nat.mul_le_mul_left (3 ^ 12) h).trans_eq (by ring)

private theorem close (h : HighTable v c B) (hv : v ≤ 7) (hc : ¬3 ∣ c)
    (hc' : c ≤ 3 ^ 15) (hl : f.length = 242) (hr : ones f = 12)
    (hw : w.length = 192) (hk : ones w ≤ v) :
    let K := 2 ^ 192 * (2 ^ 47 * numerator f + 3 ^ 12 * c)
    ∃ u : BWord, u.length = 481 ∧ ones u = 26 ∧ numerator u ≡ K [MOD 3 ^ 27] ∧
      numerator u ≡ 3 ^ (26 - ones w) * numerator w [MOD 2 ^ 192] ∧
      K ≤ numerator u + 2 ^ 192 * 3 ^ 27 ∧
      numerator u ≤ K + 2 ^ 192 * 3 ^ 27 * (B + 1) := by
  let k := ones w
  obtain ⟨g, hg, hgo, he, hb⟩ := inner_word h hv hc hk (numerator w)
  let u := (f ++ g) ++ w
  let F := 2 ^ 192 * (2 ^ 47 * numerator f)
  let X := 2 ^ 192 * numerator g + 3 ^ (14 - k) * numerator w
  have hc₁ : ones (f ++ g) = 26 - k := by
    rw [show ones (f ++ g) = ones f + ones g by simp [ones], hr, hgo]
    unfold k
    omega
  have hnum : numerator u = 2 ^ 192 * numerator (f ++ g) + 3 ^ (26 - k) * numerator w := by
    unfold u
    rw [Joined.append_value, hw, hc₁]
  have hval : numerator u = F + 3 ^ 12 * X := by
    rw [hnum, Joined.append_value, hg, hr,
      show 26 - k = 12 + (14 - k) by unfold k; omega, pow_add 3 12]
    unfold F X
    ring
  have hlower : 3 ^ 12 * (2 ^ 192 * c) ≤ 2 ^ 192 * 3 ^ 27 :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc')).trans_eq (by ring)
  have hupper : 3 ^ 12 * X ≤ 2 ^ 192 * 3 ^ 27 * (B + 1) :=
    bounds hw rfl (by omega) hb
  dsimp only
  refine ⟨u, by simp [u, hl, hg, hw], ?_, ?_, ?_, ?_, ?_⟩
  · rw [show ones u = ones (f ++ g) + ones w by simp [u, ones, add_assoc], hc₁]
    unfold k
    omega
  · rw [hval, mul_add (2 ^ 192) (2 ^ 47 * numerator f), mul_left_comm _ (3 ^ 12) c,
      show 3 ^ 27 = 3 ^ 12 * 3 ^ 15 by decide]
    exact (he.mul_left' (3 ^ 12)).add_left F
  · rw [hnum]
    exact Nat.ModEq.modulus_mul_add
  · rw [hval, mul_add (2 ^ 192) (2 ^ 47 * numerator f), mul_left_comm _ (3 ^ 12) c]
    exact Nat.add_le_add (Nat.le_add_right _ _) hlower
  · rw [hval, mul_add (2 ^ 192) (2 ^ 47 * numerator f), mul_left_comm _ (3 ^ 12) c]
    exact Nat.add_le_add (Nat.le_add_right _ _) hupper

theorem build (full : Full 241 12 27) (h : HighTable v c B)
    (hv : v ≤ 7) (hc : ¬3 ∣ c) (hc' : c ≤ 3 ^ 15) (m y : ℕ) (hx : ¬3 ∣ x) :
    ∃ H₀ : ℕ, 2 ^ (m + 192) ∣ H₀ ∧
      H₀ + 3 ^ 26 * y ≡ 2 ^ (m + 192 + 289) * x [MOD 3 ^ 27] ∧
      ∀ w : BWord, w.length = 192 → ones w ≤ v → ∃ u : BWord,
        u.length = 481 ∧ ones u = 26 ∧
        2 ^ m * numerator u + 3 ^ 26 * y ≡ 2 ^ (m + 192 + 289) * x [MOD 3 ^ 27] ∧
        numerator u ≡ 3 ^ (26 - ones w) * numerator w [MOD 2 ^ 192] ∧
        H₀ ≤ 2 ^ m * numerator u + 2 ^ (m + 192) * 3 ^ 27 ∧
        2 ^ m * numerator u ≤ H₀ + 2 ^ (m + 192) * 3 ^ 27 * (B + 1) := by
  obtain ⟨f, hl, hr, hf⟩ := fixed_prefix full m y c hx
  let A := 2 ^ 47 * numerator f + 3 ^ 12 * c
  refine ⟨2 ^ (m + 192) * A, dvd_mul_right _ _, hf, ?_⟩
  intro w hw hk
  obtain ⟨u, hu, hu', he, hd, hlo, hhi⟩ := close h hv hc hc' hl hr hw hk
  refine ⟨u, hu, hu', ?_, hd, ?_, ?_⟩
  · have h₁ := he.mul_left (2 ^ m)
    rw [← mul_assoc, ← pow_add] at h₁
    exact (h₁.add_right _).trans hf
  · simpa only [A, pow_add (2 : ℕ) m 192, mul_add, mul_assoc] using
      Nat.mul_le_mul_left (2 ^ m) hlo
  · simpa only [A, pow_add (2 : ℕ) m 192, mul_add, mul_assoc] using
      Nat.mul_le_mul_left (2 ^ m) hhi

end Upper

theorem upper26_of_fits (h₇ : HighTable 7 1414 5236628) (h₆ : HighTable 6 1016 11195)
    (full : Full 241 12 27) (v m x y : ℕ) (hv : v = 7 ∨ v = 6) (hx : ¬3 ∣ x) :
    ∃ H₀ : ℕ, 2 ^ (m + 192) ∣ H₀ ∧
      H₀ + 3 ^ 26 * y ≡ 2 ^ (m + 192 + 289) * x [MOD 3 ^ 27] ∧
      ∀ w : BWord, w.length = 192 → ones w ≤ v → ∃ u : BWord,
        u.length = 481 ∧ ones u = 26 ∧
        2 ^ m * numerator u + 3 ^ 26 * y ≡ 2 ^ (m + 192 + 289) * x [MOD 3 ^ 27] ∧
        numerator u ≡ 3 ^ (26 - ones w) * numerator w [MOD 2 ^ 192] ∧
        H₀ ≤ 2 ^ m * numerator u + 2 ^ (m + 192) * 3 ^ 27 ∧
        2 ^ m * numerator u ≤ H₀ + 2 ^ (m + 192) * 3 ^ 27 * (if v = 7 then 5236629 else 11196) := by
  rcases hv with rfl | rfl
  · exact Upper.build full h₇ (by decide) (by decide) (by decide) m y hx
  · exact Upper.build full h₆ (by decide) (by decide) (by decide) m y hx

end CollatzLocal.Fold.Header
end
