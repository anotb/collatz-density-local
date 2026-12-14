module

public import Level.Count.Header.HeaderBase
public import Level.Count.Lift.Lift

/-!
# From distinct numerators to successful classes

Only a count in each of the two first digits is required. There is
no hypothesis on counts conditional on the first R trits.
-/

@[expose] public section
namespace CollatzLocal.Fold.Header
open Finset CollatzPosDens.Level.FixedTime CollatzLocal.Narrow

def Support (D R p n : ℕ) : Prop :=
  ∀ i, i = 1 ∨ i = 2 → ∃ B : Finset ℕ, n ≤ B.card ∧
    ∀ b ∈ B, b < 3 ^ (R + p) ∧ b % 3 = i ∧ Realizes D R (R + p) b

variable {D R p q n i H : ℕ} {G : Finset ℕ}

private theorem class_exists (hp : 0 < p) (hi : i = 1 ∨ i = 2)
    (he : H ≡ 2 ^ D * i [MOD 3]) :
    ∃ x < 3 ^ (p - 1), H ≡ 2 ^ D * (i + 3 * x) [MOD 3 ^ p] := by
  have hunit : ¬3 ∣ H := by
    rw [he.dvd_iff (dvd_refl 3)]
    exact fun h => (Nat.prime_three.dvd_mul.mp h).elim
      (fun h' => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h'))
      (fun h' => by rcases hi with rfl | rfl <;> omega)
  obtain ⟨e, _, hm⟩ := cycle (p - 1) D hunit
  rw [Nat.sub_add_cancel hp] at hm
  let t := (2 ^ e) % 3 ^ p
  have ht : 2 ^ D * t ≡ H [MOD 3 ^ p] := ((Nat.mod_modEq _ _).mul_left _).trans hm
  have ht3 : t ≡ i [MOD 3] := Nat.ModEq.cancel_left_of_coprime
    ((show Nat.Coprime 3 2 by decide).pow_right D) ((ht.of_dvd (dvd_pow_self _ hp.ne')).trans he)
  have ha : t % 3 = i := (show t % 3 = i % 3 from ht3).trans (Nat.mod_eq_of_lt (by omega : i < 3))
  have hb : t < 3 ^ (p - 1) * 3 := by
    rw [← pow_succ, Nat.sub_add_cancel hp]
    exact Nat.mod_lt _ (by positivity)
  refine ⟨t / 3, (Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).mpr hb, ?_⟩
  rw [show i + 3 * (t / 3) = t from by rw [← ha, Nat.mod_add_div]]
  exact ht.symm

private theorem common_suffix {b c u v : ℕ} (hpq : p ≤ q)
    (hb : b < 3 ^ (R + p)) (hc : c < 3 ^ (R + p))
    (hm : u ≡ v [MOD 3 ^ p])
    {A A' : ℕ} (ha : A ≡ b [MOD 3 ^ (R + p)]) (ha' : A' ≡ c [MOD 3 ^ (R + p)])
    (he : A + 3 ^ R * u ≡ A' + 3 ^ R * v [MOD 3 ^ (q + R)]) :
    b = c := by
  have hm' : 3 ^ R * u ≡ 3 ^ R * v [MOD 3 ^ (R + p)] := by
    rw [pow_add]
    exact hm.mul_left' _
  have he' := he.of_dvd (pow_dvd_pow 3 (by omega : R + p ≤ q + R))
  exact (ha.symm.trans ((Nat.ModEq.add_right_cancel hm' he').trans ha')).eq_of_lt_of_lt hb hc

theorem good_count (hR : 0 < R) (hpq : p ≤ q) (hs : Support D R p n)
    (hG : ∀ y ∈ G, y < 3 ^ q)
    (hcompat : ∀ y ∈ G, ∀ z ∈ G, y ≡ z [MOD 3 ^ p]) (hi : i = 1 ∨ i = 2) :
    bad G q R D i + n * G.card ≤ 3 ^ (q + R - 1) := by
  classical
  let j := 2 ^ D * i % 3
  have hj : j = 1 ∨ j = 2 := by
    have hunit : ¬3 ∣ 2 ^ D * i := by
      intro h
      apply (Nat.prime_three.dvd_mul.mp h).elim
      · exact fun h' => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h')
      · intro h'
        rcases hi with rfl | rfl <;> omega
    have hz : j ≠ 0 := fun h => hunit (Nat.dvd_of_mod_eq_zero h)
    have hb : j < 3 := Nat.mod_lt _ (by decide)
    omega
  obtain ⟨B, hB, hmem⟩ := hs j hj
  choose! w hw hr he using fun b hb => (hmem b hb).2.2
  have hx (a : ℕ × ℕ) (ha : a ∈ B ×ˢ G) :
      ∃ x < 3 ^ (q + R - 1),
        numerator (w a.1) + 3 ^ R * a.2 ≡ 2 ^ D * (i + 3 * x) [MOD 3 ^ (q + R)] := by
    have h := (mem_product.mp ha).1
    apply class_exists (by omega) hi
    have hb : a.1 ≡ 2 ^ D * i [MOD 3] := (hmem _ h).2.1
    have hd : 3 ∣ 3 ^ R * a.2 := dvd_mul_of_dvd_left (dvd_pow_self _ hR.ne') _
    exact (Nat.add_modEq_left_iff.mpr hd).trans
      (((he _ h).of_dvd (dvd_pow_self _ (by omega : R+p ≠ 0))).trans hb)
  choose! X hX hY using hx
  let U := (range (3 ^ (q + R - 1))).filter fun x => Routed G q R D (i + 3 * x)
  have count : (B ×ˢ G).card ≤ U.card := by
    apply card_le_card_of_injOn X
    · intro a ha
      obtain ⟨hb, hg⟩ := mem_product.mp ha
      exact mem_filter.mpr ⟨mem_range.mpr (hX _ ha),
        w a.1, hw _ hb, hr _ hb, a.2, hg, hG _ hg, hY _ ha⟩
    intro a ha b hb hx'
    obtain ⟨ha₁, ha₂⟩ := mem_product.mp ha
    obtain ⟨hb₁, hb₂⟩ := mem_product.mp hb
    have hy := hY _ ha
    rw [hx'] at hy
    have eq := hy.trans (hY _ hb).symm
    have hfst := common_suffix hpq (hmem _ ha₁).1 (hmem _ hb₁).1
      (hcompat _ ha₂ _ hb₂) (he _ ha₁) (he _ hb₁) eq
    rw [hfst, Nat.add_comm q R, pow_add] at eq
    have hlast := Nat.ModEq.mul_left_cancel' (by positivity : 3 ^ R ≠ 0)
      (Nat.ModEq.add_left_cancel' _ eq)
    exact Prod.ext hfst (hlast.eq_of_lt_of_lt (hG _ ha₂) (hG _ hb₂))
  rw [card_product] at count
  have hsize : U.card + bad G q R D i = 3 ^ (q + R - 1) := by
    unfold U bad
    rw [card_filter_add_card_filter_not, card_range]
  rw [Nat.add_comm]
  exact (Nat.add_le_add_right ((Nat.mul_le_mul_right _ hB).trans count) _).trans_eq hsize

theorem native_count (hR : 0 < R) (hs : Support D R 41 n)
    (hG : ∀ y ∈ G, y < 3 ^ 600 ∧ y % 3 ^ 41 = 23967703934892055739) (hi : i = 1 ∨ i = 2) :
    bad G 600 R D i + n * G.card ≤ 3 ^ (600 + R - 1) := by
  apply good_count hR (by decide : 41 ≤ 600) hs (fun y hy => (hG _ hy).1) _ hi
  exact fun _ hy _ hz => (hG _ hy).2.trans (hG _ hz).2.symm

theorem native_bound {a b c : ℕ} (hR : 0 < R) (hs : Support D R 41 n)
    (hG : ∀ y ∈ G, y < 3 ^ 600 ∧ y % 3 ^ 41 = 23967703934892055739)
    (hg : 138 * 3 ^ 559 ≤ 10000 * G.card)
    (hn : a * 3 ^ (R + 40) ≤ b * n) (hc : b * 10000 ≤ c * (a * 138))
    (hi : i = 1 ∨ i = 2) (ha : 0 < a) :
    c * bad G 600 R D i ≤ (c - 1) * 3 ^ (600 + R - 1) := by
  have hp := Nat.mul_le_mul hn hg
  have hm : (a * 138) * 3 ^ (600 + R - 1) ≤ b * 10000 * (n * G.card) := by
    rw [show 600 + R - 1 = R + 40 + 559 by omega, pow_add]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hp
  have hm' : 3 ^ (600 + R - 1) ≤ c * (n * G.card) := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < a * 138)
    exact hm.trans ((Nat.mul_le_mul_right _ hc).trans_eq (by ring))
  have hs' := Nat.mul_le_mul_left c (native_count hR hs hG hi)
  rw [mul_add] at hs'
  have hc' : 0 < c := by
    by_contra! h
    rw [show c = 0 by omega, zero_mul] at hm'
    exact (by positivity : 0 < 3 ^ (600 + R - 1)).not_ge hm'
  have heq : (c - 1) * 3 ^ (600 + R - 1) + 3 ^ (600 + R - 1) = c * 3 ^ (600 + R - 1) := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hc']
  omega

/-- Forty percent of numerator residues in each digit suffice at the
shorter arithmetic threshold. -/
def FortyNine : Prop :=
  ∃ n, Support 9000 49 41 n ∧ 2 * 3 ^ 89 ≤ 5 * n

theorem first49 (hs : FortyNine)
    (hg : 138 * 3 ^ 559 ≤ 10000 * G.card)
    (hG : ∀ y ∈ G, y < 3 ^ 600 ∧ y % 3 ^ 41 = 23967703934892055739) :
    ∀ i, (i = 1 ∨ i = 2) → 182 * bad G 600 49 9000 i ≤ 181 * 3 ^ 648 := by
  obtain ⟨n, hn, he⟩ := hs
  intro i hi
  have hb := native_bound (c := 182) (a := 2) (b := 5) (by decide)
    hn hG hg he (by decide) hi (by decide)
  rw [show 600 + 49 - 1 = 648 by decide, show 182 - 1 = 181 by decide] at hb
  exact hb

def ThirtySix : Prop :=
  ∃ n, Support 11715 36 41 n ∧ 8856 * 3 ^ 76 ≤ 10000 * n

theorem first36 (hs : ThirtySix)
    (hg : 138 * 3 ^ 559 ≤ 10000 * G.card)
    (hG : ∀ y ∈ G, y < 3 ^ 600 ∧ y % 3 ^ 41 = 23967703934892055739) :
    ∀ i, (i = 1 ∨ i = 2) → 91 * bad G 600 36 11715 i ≤ 90 * 3 ^ 635 := by
  obtain ⟨n, hn, he⟩ := hs
  intro i hi
  have hb := native_bound (c := 91) (a := 8856) (b := 10000) (by decide)
    hn hG hg he (by decide) hi (by decide)
  rw [show 600 + 36 - 1 = 635 by decide, show 91 - 1 = 90 by decide] at hb
  exact hb

end CollatzLocal.Fold.Header
end
