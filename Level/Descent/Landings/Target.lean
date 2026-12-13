module

public import Level.Descent.Landings.Landing

/-!
# Which points can occur at first entry?

Once an odd step has occurred, no later value is divisible by three.
The last step into [1,B] from outside it is a halving. These two
constraints explain the entire support of first entry in density.
-/

@[expose] public section
namespace CollatzLocal.Ceiling
open CollatzPosDens CollatzPosDens.Level.FixedTime Descent Finset Filter Topology

variable {B b n M x N : ℕ}

def AtSite (B b n : ℕ) : Prop := ∃ t, FirstAt B b n t

theorem site_step (hb : b ≤ B) (h : B < n) : AtSite B b (collatz n) ↔ AtSite B b n :=
  ⟨fun ⟨t,ht⟩ => ⟨t+1,ht.prepend h⟩, by
    rintro ⟨_|t,ht⟩
    · exact (h.not_ge ((show n = b from ht.1).le.trans hb)).elim
    refine ⟨t, ?_, fun j hj => ?_⟩
    · have he := ht.1
      rwa [Function.iterate_succ_apply] at he
    · simpa only [Function.iterate_succ_apply] using ht.2 (j + 1) (Nat.succ_lt_succ hj)⟩

theorem site_stable (hb : b ≤ B) (x : ℕ) (hx : B + 1 ≤ x) :
    AtSite B b (tmap x) ↔ AtSite B b x := by
  by_cases he : x % 2 = 0
  · rw [show tmap x = collatz x by simp [collatz,tmap,he]]
    exact site_step hb hx
  rw [← two_steps he, site_step hb (show B < collatz x by rw [collatz, ite_eq_right he]; omega)]
  exact site_step hb hx

theorem odd_stays_unit (hn : Odd n) (i : ℕ) : ¬ 3 ∣ collatz^[i+1] n := by
  induction i with
  | zero =>
    change ¬ 3 ∣ collatz n
    rw [collatz_of_odd hn]
    omega
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    generalize collatz^[i + 1] n = z at *
    rw [collatz]
    split <;> omega

theorem site_possible (hn : Odd n) (hx : B < n) (hb : b ≤ B) (h : AtSite B b n) :
    B < 2 * b ∧ ¬ 3 ∣ b := by
  obtain ⟨_|i, ht, hg⟩ := h
  · change n = b at ht
    omega
  have hu := odd_stays_unit hn i
  rw [ht] at hu
  have hw := hg i (Nat.lt_succ_self i)
  rw [Function.iterate_succ_apply', collatz] at ht
  split at ht <;> omega

open Classical in
theorem site_mass (hb : b ≤ B) (hB : B < 2 * b) (hu : ¬ 3 ∣ b)
    (hn : 2 ^ (4269617743 : ℕ) * (22 * b) ≤ N) :
    N ≤ 2 ^ (3746232315 : ℕ) * (22 * b) * #{x ∈ range N | AtSite B b x} := by
  obtain ⟨A,ha,hc⟩ := fast_landing hb hB hu hn
  apply hc.trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro y hy
  obtain ⟨_,hu',_,t,ht,_⟩ := ha y hy
  exact mem_filter.mpr ⟨mem_range.mpr hu',t,ht⟩

def Joins (M x n : ℕ) : Prop :=
  (∀ i : ℕ, M ≤ collatz^[i] n) ∧
    ∃ i j : ℕ, collatz^[i] n = collatz^[j] x

theorem joins_step (hx : M ≤ n) : Joins M x (collatz n) ↔ Joins M x n := by
  constructor
  · rintro ⟨h,i,j,hij⟩
    refine ⟨?_,i+1,j,by rwa [Function.iterate_succ_apply]⟩
    rintro (_|k)
    · exact hx
    rw [Function.iterate_succ_apply]
    exact h k
  · rintro ⟨h,i,j,hij⟩
    refine ⟨fun k => by rw [← Function.iterate_succ_apply]; exact h _, i,j+1,?_⟩
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply',
      Function.iterate_succ_apply' collatz j, hij]

theorem joins_stable (M x n : ℕ) (h : M ≤ n) :
    Joins M x (tmap n) ↔ Joins M x n := by
  by_cases he : n % 2 = 0
  · rw [show tmap n = collatz n by simp [collatz,tmap,he]]
    exact joins_step h
  rw [← two_steps he, joins_step (show M ≤ collatz n by rw [collatz, ite_eq_right he]; omega)]
  exact joins_step h

open Classical in
theorem join_mass (hx : 0 < x) (hs : ∀ j : ℕ, M ≤ collatz^[j] x)
    (hn : 2 ^ (4269617743 : ℕ) * rim x ≤ N) :
    N ≤ 2 ^ (3746232315 : ℕ) * rim x * #{n ∈ range N | Joins M x n} := by
  obtain ⟨b, hl, hu, ⟨j,hj⟩, hc⟩ := common_point hx hs
  apply (hc N ((Nat.mul_le_mul_left _ hu).trans hn)).trans
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ hu)
  apply card_le_card
  intro y hy
  obtain ⟨hy', _, _, hmin, ⟨i, _, hit⟩, _⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hy', (fun k => hl.trans (hmin k)), i, j, hit.trans hj.symm⟩

end CollatzLocal.Ceiling
end
