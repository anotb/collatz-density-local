module

public import Level.Count.Selection.ProfileReserve
public import Level.Count.Selection.ProfilePrice
public import Level.Count.Selection.ProfileNested
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Paying for prefix directions and the final suffix

The price of coordinate k is its shift times the scale at its width.
A common quadratic bound on these shifts pays for every prefix through
Cauchy-Schwarz. The last inequality in an angular plan also pays for
the suffix, which has its own reserve test.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Gauss

open Finset LiftReplay

variable {x : ℕ → ℕ} {w : ℕ → ℝ} {g i j : ℕ} {c b v : ℝ}

private theorem cut_mono (hx : ∀ i, 1 ≤ i → i ≤ g → x (i - 1) ≤ x i)
    (hi : i ≤ j) (hj : j ≤ g) : x i ≤ x j := by
  induction j with
  | zero => simp [Nat.eq_zero_of_le_zero hi]
  | succ j ih =>
    rcases hi.eq_or_lt with rfl|hi
    · exact le_rfl
    exact (ih (by omega) (by omega)).trans (hx (j + 1) (by omega) hj)

theorem sigma_prefix (hx0 : x 0 = 0)
    (hx : ∀ i, 1 ≤ i → i ≤ g → x (i - 1) ≤ x i) (hxg : x g ≤ 9000)
    (hc : 0 ≤ c) (hw0 : ∀ i, 1 ≤ i → i ≤ g → 0 ≤ w i)
    (hw : (∑ k ∈ range g, w (k + 1) ^ 2) ≤ c ^ 2) (hi : i ≤ g) :
    (∑ k ∈ range i, 1000 * w (k + 1) * sigma (x (k + 1) - x k)) ≤
      500 * c * Real.sqrt (↑(x i + 23 * i) : ℝ) := by
  refine le_trans ?_ (cauchy_prefix hx0 hx hc hw hi)
  apply sum_le_sum
  intro k hk
  have hk' : k + 1 ≤ g := (mem_range.mp hk).trans_le hi
  have hxk := (cut_mono hx hk' le_rfl).trans hxg
  exact sigma_single (hw0 _ (by omega) hk') ((Nat.sub_le _ _).trans hxk)

noncomputable def windowPrice (x : ℕ → ℕ) (w : ℕ → ℝ) (i : ℕ) :=
  1000 * (w i * sigma (x i - x (i - 1)))

variable {a : Layout} {p : Profile}

theorem Fits.price_bound (h : Gauss.Fits p j a) (hr : Regular p)
    (hc : 0 ≤ c) (hw0 : ∀ i, 1 ≤ i → i ≤ a.groups → 0 ≤ w i)
    (hw : (∑ k ∈ range a.groups, w (k + 1) ^ 2) ≤ c ^ 2) (hi : i ≤ a.groups) :
    (∑ k ∈ range i, windowPrice a.x w (k + 1)) ≤
      500 * c * Real.sqrt (↑(a.x i + 23 * i) : ℝ) := by
  have hxg : a.x a.groups ≤ 9000 := by have := h.finish; have := hr.small; omega
  simpa only [windowPrice,Nat.add_sub_cancel,mul_assoc] using
    sigma_prefix h.start (fun _ hn hm => (h.group _ hn hm).1.le) hxg hc hw0 hw hi

theorem Plain.prices (ha : Plain p a c) (h : Gauss.Fits p j a) (hr : Regular p)
    (hc : 0 ≤ c) (hw0 : ∀ i, 1 ≤ i → i ≤ a.groups → 0 ≤ w i)
    (hw : (∑ k ∈ range a.groups, w (k + 1) ^ 2) ≤ c ^ 2)
    (hi : 1 ≤ i) (hi' : i ≤ a.groups) :
    (∑ k ∈ range i, windowPrice a.x w (k + 1)) + (↑(1414 * (i - 1) : ℕ) : ℝ) ≤
      (prefixTotal (fun k => radius (a.keep k) (ordinary p)) i : ℝ) :=
  le_trans (add_le_add (h.price_bound hr hc hw0 hw hi') le_rfl) (ha.2 i hi hi')

theorem Angled.prices (ha : Angled p a c) (h : Gauss.Fits p j a) (hr : Regular p)
    (hb : 0 ≤ b) (hv : 0 ≤ v) (hbv : b ^ 2 + v ^ 2 ≤ c ^ 2) :
    ∃ late : ℕ → ℕ,
      a.ordered late ∧ 1000 * (v * sigma a.suffix) ≤ (a.reserve p late : ℝ) ∧
      ∀ w : ℕ → ℝ, (∀ i, 1 ≤ i → i ≤ a.groups → 0 ≤ w i) →
        (∑ k ∈ range a.groups, w (k + 1) ^ 2) ≤ b ^ 2 →
        ∀ i, 1 ≤ i → i ≤ a.groups →
        (∑ k ∈ range i, windowPrice a.x w (k + 1)) +
          (if i = a.groups then 1000 * (v * sigma a.suffix) else 0) +
          (↑(1414 * i : ℕ) : ℝ) ≤ (a.budget p late i : ℝ) := by
  obtain ⟨late,ho,hs,hp⟩ := ha.2 b v hb hv hbv
  have hlim : a.suffix ≤ 9000 := by have := h.finish; have := hr.small; omega
  have hy := sigma_single hv hlim
  rw [mul_assoc] at hy
  refine ⟨late,ho,hy.trans hs,?_⟩
  intro w hw0 hw i hi hi'
  refine le_trans (add_le_add (add_le_add (h.price_bound hr hb hw0 hw hi') ?_) le_rfl)
    (hp i hi hi')
  split
  · exact hy
  exact le_rfl

theorem nested_suffix {x : ℕ → ℕ} {g n : ℕ} {c : ℝ} {R : ℕ → ℕ → Prop}
    (hx0 : x 0 = 0) (hx : ∀ i, 1 ≤ i → i ≤ g → x (i - 1) ≤ x i) (hc : 0 ≤ c)
    (h : ∀ b v : ℝ, 0 ≤ b → 0 ≤ v → b ^ 2 + v ^ 2 ≤ c ^ 2 →
      ∀ w : ℕ → ℝ, (∀ i, 1 ≤ i → i ≤ g → 0 ≤ w i) →
        (∑ i ∈ range g, w (i + 1) ^ 2) ≤ b ^ 2 →
        Nested x w g (fun a d => Expands (shift v) (range (2 ^ n))
          (fun s t => R (pack (x g) (a,s)) (pack (x g) (d,t))))) :
    Expands (shift c) (range (2 ^ (x g + n))) R := by
  have hs : (range (2 ^ x g)).Nonempty := ⟨0,mem_range.mpr (by positivity)⟩
  have ht : (range (2 ^ n)).Nonempty := ⟨0,mem_range.mpr (by positivity)⟩
  suffices he : Expands (shift c) (range (2 ^ x g) ×ˢ range (2 ^ n))
      (fun p q => R (pack (x g) p) (pack (x g) q)) by
    exact he.transport _ _ (pack_bij (x g) n) (pack_bij (x g) n) (fun _ _ _ _ h' => h')
  apply Disk.product hs ht hc
  intro b v hb hv hbv
  let H (a d s t : ℕ) := R (pack (x g) (a,s)) (pack (x g) (d,t))
  let L (a d : ℕ) := Expands (shift v) (range (2 ^ n)) (H a d)
  exact ⟨L,H,nested_disk hx0 hx hb (h b v hb hv hbv),fun _ _ _ _ h' => h',
    fun _ _ _ _ _ _ _ _ _ h' => h'⟩

end CollatzLocal.Narrow.Gauss
end
