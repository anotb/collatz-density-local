module

public import Level.Descent.Landings.EventualMean

/-!
# Natural density on every fixed arithmetic progression

Assume the label is unchanged by the shortcut for all sufficiently
large inputs. Every positive common difference and every nonnegative
offset have the same limiting proportion as the full sequence.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Filter Topology Finset Descent CollatzPosDens.Level.FixedTime

namespace TailDensity

variable {F : ℕ → Prop} {M : ℕ} {p : ℝ}

private theorem translated (F : ℕ → Prop) (u r : ℕ) :
    Sublinear (fun n => progression F u r n - progression F u (r % u) n) := by
  let q := r / u
  let f := fun i => lamp F (u * i + r % u)
  refine Sublinear.bounded (B := q) fun n => ?_
  have eq : progression F u r n = ∑ i ∈ range n, f (q + i) := by
    refine sum_congr rfl fun i _ => ?_
    have h : u * i + r = u * (q + i) + r % u := by
      rw [Nat.mul_add]
      have hq : r % u + u * q = r := Nat.mod_add_div r u
      omega
    exact congrArg (lamp F) h
  have bound (j : ℕ) :
      0 ≤ ∑ i ∈ range q, f (j + i) ∧ ∑ i ∈ range q, f (j + i) ≤ q := by
    refine ⟨sum_nonneg (fun _ _ => (lamp_mem ..).1), ?_⟩
    refine (sum_le_sum (s := range q) (g := fun _ => (1:ℝ))
      (fun i _ => (lamp_mem F (u * (j + i) + r % u)).2)).trans_eq ?_
    simp
  have h0 : 0 ≤ ∑ i ∈ range q, f i ∧ ∑ i ∈ range q, f i ≤ q := by simpa using bound 0
  have he := (sum_range_add f q n).symm
  rw [Nat.add_comm q n, sum_range_add] at he
  rw [eq]
  change |(∑ i ∈ range n, f (q + i)) - ∑ i ∈ range n, f i| ≤ (q:ℝ)
  rw [abs_le]
  constructor <;> linarith only [he, h0.1, h0.2, (bound n).1, (bound n).2]

theorem progression_limit (hf : After M F) (ht : Tendsto (average F) atTop (𝓝 p))
    (u r : ℕ) (hu : 0 < u) :
    Tendsto (fun n : ℕ => progression F u r n / n) atTop (𝓝 p) := by
  have err : Sublinear fun n => (u:ℝ) * progression F u r n - tally F (u * n) := by
    refine (((translated F u r).const_mul u).add (lanes hf (Nat.mod_lt r hu))).congr
      fun _ => ?_
    ring
  have hm : Tendsto (fun n => u * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hu) tendsto_id
  have h := (err.ratio.div_const (u:ℝ)).add (ht.comp hm)
  rw [zero_div, zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp only [Function.comp_apply, average, Nat.cast_mul]
  field_simp
  <;> ring

end TailDensity

theorem eventual_density {F : ℕ → Prop}
    (hf : ∀ᶠ x : ℕ in atTop, F (tmap x) ↔ F x) :
    ∃ p : ℝ, Tendsto (average F) atTop (𝓝 p) ∧
      ∀ u r : ℕ, 0 < u → Tendsto (fun n : ℕ => progression F u r n / n) atTop (𝓝 p) := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp hf
  have hd : TailDensity.After M F := hM
  obtain ⟨p,hp⟩ := TailDensity.mean hd
  exact ⟨p, hp, TailDensity.progression_limit hd hp⟩

open Classical in
theorem cutoff_density {F : ℕ → Prop} {M : ℕ}
    (hf : ∀ x : ℕ, M ≤ x → (F (tmap x) ↔ F x)) :
    ∃ p : ℝ,
      Tendsto (fun n : ℕ => ((#{x ∈ range n | F x}) : ℝ) / n) atTop (𝓝 p) ∧
      ∀ u r : ℕ, 0 < u →
        Tendsto (fun n : ℕ => ((#{i ∈ range n | F (u*i+r)}) : ℝ) / n) atTop (𝓝 p) := by
  obtain ⟨p,hp,hu⟩ := eventual_density (F := F) (eventually_atTop.mpr ⟨M,hf⟩)
  refine ⟨p, hp.congr' (Eventually.of_forall fun n => ?_), fun u r h => ?_⟩
  · simp only [average, tally, lamp, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  · refine (hu u r h).congr' (Eventually.of_forall fun n => ?_)
    simp only [progression, lamp, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

end CollatzLocal.Narrow
end
