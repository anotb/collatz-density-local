module

public import Level.Count.Arc.ArcAtlas

/-!
# Deterministic rows and the packed coordinate bounds

The chosen window can delete any set of coefficients. The two parent
bounds suffice to show that the remaining coordinates stay within the
fixed radix throughout every allowed trace.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Trace
open ArcInteger
open Five.Baby (Point origin coord)

def seed : Point := ⟨2^50,0,2^50⟩

def grown (a b z : Point) : Point :=
  let p := Column.child (xy a) (xy b) (xy z)
  Column.asPoint p (Column.length p)

def states (Z : Row) (keep : ℕ → ℕ → Bool) : Row
  | 0,j => if j = 0 then seed else origin
  | t+1,j =>
    if j ≤ t+1 ∧ keep t j then
      grown (if j ≤ t then states Z keep t j else origin)
        (if j = 0 then origin else states Z keep t (j-1)) (Z t (j-1))
    else origin

variable {Z : Row} {keep : ℕ → ℕ → Bool} {t j n : ℕ}

theorem states_start (Z : Row) (keep : ℕ → ℕ → Bool) : states Z keep 0 0 = seed := by
  simp only [states, ↓reduceIte]

theorem states_step (Z : Row) (keep : ℕ → ℕ → Bool) (t j : ℕ) :
    states Z keep (t+1) j =
      if j ≤ t+1 ∧ keep t j then
        grown (left (states Z keep) t j) (right (states Z keep) t j) (Z t (j-1))
      else origin := by rw [states,left,right]

theorem states_valid (Z : Row) (keep : ℕ → ℕ → Bool) (t j : ℕ) :
    Valid (states Z keep t j) := by
  cases t with
  | zero =>
    rw [states]
    split
    · exact (by decide +kernel : Valid seed)
    exact valid_origin
  | succ t =>
    rw [states_step]
    split
    · exact Column.length_valid _
    exact valid_origin

theorem states_formed (Z : Row) (keep : ℕ → ℕ → Bool) (hj : j ≤ t+1) :
    Formed (keep t j) (left (states Z keep) t j) (right (states Z keep) t j)
      (Z t (j-1)) (states Z keep (t+1) j) := by
  rw [states_step, Formed]
  simp only [hj,true_and]
  split <;> rfl

noncomputable def mass (t : ℕ) : ℝ := 2^50 + 2048*t

def Bound (n : ℕ) (Z : Row) : Prop :=
  ∀ t < n, ∀ j ≤ t, ‖value R48 (Z t j)‖ ≤ 1 + 256 / (R48 : ℝ)

theorem grown_bound {a b z : Point} (ha : ‖value 1 a‖ ≤ mass t)
    (hb : ‖value 1 b‖ ≤ mass t) (hz : ‖value R48 z‖ ≤ 1 + 256 / (R48 : ℝ))
    (ht : t < 294) : ‖value 1 (grown a b z)‖ ≤ mass (t+1) := by
  have he : Near R48 a b z (grown a b z) (4*R48) := Column.child_near (xy a) (xy b) (xy z) a.b b.b z.b (Column.length (Column.child (xy a) (xy b) (xy z)))
  have hu := he.bound (by decide : 0 < 1) (by decide)
  have h := norm_le_norm_sub_add (value 1 (grown a b z))
    (value 1 a / 2 + value 1 b * value R48 z / 2)
  rw [norm_sub_rev] at h
  have h₁ := norm_add_le (value 1 a / 2) (value 1 b * value R48 z / 2)
  rw [norm_div,norm_div,norm_mul,Complex.norm_ofNat] at h₁
  have h₂ := h.trans (add_le_add hu h₁)
  refine h₂.trans ?_
  have hm : 0 ≤ mass t := by unfold mass; positivity
  have hx := mul_le_mul hb hz (norm_nonneg _) hm
  have hl : (t:ℝ) < 294 := by exact_mod_cast ht
  norm_num [R48,mass] at hx ha ⊢
  linarith only [ha,hx,hl]

theorem states_bound (hz : Bound n Z) (hn : n ≤ 294) (ht : t ≤ n) (j : ℕ) :
    ‖value 1 (states Z keep t j)‖ ≤ mass t := by
  have ho (u : ℕ) : ‖value 1 origin‖ ≤ mass u := by
    rw [value_origin,norm_zero]
    unfold mass
    positivity
  induction t generalizing j with
  | zero =>
    rw [states]
    split
    · norm_num [value,seed,mass,coord]
    exact ho _
  | succ t ih =>
    rw [states_step]
    split
    · rename_i h
      refine grown_bound ?_ ?_ (hz t ht _ (by omega)) (lt_of_lt_of_le ht hn)
      · rw [left]
        split
        · exact ih (by omega) _
        exact ho _
      rw [right]
      split
      · exact ho _
      exact ih (by omega) _
    exact ho _

theorem box_of_norm {p : Point} {L : ℕ} (h : ‖value 1 p‖ ≤ L) :
    Column.Box L (xy p) := by
  have he : ‖coord p.x p.y‖ ≤ L := by simpa [value] using h
  have hx := (Complex.abs_re_le_norm (coord p.x p.y)).trans he
  have hy := (Complex.abs_im_le_norm (coord p.x p.y)).trans he
  simp [coord] at hx hy
  exact ⟨by change |p.x| ≤ (L : ℤ); exact_mod_cast hx,
    by change |p.y| ≤ (L : ℤ); exact_mod_cast hy⟩

theorem Bound.box (hz : Bound n Z) (ht : t < n) (hj : j ≤ t) :
    Column.Box (2^49) (xy (Z t j)) := by
  apply box_of_norm
  have he := hz t ht j hj
  simp only [value,norm_div,Complex.norm_natCast] at he ⊢
  have hu := (div_le_iff₀ r48_pos).mp he
  norm_num [R48] at hu ⊢
  exact hu.trans (by norm_num)

theorem states_box (hz : Bound n Z) (hn : n ≤ 294) (ht : t ≤ n) (j : ℕ) :
    Column.Box (2^51) (xy (states Z keep t j)) := by
  apply box_of_norm
  refine (states_bound hz hn ht j).trans ?_
  have hx : (t:ℝ) ≤ 294 := by exact_mod_cast ht.trans hn
  norm_num [mass]
  linarith only [hx]

theorem rotation_bound {b h r u i l : ℕ} {neg : Bool}
    (hf : LiftCycle.Fits h neg r b) (hn : n ≤ u+h) : Bound n (rotation i l u neg r) := by
  intro t ht j _
  have he := rotation_close hf (ht.trans_le hn) i l j
  have hu := norm_le_norm_sub_add (value R48 (rotation i l u neg r t j))
    (circle (angle (centre i l) u b t j))
  rw [norm_sub_rev, show ‖circle (angle (centre i l) u b t j)‖ = 1 from
    Complex.norm_exp_I_mul_ofReal _, add_comm] at hu
  exact hu.trans (add_le_add le_rfl he)

def expense (s l n : ℕ) (Z : Row) (keep : ℕ → ℕ → Bool) : ℕ :=
  debit n (states Z keep) (pay l (states Z keep) keep) (weights s)

theorem Branch.of_expense {s i l u h r : ℕ} {neg : Bool} (hn : n ≤ u+h)
    (hn' : n ≤ u+17)
    (hb : 1000 * expense s l n (rotation i l u neg r) keep ≤ discount u * (2^50 * 2^28)) :
    Branch s i l u h neg r := by
  let z := rotation i l u neg r
  let q : Run s u l := {
    n := n
    A := states z keep
    Z := z
    keep := keep
    time := hn'
    start := by rw [states_start]; exact ⟨rfl,rfl⟩
    valid := fun t _ j _ => states_valid _ _ _ _
    step := fun _ _ _ hj => states_formed _ _ hj
    budget := hb
  }
  exact Branch.ofRun q hn (fun _ _ _ _ => rfl)

end CollatzLocal.Narrow.Trace
end
