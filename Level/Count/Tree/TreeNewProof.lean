module

public import Level.Count.Tree.TreeNewLanes

/-! A packet covers all upper digits for its low index. -/

@[expose] public section
namespace CollatzLocal.Narrow.NewPack

open CollatzLocal.Batch CollatzLocal.Narrow.Pack

variable {n r k a b h t j m : ℕ} {p f : ℕ → ℕ}

def Repeats (m : ℕ) (f : ℕ → ℕ) : Prop := ∀ i, f (i % m) = f i

theorem Repeats.affine (hf : Repeats m f) (a b z : ℕ) :
    f (a * (z % m) + b) = f (a * z + b) := by
  rw [← hf (a * (z % m) + b), ← hf (a * z + b)]
  exact congrArg f (((Nat.mod_modEq z m).mul_left a).add_right b)

theorem Repeats.layered (hf : Repeats m f) (t : ℕ) (s : Bool) :
    Repeats m (layer f t s) := by
  induction t generalizing s with
  | zero =>
    intro i
    simp only [layer,hf.affine]
  | succ t ih =>
    intro i
    cases s
    · simp only [layer,step,Bool.false_eq_true,ite_false]
      have a := (ih true).affine 4 0 i
      have b := hf.affine 4 0 i
      simp only [Nat.add_zero] at a b
      rw [a,b]
    · simp only [layer,step,ite_true,(ih false).affine,hf.affine]

private theorem from_rows (hn : 6 ≤ n) (hr : 2 ≤ r)
    (hf : ∀ i, f i ≤ 134217727) (hp : Repeats (r*n) f)
    (he : ∀ h < r, p h = vec n (fun j => f (h + r * j))) :
    ∀ i, value n r p i = f i := by
  have h₀ : 0 < r := by omega
  have h₁ : 0 < n := by omega
  suffices small : ∀ i < r*n, value n r p i = f i by
    intro z
    rw [← value_mod n r p z,← hp z]
    exact small _ (Nat.mod_lt _ (Nat.mul_pos h₀ h₁))
  intro z hz
  have hj : z / r < n := (Nat.div_lt_iff_lt_mul h₀).mpr (by rwa [mul_comm])
  have ht : Fits n (fun j => f (z % r + r * j)) :=
    fun j _ => (hf _).trans_lt (by decide)
  rw [value,he _ (Nat.mod_lt _ h₀),Nat.mod_eq_of_lt hj,clean_digit hj,
    digit_vec ht hj,Nat.mod_add_div]
  rw [show (134217727 : ℕ) = 2 ^ 27 - 1 by decide]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow (by have := hf z; omega)

private theorem read_again (hn : 6 ≤ n) (hr : 2 ≤ r) (hk : n ≤ 2 ^ k)
    (ha : 2 ≤ a) (ha' : a ≤ 12) (hb : b ≤ 10) (p : ℕ → ℕ) :
    ∀ i, value n r (fun h => pick n r k p h a b) i = value n r p (a * i + b) := by
  let f := value n r p
  have hp : Repeats (r*n) f := value_mod n r p
  exact from_rows (f := fun i => f (a*i+b)) hn hr
    (fun _ => value_le (by omega) _ _ _) (hp.affine a b)
    (fun _ hh => read_pick hn hk hh ha ha' hb p)

theorem run_ok (hn : 6 ≤ n) (hr : 2 ≤ r) (hk : n ≤ 2 ^ k)
    (p : ℕ → ℕ) (t : ℕ) (side : Bool) :
    (∀ h < r, run n r k p t side h =
      vec n (fun j => layer (value n r p) t side (h + r*j))) ∧
    ∀ i, value n r (run n r k p t side) i = layer (value n r p) t side i := by
  have hu : ∀ z, value n r p z ≤ 134217727 := value_le (by omega) r p
  have hp : Repeats (r*n) (value n r p) := value_mod n r p
  induction t generalizing side with
  | zero =>
    have rows (h : ℕ) (hh : h < r) : run n r k p 0 side h =
        vec n (fun j => layer (value n r p) 0 side (h + r*j)) := by
      cases side <;> simp only [run,layer,Bool.false_eq_true,ite_true,ite_false]
      · exact read_pick hn hk hh (by decide) (by decide) (by decide) p
      · exact read_pick hn hk hh (by decide) (by decide) (by decide) p
    exact ⟨rows,from_rows hn hr (layer_bound hu _ _) (hp.layered _ _) rows⟩
  | succ t ih =>
    have rows (h : ℕ) (hh : h < r) : run n r k p (t+1) side h =
        vec n (fun j => layer (value n r p) (t+1) side (h + r*j)) := by
      have sel (a b : ℕ) (ha : 2 ≤ a) (ha' : a ≤ 12) (hb : b ≤ 10) (g : ℕ → ℕ) :=
        read_pick hn hk hh ha ha' hb g
      have lo (i : ℕ) := layer_bound hu t false i
      have hi (i : ℕ) := layer_bound hu t true i
      cases side
      · simp only [run,layer,step,Bool.false_eq_true,ite_false,
          sel 4 0 (by decide) (by decide) (by decide), (ih true).2, Nat.add_zero,vec_mul]
        apply turn_eq
        · exact fun _ _ => hi _
        · intro i _
          have := hu (4 * (h + r * i))
          unfold extra
          omega
      · have twice4 (i : ℕ) : 4*(4*i+3)+2 = 16*i+14 := by omega
        simp only [run,layer,step,ite_true,
          sel 4 3 (by decide) (by decide) (by decide),
          sel 2 1 (by decide) (by decide) (by decide),
          read_again hn hr hk (a := 4) (b := 2) (by decide) (by decide) (by decide),
          (ih false).2,twice4]
        rw [packed_shrink (fun _ _ => lo _), vec_mul]
        apply turn_eq
        · exact fun _ _ => shrink_bound (lo _)
        · intro i _
          exact Nat.mul_le_mul_left short (hu _)
    exact ⟨rows,from_rows hn hr (layer_bound hu _ _) (hp.layered _ _) rows⟩

theorem good_row (hn : 6 ≤ n) (hr : 2 ≤ r) (hk : n ≤ 2 ^ k) (hh : h < r)
    (hcheck : check n r k 4 p h = true) (hj : j < n) :
    good (value n r p) (h + r*j) := by
  have sel (a b : ℕ) (ha : 2 ≤ a) (ha' : a ≤ 12) (hb : b ≤ 10) :=
    read_pick hn hk hh ha ha' hb p
  simp only [check,Bool.and_eq_true,and_assoc,
    sel 3 0 (by decide) (by decide) (by decide),
    sel 3 1 (by decide) (by decide) (by decide),
    sel 3 2 (by decide) (by decide) (by decide),
    sel 12 6 (by decide) (by decide) (by decide),
    (run_ok hn hr hk p 4 false).1 h hh, (run_ok hn hr hk p 4 true).1 h hh,
    vec_mul] at hcheck
  obtain ⟨x,y,z⟩ := hcheck
  have hu : ∀ z, value n r p z ≤ 134217727 := value_le (by omega) r p
  have h₁ : 134217727 < high := by decide
  refine ⟨compare_ok (fun i _ => (hu _).trans_lt h₁)
    (fun i _ => (layer_bound hu 4 false _).trans_lt h₁) x j hj,
    compare_ok (fun i _ => (hu _).trans_lt h₁)
    (fun i _ => (layer_bound hu 4 true _).trans_lt h₁) y j hj,
    compare_ok ?_ ?_ z j hj⟩
  · intro i _
    exact (Nat.mul_le_mul_left 268435456 (hu _)).trans_lt (by decide)
  · intro i _
    exact (Nat.mul_le_mul_left main (hu _)).trans_lt (by decide)

theorem checked_table (hn : 6 ≤ n) (hk : n ≤ 2 ^ k) (hr : 2 ≤ r)
    (htip : 134217727 ≤ 61 * digit (clean n (p 1)) 0)
    (hall : ∀ h < r, check n r k 4 p h = true) : NewTree.PrincipalTable := by
  have hn' : 0 < n := by omega
  have hr' : 0 < r := by omega
  have hp : Repeats (r*n) (value n r p) := value_mod n r p
  apply Table.principal (u := value n r p)
  refine ⟨value_le hn' r p,?_,?_⟩
  · rw [value,Nat.mod_eq_of_lt (by omega : 1 < r),
      Nat.div_eq_of_lt (by omega : 1 < r),Nat.zero_mod]
    exact htip
  have small (i : ℕ) (hi : i < r*n) : good (value n r p) i := by
    have hh := Nat.mod_lt i hr'
    have hj : i / r < n := (Nat.div_lt_iff_lt_mul hr').mpr (by rwa [mul_comm])
    have hw := good_row hn hr hk hh (hall _ hh) hj
    rwa [Nat.mod_add_div] at hw
  intro h
  have hs := small _ (Nat.mod_lt h (Nat.mul_pos hr' hn'))
  rw [good,hp.affine 3 0,hp.affine 3 2,hp.affine 3 1,hp.affine 12 6,
    hp.layered 4 false,hp.layered 4 true] at hs
  exact hs

end CollatzLocal.Narrow.NewPack
end
