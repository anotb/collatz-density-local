module
public import Init

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Graph

def width (k : Nat) := (317 * (1610+13*(k-1)) + 199) / 200 + 30
def limit : Nat := 1117
def scale : Nat := 65536

structure Band where
  h : Nat
  f : Nat
  g : Nat

structure Packet extends Band where
  r : Nat
  v : Nat
  c : Nat
  p : Nat

inductive Shape where
  | high (h i j c : Nat)
  | low (h f r n v c : Nat)
  | mobile (packets : List Packet)

def Shape.bands : Shape → List Band
  | .high h _ _ _ => [⟨h,0,1024⟩]
  | .low h f _ _ _ _ => [⟨h,f,1024⟩]
  | .mobile packets => packets.map Packet.toBand

structure Term where
  wt : Nat
  shape : Shape

def Band.hits (s : Band) (m i : Nat) : Prop := m-s.h ≤ i ∧ i < m-s.f
instance (s : Band) (m i : Nat) : Decidable (s.hits m i) :=
  inferInstanceAs (Decidable (m-s.h ≤ i ∧ i < m-s.f))
def Band.point (s : Band) (m i : Nat) := if s.hits m i then s.g else 0
def Band.piece (s : Band) (a b : Nat) :=
  if b ≤ s.h ∧ s.f ≤ a then s.g else 0
def Term.point (s : Term) (m i : Nat) :=
  s.wt * (s.shape.bands.map (fun w => w.point m i)).sum
def Term.piece (s : Term) (a b : Nat) :=
  s.wt * (s.shape.bands.map (fun w => w.piece a b)).sum

structure Plan where
  rows : List Term
  mass : Nat
  cuts : List Nat

def Plan.point (s : Plan) (m i : Nat) :=
  (s.rows.map (fun w => w.point m i)).sum
def Plan.piece (s : Plan) (a b : Nat) :=
  (s.rows.map (fun w => w.piece a b)).sum
def Plan.tile (s : Plan) (m : Nat) : Nat → List Nat → Bool
  | a, [] => decide (a = m)
  | a, b :: t => decide (a < b) && decide (s.mass ≤ s.piece a b) && s.tile m b t
def Plan.covers (s : Plan) (m : Nat) : Bool :=
  decide (0 < s.mass) && s.tile m 0 s.cuts

theorem Band.piece_le (s : Band) {m a b i : Nat} (xi : m-b ≤ i) (ix : i < m-a) :
    s.piece a b ≤ s.point m i := by
  unfold piece point
  split
  · have : s.hits m i := by unfold hits; omega
    simp [this]
  · exact Nat.zero_le _

theorem sum_nat_map {α : Type} (t : List α) {f g : α → Nat}
    (h : ∀ x, f x ≤ g x) : (t.map f).sum ≤ (t.map g).sum := by
  induction t with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x) ih

theorem Plan.tile_min {s : Plan} {m i a : Nat} {t : List Nat}
    (ok : s.tile m a t = true) (hi : i < m-a) : s.mass ≤ s.point m i := by
  induction t generalizing a with
  | nil =>
    simp only [tile, decide_eq_true_eq] at ok
    omega
  | cons b t ih =>
    simp only [tile, Bool.and_eq_true, decide_eq_true_eq] at ok
    by_cases hi' : i < m-b
    · exact ih ok.2 hi'
    apply Nat.le_trans ok.1.2
    apply sum_nat_map
    intro row
    apply Nat.mul_le_mul_left
    exact sum_nat_map _ (fun v => Band.piece_le v (Nat.le_of_not_lt hi') hi)

theorem Plan.minimum {s : Plan} {m i : Nat}
    (ok : s.covers m = true) (hi : i < m) : s.mass ≤ s.point m i := by
  simp only [covers, Bool.and_eq_true] at ok
  exact tile_min ok.2 hi

#print axioms Plan.minimum

end CollatzLocal.Narrow.DensityRoute.Port.Graph
end


