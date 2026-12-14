module

public import Level.Count.Lift.LiftAdvance
public import Level.Count.Lift.LiftTable
public import Level.Count.Lift.LiftMirror

/-!
# The numerical consequence of local growth

Write X for the new bad deficit, measured in 1/65536 bit units. A growth
bound at a mesh point A gives the two alternatives
`w X ≥ K` and `(w-1) X + A ≥ K`, according to the side of A occupied by X.
Here K is the sum of old deficits with multiplicities plus the growth
at A. The alternatives are stated pointwise for the two digits, by
integer powers. No logarithmic approximation is needed for this deduction.
-/

@[expose] public section
namespace CollatzLocal.Narrow

variable {G : Finset ℕ} {q R C i d : ℕ}

/-- A success density of at least 1/91 in each digit pays 1037 units. -/
theorem deficit_start (h : ∀ i, (i = 1 ∨ i = 2) →
    91 * bad G q R C i ≤ 90 * 3 ^ (q + R - 1)) :
    Deficit G q R C 1037 := by
  have hpow : 90 ^ 65536 * 2 ^ 1037 ≤ 91 ^ 65536 := by decide +kernel
  intro i hi
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 91 ^ 65536)
  let a := bad G q R C i
  let b := 3 ^ (q + R - 1)
  calc
    _ = (91 * a) ^ 65536 * 2 ^ 1037 := by rw [mul_pow, mul_assoc]
    _ ≤ (90 * b) ^ 65536 * 2 ^ 1037 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (h _ hi) _)
    _ = (90 ^ 65536 * 2 ^ 1037) * b ^ 65536 := by rw [mul_pow, mul_right_comm]
    _ ≤ _ := Nat.mul_le_mul_right _ hpow

namespace LiftReplay

/-- A scaled bound on a single digit, with denominator `w`. -/
def Fraction (G : Finset ℕ) (q R C i w K : ℕ) : Prop :=
  ((bad G q R C i) ^ 65536) ^ w * 2 ^ K ≤ ((3 ^ (q + R - 1)) ^ 65536) ^ w

/-- An additive allowance A in the second estimate accounts for points below
the chosen mesh value. The branch may depend on the digit. -/
def Growth (G : Finset ℕ) (q R C w K A : ℕ) : Prop :=
  ∀ i, (i = 1 ∨ i = 2) →
    Fraction G q R C i w K ∨ Fraction G q R C i (w - 1) (K - A)

variable {w K A : ℕ}

theorem Fraction.apply (h : Fraction G q R C i w K)
    (hw : 0 < w) (hk : w * d ≤ K) :
    (bad G q R C i) ^ 65536 * 2 ^ d ≤ (3 ^ (q + R - 1)) ^ 65536 := by
  apply le_of_pow_le_pow_left₀ hw.ne' (Nat.zero_le _)
  rw [mul_pow, ← pow_mul (2 : ℕ) d w, mul_comm d w]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) hk)).trans h

theorem Growth.apply (h : Growth G q R C w K A)
    (hw : 2 ≤ w) (ha : A ≤ d) (hk : w * d ≤ K) :
    Deficit G q R C d := by
  intro i hi
  rcases h i hi with hu | hl
  · exact hu.apply (by omega) hk
  apply hl.apply (by omega)
  have he : (w - 1) * d + d = w * d := by
    rw [← Nat.succ_mul, show (w - 1).succ = w by omega]
  omega

/-- A profile has one common duration and up to four earlier budget indices.
Its short rows include the two corrections. -/
structure Profile where
  wide : ℕ
  width : ℕ
  short : ℕ
  shift : ℕ
  mult : ℕ → ℕ
  lag : ℕ → ℕ

def Profile.total (p : Profile) (v : ℕ → ℕ) : ℕ :=
  p.short * v 0 + p.mult 1 * v 1 + p.mult 2 * v 2 + p.mult 3 * v 3 + p.mult 4 * v 4

def Profile.mass (p : Profile) : ℕ := p.total (fun _ => 1)

def Profile.cost (p : Profile) (C b j : ℕ) : ℕ := C + 107 * (b - p.lag j)

def Profile.nextC (p : Profile) (C b : ℕ) := C + 107 * b + 187 + 294 * p.wide

def Profile.nextR (p : Profile) (R : ℕ) := R + 13 * (1 + p.wide)

/-- Finite numerical data. The interpretation of each shift and each pair of
bounds on the normal mesh belongs to the local expansion estimates. -/
structure Data where
  profiles : ℕ
  profile : ℕ → Profile
  points : ℕ
  lo : ℕ → ℕ
  hi : ℕ → ℕ

def Data.gain (s : Data) (p : Profile) (i : ℕ) : ℕ :=
  s.lo i - s.hi (i - p.shift) - 2

def Previous (G : Finset ℕ) (q R C b : ℕ) (p : Profile) (v : ℕ → ℕ) : Prop :=
  ∀ j, j < 5 → p.lag j ≤ b ∧ Deficit G q R (p.cost C b j) (v j)

/-- Local expansion from failure sets only. It is uniform in previous
deficits and in the absolute clock, and independent of the requested goal. -/
def FailureLaw (s : Data) (G : Finset ℕ) (q : ℕ) : Prop :=
  ∀ a, a < s.profiles → ∀ R C b,
    317 * (q + R) + 6000 ≤ 200 * (s.profile a).width →
    ∀ v, Previous G q R C b (s.profile a) v →
    ∀ i, i < s.points →
      let p := s.profile a
      Growth G q (p.nextR R) (p.nextC C b) p.mass (p.total v + s.gain p i) (s.lo i)

theorem failure_step {s : Data} {a b z : ℕ} {v : ℕ → ℕ}
    (law : FailureLaw s G q) (ha : a < s.profiles)
    (hm : 317 * (q + R) + 6000 ≤ 200 * (s.profile a).width)
    (old : Previous G q R C b (s.profile a) v)
    (hz : z < s.points) (hw : 2 ≤ (s.profile a).mass) (hl : s.lo z ≤ d)
    (hk : (s.profile a).mass * d ≤ (s.profile a).total v + s.gain (s.profile a) z) :
    Deficit G q ((s.profile a).nextR R) ((s.profile a).nextC C b) d :=
  (law a ha R C b hm v old z hz).apply hw hl hk

end LiftReplay
end CollatzLocal.Narrow
end

/-!
# Sparse budget rows

A row stores only the budget indices requested by later rows. Each entry
carries its own exact time. The verifier need not trust row ordering, the
identity of the best move, or any interpolation between recorded entries.
-/

@[expose] public section
namespace CollatzLocal.Narrow.LiftReplay

def bits (a i w : ℕ) : ℕ := (a >>> i) % 2 ^ w

/-- Four low positions are allowed by the abstract law. This schedule uses
at most three. Coordinate zero records the short terms. -/
def unpackProfile (a : ℕ) : Profile where
  wide := a % 2
  width := bits a 1 13
  short := 3 + bits a 14 1
  shift := bits a 15 13
  mult := fun j => if j = 0 then 0 else bits a (14 + 14 * j) 7
  lag := fun j => if j = 0 then 0 else bits a (21 + 14 * j) 7

def unpackData (count profiles points lo hi : ℕ) : Data where
  profiles := count
  profile := fun j => unpackProfile (bits profiles (72 * j) 72)
  points := points
  lo := fun j => bits lo (28 * j) 28
  hi := fun j => bits hi (28 * j) 28

def size (row : ℕ) := row % 4096

def cell (row j : ℕ) : ℕ := if j < size row then bits row (12 + 40 * j) 40 else 0

def pos (e : ℕ) := e % 4096

def value (e : ℕ) := e >>> 12

def odds (k : ℕ) : ℕ := 36 + 13 * k

def clock (base k : ℕ) : ℕ := base + 187 * k

def Entry (G : Finset ℕ) (q base k e : ℕ) : Prop :=
  Deficit G q (odds k) (clock base k + 107 * pos e) (value e)

def Line (G : Finset ℕ) (q base k row : ℕ) : Prop :=
  ∀ j, j < size row → Entry G q base k (cell row j)

variable {G : Finset ℕ} {q base k row e : ℕ}

theorem Line.empty (G : Finset ℕ) (q base k : ℕ) : Line G q base k 0 :=
  fun _ h => (Nat.not_lt_zero _ h).elim

theorem Line.get (h : Line G q base k row) (j : ℕ) : Entry G q base k (cell row j) := by
  by_cases hj : j < size row
  · exact h j hj
  unfold cell
  rw [ite_eq_right hj]
  exact Deficit.zero G q (odds k) (clock base k + 107 * pos 0)

theorem Entry.mono {k' e' : ℕ} (h : Entry G q base k e) (hq : 0 < q)
    (hk : k ≤ k') (hb : pos e ≤ pos e') (hd : value e' ≤ value e) :
    Entry G q base k' e' := by
  unfold Entry at h ⊢
  exact Deficit.inherit h hq (by unfold odds; omega)
    (by unfold clock odds; omega) hd

/-- A record chooses one of the two previous rows, and one index for each
nonempty group of equal duration within the selected row. -/
def which (w : ℕ) := bits w 3 12

def sample (w : ℕ) := bits w 15 15

def ref (w j : ℕ) := if j < 4 then bits w (30 + 12 * j) 12 else bits w 30 12

def earlier (t near far : ℕ) := if t = 0 then near else far

def old (row w j : ℕ) := cell row (ref w j)

def atCost (p : Profile) (row w b j : ℕ) : Prop :=
  pos (old row w j) + p.lag j ≤ b

instance (p : Profile) (row w b j : ℕ) : Decidable (atCost p row w b j) := by
  unfold atCost
  infer_instance

def Fits (p : Profile) (row w b : ℕ) : Prop :=
  atCost p row w b 0 ∧ atCost p row w b 1 ∧ atCost p row w b 2 ∧
    atCost p row w b 3 ∧ atCost p row w b 4

instance (p : Profile) (row w b : ℕ) : Decidable (Fits p row w b) := by
  unfold Fits
  infer_instance

def oldValue (row w j : ℕ) := value (old row w j)

theorem Line.previous {p : Profile} {w b : ℕ}
    (h : Line G q base k row) (hq : 0 < q) (hf : Fits p row w b) :
    Previous G q (odds k) (clock base k) b p (oldValue row w) := by
  intro j hj
  have ht : atCost p row w b j := by
    obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := hf
    interval_cases j <;> assumption
  unfold atCost at ht
  have he : Entry G q base k (old row w j) := h.get _
  refine ⟨by omega, Deficit.mono he hq ?_ le_rfl⟩
  unfold Profile.cost
  omega

/-- The only additional physical estimate for success growth is stated for
one low time. It uses the prior success bound V and has no requested output
deficit as a parameter. -/
def SuccessLaw (s : Data) (G : Finset ℕ) (q : ℕ) : Prop :=
  ∀ a, a < s.profiles → ∀ R C b,
    let p := s.profile a
    317 * (q + R) + 6000 ≤ 200 * p.width →
    p.mult 2 + p.mult 3 + p.mult 4 = 0 →
    p.lag 1 ≤ b → ∀ V, V ≤ 20 * 65536 →
    Success G q R (p.cost C b 1) V →
    ∀ i, i < s.points → s.hi i + 1 < V →
      Boost G q (p.nextR R) (p.nextC C b) p.mass (s.gain p i) V

/-- A success-growth record contains three mesh indices and two dyadic cuts.
The cuts prove the complementary inequalities at both ends. -/
def reflectTest (s : Data) (p : Profile) (v : ℕ → ℕ) (d a : ℕ) : Bool :=
  let i := bits a 0 13
  let h := bits a 13 13
  let l := bits a 26 13
  let V := s.hi (6144 - i)
  decide (p.mult 2 + p.mult 3 + p.mult 4 = 0 ∧ s.hi i ≤ v 1 ∧
    Above (2 ^ 24) (bits a 39 25) (s.hi i) V ∧ V ≤ 20 * 65536 ∧
    h < s.points ∧ s.hi h + 1 < V ∧ V * p.mass ≤ s.lo l * p.mass + s.gain p h ∧
    Below (2 ^ 24) (bits a 64 25) (s.lo l) (s.lo (6144 - l)) ∧ d ≤ s.lo (6144 - l))

variable {s : Data} {R C b a d w : ℕ} {v : ℕ → ℕ}

theorem reflect_step (law : SuccessLaw s G q) (ha : a < s.profiles)
    (hm : 317 * (q + R) + 6000 ≤ 200 * (s.profile a).width)
    (hv : Previous G q R C b (s.profile a) v) (hw : 2 ≤ (s.profile a).mass)
    (h : reflectTest s (s.profile a) v d w = true) :
    Deficit G q ((s.profile a).nextR R) ((s.profile a).nextC C b) d := by
  simp only [reflectTest, decide_eq_true_eq] at h
  obtain ⟨hmul, hprev, hhi, hV, hmesh, hlo, hnum, hcut, hgoal⟩ := h
  obtain ⟨hl, hv'⟩ := hv 1 (by decide)
  have hpre := hhi.swap (by positivity) (hv'.weaken hprev)
  have hg := law a ha R C b hm hmul hl _ hV hpre _ hmesh hlo
  exact (hcut.swap (by positivity) (hg.apply (by omega) hnum)).weaken hgoal

end CollatzLocal.Narrow.LiftReplay
end

/-!
# Induction on a pair of budget tables

Moves either spend an earlier row, transfer a coarse entry to a fine
entry, use the header, or use a local expansion. A separate Boolean test
recomputes the numerical conditions from the selected predecessor records.
-/

@[expose] public section
namespace CollatzLocal.Narrow.LiftReplay

structure Chart where
  data : Data
  turns : ℕ
  base : ℕ
  seed : ℕ

def Chart.reflect (s : Chart) (j : ℕ) := bits s.turns (96 * j) 96

def mixedTest (s : Chart) (q k near far e w : ℕ) : Bool :=
  let p := s.data.profile (which w)
  let prev := earlier p.wide near far
  let b := pos e - p.wide
  let v := oldValue prev w
  let i := sample w
  decide (which w < s.data.profiles ∧ p.wide ≤ 1 ∧ 1 + p.wide ≤ k ∧ p.wide ≤ pos e ∧
    317 * (q + odds (k - (1 + p.wide))) + 6000 ≤ 200 * p.width ∧
    2 ≤ p.mass ∧ Fits p prev w b) &&
  if w % 8 = 0 then
    decide (i < s.data.points ∧ s.data.lo i ≤ value e ∧
      p.mass * value e ≤ p.total v + s.data.gain p i)
  else reflectTest s.data p v (value e) (s.reflect i)

/-- Index 0 uses failure growth, index 1 uses success growth. Indices 2 and
3 are inheritance from the last two rows, 4 is the change of precision, and
the remaining indices require a sufficient header bound. -/
def checkEntry (s : Chart) (q k near far lower e w : ℕ) : Bool :=
  if w % 8 < 2 then mixedTest s q k near far e w
  else if w % 8 < 4 then
    let a := old (earlier (w % 8 - 2) near far) w 0
    decide (pos a ≤ pos e ∧ value e ≤ value a)
  else if w % 8 = 4 then
    let a := old lower w 0
    decide (q = 2400 ∧ pos a ≤ pos e ∧ value e ≤ liftValue (value a))
  else decide (q = 600 ∧ 1 ≤ k ∧ value e ≤ s.seed)

def allLt (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => p n && allLt p n

private theorem allLt_spec {p : ℕ → Bool} {i n : ℕ} (h : allLt p n = true)
    (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allLt, Bool.and_eq_true] at h
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | hlt
    · exact h.1
    exact ih h.2 hlt

/-- Two small loops keep the depth of recursion independent of row length. -/
def checkLine (s : Chart) (q k near far lower row proof : ℕ) : Bool :=
  allLt (fun t => allLt (fun r =>
    let j := 64 * t + r
    decide (size row ≤ j) ||
      checkEntry s q k near far lower (cell row j) (bits proof (80 * j) 80)) 64)
    (size row / 64 + 1)

variable {s : Chart} {G F : Finset ℕ} {q k near far lower row proof e w : ℕ}

private theorem previous_line {t : ℕ} (ht : t ≤ 1)
    (hn : Line G q s.base (k - 1) near) (hf : Line G q s.base (k - 2) far) :
    Line G q s.base (k - (1 + t)) (earlier t near far) := by
  interval_cases t
  · exact hn
  exact hf

private theorem exact_clock (p : Profile) {base k b : ℕ}
    (hk : 1 + p.wide ≤ k) (hb : p.wide ≤ b) :
    p.nextR (odds (k - (1 + p.wide))) = odds k ∧
    p.nextC (clock base (k - (1 + p.wide))) (b - p.wide) = clock base k + 107 * b := by
  unfold Profile.nextR Profile.nextC odds clock
  omega

structure Laws (s : Chart) (G : Finset ℕ) (q : ℕ) : Prop where
  failure : FailureLaw s.data G q
  success : SuccessLaw s.data G q

theorem mixed_step (hq : 0 < q) (law : Laws s G q)
    (hn : Line G q s.base (k - 1) near) (hf : Line G q s.base (k - 2) far)
    (h : mixedTest s q k near far e w = true) : Entry G q s.base k e := by
  simp only [mixedTest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨ha, ht, hk, hb, hm, hw, hfits⟩, htst⟩ := h
  have hv := (previous_line (s := s) ht hn hf).previous hq hfits
  obtain ⟨hr, hc⟩ := exact_clock (base := s.base) _ hk hb
  unfold Entry
  rw [← hr, ← hc]
  split at htst
  · simp only [decide_eq_true_eq] at htst
    exact failure_step law.failure ha hm hv htst.1 hw htst.2.1 htst.2.2
  exact reflect_step law.success ha hm hv hw htst

/-- The two tables use the same clock offsets, step increments, and odd costs. -/
structure Inputs (s : Chart) (G F : Finset ℕ) : Prop where
  start : Deficit G 600 49 (s.base + 187) s.seed
  loss : LiftLoss G F 600 1800 512
  coarse : Laws s G 600
  fine : Laws s F 2400

def targets (G F : Finset ℕ) (q : ℕ) := if q = 600 then G else F

abbrev Reached (s : Chart) (G F : Finset ℕ) (q k row : ℕ) :=
  Line (targets G F q) q s.base k row

theorem checked_entry (input : Inputs s G F) (hq : q = 600 ∨ q = 2400)
    (hn : Reached s G F q (k - 1) near) (hf : Reached s G F q (k - 2) far)
    (hl : Reached s G F 600 k lower)
    (h : checkEntry s q k near far lower e w = true) :
    Entry (targets G F q) q s.base k e := by
  unfold checkEntry at h
  split at h
  · have law : Laws s (targets G F q) q := by
      rcases hq with rfl | rfl
      · exact input.coarse
      exact input.fine
    exact mixed_step (by omega) law hn hf h
  split at h
  · simp only [decide_eq_true_eq] at h
    have hp := previous_line (s := s) (t := w % 8 - 2) (by omega) hn hf
    exact (hp.get (ref w 0)).mono (by omega) (by omega) h.1 h.2
  split at h
  · simp only [decide_eq_true_eq] at h
    obtain ⟨rfl, hb, hd⟩ := h
    have ha : Entry G 600 s.base k (old lower w 0) := hl.get _
    exact Deficit.lift600 ha input.loss (Nat.add_le_add_left (Nat.mul_le_mul_left 107 hb) _) hd
  simp only [decide_eq_true_eq] at h
  obtain ⟨rfl, hk, hd⟩ := h
  exact input.start.inherit (by decide) (by unfold odds; omega) (by unfold odds clock; omega) hd

theorem checked_line (input : Inputs s G F) (hq : q = 600 ∨ q = 2400)
    (hn : Reached s G F q (k - 1) near) (hf : Reached s G F q (k - 2) far)
    (hl : Reached s G F 600 k lower)
    (h : checkLine s q k near far lower row proof = true) :
    Reached s G F q k row := by
  intro j hj
  unfold checkLine at h
  have hp := allLt_spec h (show j / 64 < size row / 64 + 1 by omega)
  have hc := allLt_spec hp (show j % 64 < 64 by omega)
  have htest : (decide (size row ≤ j) ||
      checkEntry s q k near far lower (cell row j) (bits proof (80 * j) 80)) = true := by
    simpa only [Nat.div_add_mod] using hc
  rcases Bool.or_eq_true_iff.mp htest with hbad | hpass
  · exact (not_le.mpr hj (of_decide_eq_true hbad)).elim
  exact checked_entry input hq hn hf hl hpass

theorem finished {j B D : ℕ} (h : Reached s G F 2400 k row)
    (hb : pos (cell row j) ≤ B) (hd : D ≤ value (cell row j)) :
    Deficit F 2400 (odds k) (clock s.base k + 107 * B) D :=
  Deficit.mono (h.get _) (by decide) (Nat.add_le_add_left (Nat.mul_le_mul_left 107 hb) _) hd

end CollatzLocal.Narrow.LiftReplay
end
