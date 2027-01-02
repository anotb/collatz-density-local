module
public import FanPlaneArm
public import FanPlaneZip

/-! Integer tests for a positive affine bound in 729 lanes. -/
@[expose] public section
namespace CollatzLocal.TritCube.Path.Fan.Plane
open Batch PredictJet Frugal _root_.CollatzLocal.TritCube.Path.Fan.Vector
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 150000


def allLe (a b : ℕ) := flags 729 b a == repeatOnes 729

theorem allLe_spec {f g : ℕ → ℕ} (hf : ∀ j<729, f j < high)
    (hg : ∀ j<729, g j < high) (h : allLe (vec 729 f) (vec 729 g)) :
    ∀ j<729, f j ≤ g j := by
  intro j hj
  rw [allLe,beq_iff_eq,flags_eq hg hf,ones] at h
  have fit : Fits 729 (fun i => if f i ≤ g i then 1 else 0) := by
    intro i _
    dsimp only
    split <;> decide
  have he := congrArg (fun x => Batch.digit x j) h
  rw [digit_vec fit hj,digit_vec (const_fits (by decide : 1<base)) hj] at he
  split at he <;> omega

def affine (q : Coeff) (u v w : ℕ) := q.a + q.b*v + q.c*w ≤ q.d + q.e*u

def left (q : Coeff) (x y : ℕ) :=
  q.a * repeatOnes 729 + q.b * x + q.c * y

def rightSide (q : Coeff) (z : ℕ) :=
  q.d * repeatOnes 729 + q.e * z

theorem compare_affine {q : Coeff} {u v w : ℕ → ℕ} (hq : q.ok)
    (hu : ∀ i<729, u i < 2147483648) (hv : ∀ i<729, v i < 2147483648)
    (hw : ∀ i<729, w i < 2147483648)
    (h : allLe (left q (vec 729 v) (vec 729 w)) (rightSide q (vec 729 u))) :
    ∀ i<729, affine q (u i) (v i) (w i) := by
  rw [left,rightSide,copies,copies,vec_mul,vec_mul,vec_mul,vec_sum,vec_sum,vec_sum] at h
  rcases hq with ⟨ha,hb,hc,hd,he⟩
  refine allLe_spec ?_ ?_ h
  · intro i hi
    exact (Nat.add_le_add (Nat.add_le_add ha.le (Nat.mul_le_mul hb.le (hv i hi).le))
      (Nat.mul_le_mul hc.le (hw i hi).le)).trans_lt (by decide)
  · intro i hi
    exact (Nat.add_le_add hd.le (Nat.mul_le_mul he.le (hu i hi).le)).trans_lt (by decide)

theorem zip_row (get : ℕ → ℕ) (r : ℕ) :
    zip (row get r) = vec 729 (here get r) := by
  rw [zip_eq,layout,row_eq]
  refine vec_congr fun i _ => ?_
  rw [digit_vec (fun j _ => (cell_lt get r j).trans (by decide))
    (Nat.mod_lt _ (by decide : 0<729))]
  rfl

def checkRow (d : Depth) (get : ℕ → ℕ) (q : Coeff) (lo hi r : ℕ) : Bool :=
  if r%3=0 then true else
    decide q.ok && allLe (lo*repeatOnes 729) (row get r) &&
      allLe (row get r) (hi*repeatOnes 729) &&
      allLe (left q (skip d get r) (arm d get r))
        (rightSide q (zip (row get r)))

theorem checkRow_spec {d : Depth} {get : ℕ → ℕ} {q : Coeff}
    {lo hi r : ℕ} (hl : lo<high) (hh : hi<high)
    (hr : r<pitch d) (hs : r%3≠0) (h : checkRow d get q lo hi r) :
    (∀ j<729, lo ≤ cell get r j ∧ cell get r j ≤ hi) ∧
    ∀ j<729, affine q (here get r j) (skipAt d get r j) (armAt d get r j) := by
  rw [checkRow,ite_eq_right hs,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,zip_row,skip_eq d get r hr,arm_eq d get r hr,row_eq,
    copies,copies] at h
  have hp (j : ℕ) (_ : j<729) : cell get r j < high :=
    (cell_lt get r j).trans (by decide)
  refine ⟨fun j hj => ⟨allLe_spec (fun _ _ => hl) hp h.1.1.2 j hj,
    allLe_spec hp (fun _ _ => hh) h.1.2 j hj⟩,?_⟩
  exact compare_affine h.1.1.1 (fun _ _ => cell_lt ..) (fun _ _ => cell_lt ..)
    (fun _ _ => liftAt_lt ..) h.2

def scan (d : Depth) (get : ℕ → ℕ) (table : ℕ → Coeff) (lo hi : ℕ) : ℕ → Bool
  | 0 => true
  | r+1 => checkRow d get (table (r%729)) lo hi r && scan d get table lo hi r

def check (d : Depth) (get : ℕ → ℕ) (table : ℕ → Coeff) (lo hi : ℕ) : Bool :=
  decide (lo<high ∧ hi<high) && scan d get table lo hi (pitch d)

theorem scan_spec {d : Depth} {get : ℕ → ℕ} {table : ℕ → Coeff}
    {lo hi n : ℕ} (h : scan d get table lo hi n) (r : ℕ) (hr : r<n) :
    checkRow d get (table (r%729)) lo hi r := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan,Bool.and_eq_true] at h
    by_cases he : r=n
    · exact he.symm ▸ h.1
    · exact ih h.2 (by omega)

/-- All natural unit addresses, including every possible incoming sequence
of higher digits after an integral divided step. -/
theorem certified {d : Depth} {get : ℕ → ℕ} {table : ℕ → Coeff} {lo hi : ℕ}
    (h : check d get table lo hi) (x : ℕ) (hx : x%3≠0) :
    let f := value d get
    let q := table (x%729)
    lo ≤ f x ∧ f x ≤ hi ∧
      q.a + q.b*f (2*x) + q.c*f ((2*x-1)/3) ≤ q.d + q.e*f x := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq] at h
  have hr : x%pitch d<pitch d := Nat.mod_lt _ (by cases d <;> decide)
  have hs : x%pitch d%3≠0 := by
    rw [Nat.mod_mod_of_dvd _ (by cases d <;> decide)]
    exact hx
  have hc := scan_spec h.2 (x%pitch d) hr
  rw [Nat.mod_mod_of_dvd _ (show 729 ∣ pitch d by cases d <;> decide)] at hc
  obtain ⟨bounds,step⟩ := checkRow_spec h.1.1 h.1.2 hr hs hc
  have hb := bounds (x/pitch d%729) (Nat.mod_lt _ (by decide))
  have hh := step _ (idx_lt d x)
  rw [affine,here_eq,skipAt_eq] at hh
  exact ⟨hb.1,hb.2,(Nat.add_le_add_left (Nat.mul_le_mul_left _
    (armAt_bound d get x hx)) _).trans hh⟩

#print axioms compare_affine
#print axioms certified
end CollatzLocal.TritCube.Path.Fan.Plane
end
