module
public import D37CurvatureLiteMachine
public import D37ClipLiteScale
public import Level.Five.GateNarrowProfileRectangles

/-! Displacements within a block. Carries at an arbitrary cut are
permutations on each high cube, even when its completed header depends
on the low history. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Bellman

open Gauss Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def Along (P : ℕ → Prop) (t n H x y : ℕ) :=
  ∃ K, P K ∧ H + 2^t*y ≡ K + 2^t*x [MOD 2^(t+n)]

variable {P : ℕ → Prop} {t n m H K i j d x y : ℕ} {a : ℝ}

theorem displaced (h : j ≡ i+d [MOD 2^n]) :
    H+2^t*j ≡ (H+2^t*d)+2^t*i [MOD 2^(t+n)] := by
  rw [pow_add,add_assoc,add_comm (2^t*d),← mul_add]
  exact (h.mul_left' _).add_left _

theorem rotate (H t n m i x a : ℕ) :
    H+2^t*pack n (i,(x+a)%2^m) ≡
    (H+2^t*i+2^(t+n)*a)+2^(t+n)*x [MOD 2^(t+(n+m))] := by
  rw [← add_assoc t n m,pow_add (2:ℕ) (t+n) m]
  have e := ((Nat.mod_modEq (x+a) (2^m)).mul_left' (2^(t+n))).add_left (H+2^t*i)
  rw [show H+2^t*pack n (i,(x+a)%2^m) =
    H+2^t*i+2^(t+n)*((x+a)%2^m) by simp only [pack,pow_add]; ring]
  rw [show H+2^t*i+2^(t+n)*a+2^(t+n)*x =
    H+2^t*i+2^(t+n)*(x+a) by ring]
  exact e

theorem join (low : H+2^t*j ≡ K+2^t*i [MOD 2^(t+n)])
    (hi : Expands (shift a) (range (2^m)) (Along P (t+n) m K)) :
    Expands (shift a) (range (2^m))
      (fun x y => Along P t (n+m) H (pack n (i,x)) (pack n (j,y))) := by
  let u := (H+2^t*j)/2^(t+n)
  let v := (K+2^t*i)/2^(t+n)
  have carry : H+2^t*j+2^(t+n)*v = K+2^t*i+2^(t+n)*u := by
    have h₁ : (H+2^t*j)%2^(t+n) + 2^(t+n)*u = H+2^t*j := Nat.mod_add_div _ _
    have h₂ : (K+2^t*i)%2^(t+n) + 2^(t+n)*v = K+2^t*i := Nat.mod_add_div _ _
    unfold Nat.ModEq at low
    rw [low] at h₁
    omega
  apply hi.transport _ _ (Clip.rotate_bij m u) (Clip.rotate_bij m v)
  rintro p _ r _ ⟨q,hq,e⟩
  refine ⟨q,hq,(rotate H t n m j r v).trans (Nat.ModEq.trans ?_ (rotate q t n m i p u).symm)⟩
  rw [carry,←add_assoc t n m]
  have g := e.add_right (2^t*i+2^(t+n)*u)
  rwa [show K+2^t*i+2^(t+n)*u+2^(t+n)*r =
           K+2^(t+n)*r+(2^t*i+2^(t+n)*u) by ring,
       show q+2^t*i+2^(t+n)*u+2^(t+n)*p =
           q+2^(t+n)*p+(2^t*i+2^(t+n)*u) by ring]

theorem full {R : ℕ → ℕ → Prop}
    (h : ∀ i < 2^m, ∀ j < 2^m, R i j) :
    Expands (shift a) (range (2^m)) R := by
  intro U hu V hv hUV
  rcases U.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
  · simp
    positivity
  have eq : V = range (2^m) :=
    Subset.antisymm hv (fun j hj => hUV i hi j hj (h i (mem_range.mp (hu hi)) j (mem_range.mp hj)))
  have hp : (0:ℝ) < (range (2^m)).card := by rw [card_range]; positivity
  rw [eq, div_self hp.ne']
  exact (shift_mem a ⟨by positivity,(div_le_one hp).mpr (Nat.cast_le.mpr (card_le_card hu))⟩).2

theorem idle (h : P H) : Expands (shift 0) (range (2^m)) (Along P t m H) := by
  intro U hu V _ huv
  have hs : U ⊆ V := fun i hi => huv i hi i (hu hi) ⟨H,h,rfl⟩
  rw [zero_shift]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) (by positivity)

theorem opposite {u v : ℕ} (hu : u < 13) (hv : v < 13) (e : u%2 ≠ v%2) :
    3^(12-u)%4 ≠ 3^(12-v)%4 := by
  have form (k : ℕ) : 3^k%4 = if k%2 = 0 then 1 else 3 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ,Nat.mul_mod,ih]
      split_ifs <;> omega
  rw [form,form]
  split_ifs <;> omega

theorem odd3 (k : ℕ) : Odd (3^k : ℕ) := (show Odd (3:ℕ) from ⟨1,rfl⟩).pow

variable {M : Live} {b : Part} {bs : List Part} {s : ℕ} {out : ℕ → Prop}

def Exit (M : Live) (b : Part) (bs : List Part) (out : ℕ → Prop) (K : ℕ) :=
  ∃ z, out z ∧ M (b::bs) b.e z K

theorem Epoch.exit {f : Frame} (h : Epoch f out s n) : out s := by
  cases h with
  | stop h => exact h
  | mono h => exact h
  | pair h => exact h

theorem Machine.wait (h : Machine M) (hs : M (b::bs) t s H) (endAt : t+n ≤ b.e) :
    M (b::bs) (t+n) s H := by
  induction n with
  | zero => exact hs
  | succ n ih => exact h.quiet (t:=t+n) (ih (by omega)) (by omega)

theorem short (mach : Machine M) (hs : M (b::bs) t s H)
    (endAt : t+1=b.e) (ho : out s)
    (hi : i < b.f.n) (hu : used s i < b.f.v) (hn : out (bump s i)) :
    Expands (shift a) (range (2^1)) (Along (Exit M b bs out) t 1 H) := by
  apply full
  intro x hx y hy
  by_cases e : y=x
  · subst y
    exact ⟨H,⟨s,ho,endAt ▸ (mach.quiet hs (by omega))⟩,rfl⟩
  refine ⟨_,⟨_,hn,?_⟩,displaced (d:=3^(12-used s i)) ?_⟩
  · rw [←endAt]
    exact mach.mark hs (by omega) hi hu
  obtain ⟨q,hq⟩ := odd3 (12-used s i)
  unfold Nat.ModEq
  rw [hq]
  omega

theorem one_mark (mach : Machine M) (hs : M (b::bs) t s H)
    (hi : i < b.f.n) (hu : used s i < b.f.v) (ht : t+2 ≤ b.e) :
    M (b::bs) (t+2) (bump s i) (H+2^t*3^(12-used s i)) :=
  mach.quiet (mach.mark hs (by omega) hi hu) (by omega)

theorem late_mark (mach : Machine M) (hs : M (b::bs) t s H)
    (hi : i < b.f.n) (hu : used s i < b.f.v) (ht : t+2 ≤ b.e) :
    M (b::bs) (t+2) (bump s i) (H+2^t*(2*3^(12-used s i))) := by
  rw [←mul_assoc (2^t),←pow_succ]
  exact mach.mark (mach.quiet hs (by omega)) (by omega) hi hu

#print axioms join
#print axioms Machine.wait
#print axioms short
#print axioms late_mark
end CollatzLocal.Narrow.DensityRoute.Port.Bellman
end
end
