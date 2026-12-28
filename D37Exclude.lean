module
public import DensityCarry
public import D37ExcludeScan

/-!
# Excluding a return through step 227

A return carries at most four odd inputs. Peel off at most two of the last
ones, each costing one ternary digit, and retain one or two initial ones.
The remaining shift is tested in a coordinate where multiplication by two
adds one. The two root cases, with no odd inputs or no peeled inputs, are
included.
-/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port
open Gap _root_.CollatzLocal.Five CollatzPosDens.Level.FixedTime
namespace Exclude

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/-! ## Turning a doubling into a translation -/

theorem cubing_pow (x n : ℕ) : cubing x n ≡ x^(2 * 3^n) [MOD N] := by
  induction n with
  | zero =>
    rw [cubing, pow_zero, mul_one, pow_two]
    exact Nat.mod_modEq _ _
  | succ n ih =>
    rw [cubing, pow_succ 3 n, ← mul_assoc, pow_mul, pow_succ _ 2, pow_two]
    exact (Nat.mod_modEq _ _).trans ((ih.mul ih).mul ih)

theorem T_lt (x : ℕ) : T x < N := by
  unfold T
  rw [cubing]
  exact Nat.mod_lt _ (by decide)

theorem T_congr {x y : ℕ} (h : x ≡ y [MOD N]) : T x = T y :=
  ((cubing_pow x 11).trans ((h.pow _).trans (cubing_pow y 11).symm)).eq_of_lt_of_lt
    (T_lt x) (T_lt y)

theorem T_double {x y : ℕ} (h : x ≡ 2*y [MOD N]) :
    T x ≡ T 2 * T y [MOD N] := by
  refine (cubing_pow x 11).trans ((h.pow _).trans ?_)
  rw [mul_pow]
  exact ((cubing_pow 2 11).mul (cubing_pow y 11)).symm

def a : ℕ := 10462403086
def b : ℕ := 5560149958426927
def c : ℕ := 75375465014
def k : ℕ := Q*(R-1)

/-- Polynomial identity modulo 3^23 for the affine transition of the quotient
by 3^12. All three coefficients are checked explicitly. -/
theorem f_step (u : ℕ) : f (a + b*u) ≡ f u + 1 [MOD R] := by
  have hc : f a ≡ 1 [MOD R] := by unfold Nat.ModEq; decide +kernel
  have hl : c * (2*b + 2*k*a*b) ≡ c*2 [MOD R] := by unfold Nat.ModEq; decide +kernel
  have hq : c * (k*b*b) ≡ c*k [MOD R] := by unfold Nat.ModEq; decide +kernel
  have he (t : ℕ) : f t = c * (2*t + k*t*t) := rfl
  rw [show f (a+b*u) = c * (2*b + 2*k*a*b) * u + c * (k*b*b) * (u*u) + f a by
        rw [he, he]; ring,
      show f u = c*2*u + c*k*(u*u) by rw [he]; ring]
  exact ((hl.mul_right u).add (hq.mul_right (u*u))).add hc

theorem f_congr {u v : ℕ} (h : u ≡ v [MOD R]) : f u ≡ f v [MOD R] :=
  ((h.mul_left 2).add ((h.mul_left (Q*(R-1))).mul h)).mul_left _

theorem T_split {x : ℕ} (h : T x % Q = 1) : T x = 1 + Q * (T x / Q) := by
  simpa only [h] using (Nat.mod_add_div (T x) Q).symm

theorem F_step {x y : ℕ} (h : x ≡ 2*y [MOD N]) (hx : T x % Q = 1) :
    T y % Q = 1 ∧ F x ≡ F y + 1 [MOD R] := by
  have hm := T_double h
  have hq : T x ≡ T y [MOD Q] := calc
    T x ≡ T 2 * T y [MOD Q] := hm.of_dvd (by decide)
    _ ≡ 1 * T y [MOD Q] := (show T 2 ≡ 1 [MOD Q] by unfold Nat.ModEq; decide +kernel).mul_right _
    _ = T y := one_mul _
  have hy : T y % Q = 1 := Eq.trans hq.symm hx
  refine ⟨hy, ?_⟩
  have hz : 1 + Q*(T x / Q) ≡ 1 + Q*(a + b*(T y / Q)) [MOD Q*R] := by
    rw [← T_split hx]
    change T x ≡ 1 + Q*(a + b*(T y / Q)) [MOD N]
    refine hm.trans ?_
    conv_lhs => rw [show T 2 = 1 + Q*a by decide +kernel, T_split hy]
    rw [show b = 1 + Q*a by decide]
    apply congrArg (· % N)
    ring
  have hv := Nat.ModEq.mul_left_cancel' (by decide : Q ≠ 0) (hz.add_left_cancel' 1)
  exact (Nat.mod_modEq _ _).trans (((f_congr hv).trans (f_step _)).trans
    ((Nat.mod_modEq _ _).symm.add_right 1))

theorem F_shift {x y d : ℕ} (h : x ≡ 2^d*y [MOD N]) (hx : T x % Q = 1) :
    F x ≡ F y + d [MOD R] := by
  induction d generalizing x with
  | zero =>
    rw [pow_zero, one_mul] at h
    unfold F
    rw [T_congr h, add_zero]
  | succ d ih =>
    rw [pow_succ', mul_assoc] at h
    obtain ⟨hz,hf⟩ := F_step h hx
    rw [← add_assoc]
    exact hf.trans ((ih Nat.ModEq.rfl hz).add_right 1)

/-- A backward interval of length 227 intersects at most two of the bins. -/
theorem separate {x y d : ℕ} (hx : forwardOK x = true) (hy : backOK y = true)
    (hd : d ≤ 227) (h : x ≡ 2^d*y [MOD N]) : False := by
  obtain ⟨hx,hn⟩ := Bool.and_eq_true_iff.mp hx
  obtain ⟨hy',h₂⟩ := Bool.and_eq_true_iff.mp hy
  obtain ⟨hb,h₁⟩ := Bool.and_eq_true_iff.mp hy'
  have hu := of_decide_eq_true hb
  have he := (F_shift h (beq_iff_eq.mp hx)).eq_of_lt_of_lt
    (Nat.mod_lt _ (by decide : 0 < R)) (by omega)
  have hd' : F x / 1024 = F y / 1024 ∨ F x / 1024 = (F y + 227) / 1024 := by omega
  have ht : tagged (F x / 1024) = true := by
    rcases hd' with h'|h'
    · rw [h']; exact h₁
    · rw [h']; exact h₂
  rw [ht] at hn
  contradiction

/-! ## Reading the checked scans -/

theorem scan_at {P : ℕ → ℕ → Bool} {x n i : ℕ}
    (h : scan P x n = true) (hi : i < n) :
    P (2^i*x) (n-i-1) = true := by
  induction i generalizing x n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [scan, Bool.and_eq_true_iff] at h
      simpa only [pow_zero, one_mul, Nat.sub_zero, Nat.add_sub_cancel] using h.1
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [scan, Bool.and_eq_true_iff] at h
      rw [pow_succ, mul_assoc, Nat.succ_sub_succ_eq_sub]
      exact ih h.2 (by omega)

theorem forward_one {i : ℕ} (hi : i < 227) : forwardOK (3*A + 2^i) = true := by
  have h := scan_at forward_cert hi
  rw [forward, Bool.and_eq_true_iff, mul_one] at h
  exact h.1

theorem forward_two {i j : ℕ} (hi : i < j) (hj : j < 227) :
    forwardOK (9*A + 3*2^i + 2^j) = true := by
  have h := scan_at forward_cert (show i < 227 by omega)
  rw [forward, Bool.and_eq_true_iff, mul_one] at h
  have ht := scan_at h.2 (show j-i-1 < 227-i-1 by omega)
  rw [← mul_assoc, ← pow_succ, ← pow_add, show j-i-1+1+i = j by omega] at ht
  exact ht

def predY (z e : ℕ) := (2^e*z-1)/3

theorem back_scan {e : ℕ} (he : 0 < e) (he' : e ≤ 227) (hz : 2^e*A % 3 = 1) :
    backOK (predY A e) = true ∧
    scan (fun z _ => if z % 3 == 1 then backOK ((z-1)/3) else true)
      (2*predY A e) (227-e) = true := by
  have h := scan_at back_cert (show e-1 < 227 by omega)
  rw [← mul_assoc, ← pow_succ, show e-1+1=e by omega, show 227-(e-1)-1=227-e by omega,
      back, hz] at h
  exact Bool.and_eq_true_iff.mp h

theorem back_two {e g : ℕ} (he : 0 < e) (hg : 0 < g) (ht : e+g ≤ 227)
    (hz : 2^e*A % 3 = 1) (hw : 2^g*predY A e % 3 = 1) :
    backOK (predY (predY A e) g) = true := by
  have h := (back_scan he (by omega) hz).2
  have hh := scan_at h (show g-1 < 227-e by omega)
  rw [← mul_assoc, ← pow_succ, show g-1+1=g by omega, hw] at hh
  exact hh

/-! ## Exact trajectory decomposition -/

theorem marks_sum (x i j : ℕ) :
    marks x (i+j) = marks x i + marks (tmap^[i] x) j := by
  induction j with
  | zero => simp [marks]
  | succ j ih =>
    have ht : tmap^[i+j] x = tmap^[j] (tmap^[i] x) := by
      rw [Nat.add_comm i j, Function.iterate_add_apply]
    rw [← add_assoc]
    simp only [marks, ih, ht]
    split <;> omega

def scaled (x s : ℕ) := 2^s * tmap^[s] x

theorem scaled_step (x s : ℕ) :
    scaled x (s+1) =
      if (tmap^[s] x) % 2 = 0 then scaled x s else 3 * scaled x s + 2^s := by
  unfold scaled
  rw [Function.iterate_succ_apply', pow_succ, mul_assoc]
  by_cases he : (tmap^[s] x) % 2 = 0
  · have hc : 2 * tmap (tmap^[s] x) = tmap^[s] x := by
      rw [tmap, ite_eq_left he]
      omega
    rw [ite_eq_left he, hc]
  · have hc : 2 * tmap (tmap^[s] x) = 3 * tmap^[s] x + 1 := by
      rw [tmap, ite_eq_right he]
      omega
    rw [ite_eq_right he, hc]
    ring

theorem no_marks {x s : ℕ} (h : marks x s = 0) : scaled x s = x := by
  induction s with
  | zero => simp [scaled]
  | succ s ih =>
    rw [marks] at h
    rw [scaled_step]
    by_cases he : (tmap^[s] x) % 2 = 0
    · rw [ite_eq_left he] at h ⊢
      exact ih h
    · rw [ite_eq_right he] at h
      omega

theorem peel {x s m : ℕ} (h : marks x s = m+1) :
    ∃ p, p < s ∧ marks x p = m ∧ scaled x s = 3*scaled x p + 2^p := by
  induction s with
  | zero => simp [marks] at h
  | succ s ih =>
    rw [marks] at h
    rw [scaled_step]
    by_cases he : (tmap^[s] x) % 2 = 0
    · rw [ite_eq_left he] at h ⊢
      obtain ⟨p,hp,hm,hs⟩ := ih h
      exact ⟨p,by omega,hm,hs⟩
    · rw [ite_eq_right he] at h ⊢
      exact ⟨s,by omega,by omega,rfl⟩

/-- Recover a single inverse odd step from the congruence. Cancellation at the
ternary modulus establishes the divisibility used to prune the finite tree. -/
theorem take_last {s p n z v : ℕ} (hp : p ≤ s)
    (h : 2^s*z ≡ 3*v + 2^p [MOD 3*n]) :
    2^(s-p)*z % 3 = 1 ∧ 2^p * predY z (s-p) ≡ v [MOD n] := by
  have he : 2^s*z = 2^p*(2^(s-p)*z) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hp]
  rw [he] at h
  have hv : 2^p*(2^(s-p)*z) ≡ 2^p*1 [MOD 3] := by
    rw [mul_one]
    exact (h.of_mul_right n).trans Nat.ModEq.modulus_mul_add
  have hm : 2^(s-p)*z % 3 = 1 :=
    Nat.ModEq.cancel_left_of_coprime ((show Nat.Coprime 3 2 by decide).pow_right p) hv
  refine ⟨hm, Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0) ?_⟩
  apply Nat.ModEq.add_right_cancel' (2^p)
  rw [show 3*(2^p * predY z (s-p))+2^p = 2^p*(2^(s-p)*z) by
        have ht : 2^(s-p)*z = 3 * predY z (s-p) + 1 := by unfold predY; omega
        conv_rhs => rw [ht]
        ring]
  exact h

theorem prefix_impossible {x s y : ℕ} (hs : s ≤ 227)
    (hx : x ≡ A [MOD N]) (hm : marks x s = 1 ∨ marks x s = 2)
    (hy : backOK y = true) (h : 2^s*y ≡ scaled x s [MOD N]) : False := by
  rcases hm with hm|hm
  · obtain ⟨i,hi,h0,hv⟩ := peel (m:=0) hm
    rw [no_marks h0] at hv
    rw [hv] at h
    exact separate (forward_one (by omega : i < 227)) hy hs
      (h.trans ((hx.mul_left 3).add_right (2^i))).symm
  · obtain ⟨j,hj,h1,hv⟩ := peel (m:=1) hm
    obtain ⟨i,hi,h0,hw⟩ := peel (m:=0) h1
    rw [hv,hw,no_marks h0,show 3*(3*x + 2^i) = 9*x + 3*2^i by ring] at h
    exact separate (forward_two hi (by omega)) hy hs
      (h.trans (((hx.mul_left 9).add_right (3*2^i)).add_right (2^j))).symm

theorem sparse_impossible {x s : ℕ} (hs : 0 < s) (hs' : s ≤ 227)
    (hx : x ≡ A [MOD 3^37]) (hy : tmap^[s] x ≡ A [MOD 3^37])
    (hm : marks x s ≤ 4) : False := by
  have hx' : x ≡ A [MOD N] := hx.of_dvd (by decide +kernel)
  have hz : 2^s*A ≡ scaled x s [MOD 3*(3*N)] := hy.symm.mul_left _
  rcases (by omega : marks x s = 0 ∨ (marks x s = 1 ∨ marks x s = 2) ∨
      marks x s = 3 ∨ marks x s = 4) with h0|h12|h3|h4
  · have h : 2^s*A ≡ scaled x s [MOD N] := (hz.of_mul_left 3).of_mul_left 3
    rw [no_marks h0] at h
    have ht := F_shift (h.trans hx').symm (by decide +kernel)
    have ha : F A + 227 < R := by decide +kernel
    have he := ht.eq_of_lt_of_lt (by omega) (by omega)
    omega
  · exact prefix_impossible hs' hx' h12 root_cert ((hz.of_mul_left 3).of_mul_left 3)
  · obtain ⟨p,hp,hm',hv⟩ := peel (m:=2) h3
    rw [hv] at hz
    obtain ⟨hw,ht⟩ := take_last hp.le hz
    exact prefix_impossible (by omega) hx' (Or.inr hm')
      (back_scan (by omega) (by omega) hw).1 (ht.of_mul_left 3)
  · obtain ⟨p,hp,hm',hv⟩ := peel (m:=3) h4
    obtain ⟨q,hq,hm'',hv'⟩ := peel (m:=2) hm'
    rw [hv] at hz
    obtain ⟨hw,ht⟩ := take_last hp.le hz
    rw [hv'] at ht
    obtain ⟨hw',ht'⟩ := take_last hq.le ht
    exact prefix_impossible (by omega) hx' (Or.inr hm'')
      (back_two (by omega) (by omega) (by omega) hw hw') ht'

end Exclude

/-- Every receiver has the prescribed native residue. Two cumulative mark
counts then exclude all positive return times through 227. -/
theorem exclude37 {I : Finset Ticket} {q : ℕ → BWord → BWord}
    (hn : ∀ u ∈ I, recv q u % 3^37 = 231286882018804460)
    (hm : ∀ u ∈ I, 7 ≤ marks (recv q u) 316 ∧ marks (recv q u) 543 ≤ 11) :
    Exclusion I q := by
  intro u hu v hv s hs hs' h
  have hu' := (hm u hu).2
  have hv' := (hm v hv).1
  have hc := mono_marks (recv q u) (by omega : s+316 ≤ 543)
  rw [Exclude.marks_sum, h] at hc
  apply Exclude.sparse_impossible (x:=recv q u) hs hs'
  · exact hn u hu
  · rw [h]
    exact hn v hv
  · omega

#print axioms exclude37
end CollatzLocal.Narrow.DensityRoute.Port
end
