module
public import D37GraphPower
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Graph

set_option maxHeartbeats 2000000

theorem recon (a b c : Nat) : a*c*(b*c)=a*b*c*c := by
  rw [← Nat.mul_assoc, Nat.mul_right_comm a c b]

theorem lo_join {p q u v x : Nat} (a : p^K ≤ 2^u * R^K) (b : q^K ≤ 2^v * R^K)
    (z : x*R ≤ p*q) : x^K ≤ 2^(u+v)*R^K := by
  refine Nat.le_of_mul_le_mul_right ?_ (show 0 < R^K from Nat.pow_pos posR)
  calc
    _ = (x*R)^K := by rw [Nat.mul_pow]
    _ ≤ (p*q)^K := Nat.pow_le_pow_left z K
    _ = p^K*q^K := Nat.mul_pow p q K
    _ ≤ (2^u*R^K)*(2^v*R^K) := Nat.mul_le_mul a b
    _ = _ := by rw [Nat.pow_add, recon]

theorem hi_join {p q u v x : Nat} (a : 2^u * R^K ≤ p^K) (b : 2^v * R^K ≤ q^K)
    (z : p*q ≤ x*R) : 2^(u+v)*R^K ≤ x^K := by
  refine Nat.le_of_mul_le_mul_right ?_ (show 0 < R^K from Nat.pow_pos posR)
  calc
    _ = (2^u*R^K)*(2^v*R^K) := by rw [Nat.pow_add, recon]
    _ ≤ p^K*q^K := Nat.mul_le_mul a b
    _ = (p*q)^K := (Nat.mul_pow p q K).symm
    _ ≤ (x*R)^K := Nat.pow_le_pow_left z K
    _ = _ := Nat.mul_pow _ _ _

theorem lopen {a : Nat → Nat} {u i : Nat}
    (h : series (lstep a) 255 = true) (z : a 0 = R)
    (q : a 1 ^ K ≤ 2^u * R^K) (hi : i < 256) :
    a i ^ K ≤ 2^(u*i) * R^K := by
  induction i with
  | zero => simp [z]
  | succ i ih =>
    have ht := series_at h (show i < 255 by omega)
    simp only [lstep, decide_eq_true_eq] at ht
    rw [Nat.mul_succ]
    exact lo_join (ih (by omega)) q ht

theorem hopen {a : Nat → Nat} {u i : Nat}
    (h : series (hstep a) 255 = true) (z : a 0 = R)
    (q : 2^u * R^K ≤ a 1 ^ K) (hi : i < 256) :
    2^(u*i) * R^K ≤ a i ^ K := by
  induction i with
  | zero => simp [z]
  | succ i ih =>
    have ht := series_at h (show i < 255 by omega)
    simp only [hstep, decide_eq_true_eq] at ht
    rw [Nat.mul_succ]
    exact hi_join (ih (by omega)) q ht

theorem split16 (u : Nat) :
    2^(1*(u%256)+256*((u/256)%256)) * R^K * (2^(u/65536))^K = 2^u * R^K := by
  rw [Nat.mul_right_comm, ← Nat.pow_mul, ← Nat.pow_add]
  congr 2
  unfold K
  omega

theorem ceilR (n : Nat) : n ≤ ((n+R-1)/R)*R := by
  have h := Nat.div_add_mod (n+R-1) R
  have h' := Nat.mod_lt (n+R-1) posR
  rw [Nat.mul_comm] at h
  omega

theorem lower_spec (u : Nat) : (lower u)^K ≤ 2^u * R^K := by
  have a := lopen (i := u%256) (u := 1) all_lo.1 (by decide +kernel)
    (by simpa using lbase.1) (by omega)
  have b := lopen (i := (u/256)%256) (u := 256) all_lo.2 (by decide +kernel)
    lbase.2 (by omega)
  unfold lower
  rw [Nat.mul_pow, ← split16 u]
  exact Nat.mul_le_mul_right _ (lo_join a b (Nat.div_mul_le_self _ _))

theorem upper_spec (u : Nat) : 2^u * R^K ≤ (upper u)^K := by
  have a := hopen (i := u%256) (u := 1) all_hi.1 (by decide +kernel)
    (by simpa using hbase.1) (by omega)
  have b := hopen (i := (u/256)%256) (u := 256) all_hi.2 (by decide +kernel)
    hbase.2 (by omega)
  unfold upper
  rw [Nat.mul_pow, ← split16 u]
  exact Nat.mul_le_mul_right _ (hi_join a b (ceilR _))

#print axioms lower_spec
#print axioms upper_spec
end CollatzLocal.Narrow.DensityRoute.Port.Graph
end


