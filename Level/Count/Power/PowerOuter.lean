module

public import Level.Count.Power.PowerGuardPrice
public import Level.Count.Power.PowerGuardFace
public import Level.Count.Power.PowerGuardPacket

/-!
# Outer angles before the dyadic lift

An early cut can be used at all skips at least as large as its length.
A strict improvement by a factor q / K on the outer interval extends
toward zero by one centered doubling step. The new factor is bounded
by half of one plus q / K times the price of a single depth loss.
-/

@[expose] public section
namespace CollatzLocal.Narrow.PowerGuard
open PowerLocal CollatzPosDens

def raised (k q j : ℕ) : ℕ := (weights k j * K + q - 1) / q

def Spot (k q U x y : ℕ) : Prop :=
  ∀ s u a B, Trial s u a B → k ≤ s → U ≤ u →
    (x : ℝ) ≤ 65536 * ((2 : ℝ) ^ u * a / 3 ^ s) →
    65536 * ((2 : ℝ) ^ u * a / 3 ^ s) ≤ y →
    ‖refLawDft s (2 ^ u * (a : ResidueGroup s))‖ < (q : ℝ) / K * C s * B

def Outer (k q U : ℕ) (v : ℝ) : Prop :=
  ∀ s u a B, Trial s u a B → k ≤ s → U ≤ u → v ≤ (2 : ℝ) ^ u * a / 3 ^ s →
    ‖refLawDft s (2 ^ u * (a : ResidueGroup s))‖ < (q : ℝ) / K * C s * B

variable {k q U x y z l d n s u r : ℕ} {a : ℤ} {B v : ℝ}

private theorem raised_ge (hq : 0 < q) (k j : ℕ) : weights k j * K ≤ raised k q j * q := by
  have h : weights k j * K + q - 1 < (raised k q j + 1) * q :=
    (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self _)
  rw [Nat.add_mul,one_mul] at h
  omega

theorem Spot.leaf (l d n : ℕ) (hk : 22 ≤ k) (hq : 0 < q) (hd : 0 < d) (hn : n ≤ U)
    (hl : 65536 * l ≤ d * x + 65536) (hr : d * y ≤ 65536 * (l + 1))
    (hc : (Packet.mk 0 0 l d).bill n (raised k q) (raised k q) < P * K) :
    Spot k q U x y := by
  intro s u a B e hs hu h₁ h₂
  have hB := e.budget.pos
  have hK : 0 < (K : ℝ) := by norm_num [K]
  have hp : 0 < (q : ℝ) / K * B := by positivity
  have hw (t j : ℕ) :
      ‖future 1 (-(2 ^ u * (a : ResidueGroup s))) t j‖ ≤
        (raised k q j : ℝ) / K * C s * ((q : ℝ) / K * B) := by
    have he : (weights k j : ℝ) ≤ (raised k q j : ℝ) * q / K :=
      (le_div_iff₀ hK).mpr (by exact_mod_cast raised_ge hq k j)
    refine (e.future t j).trans ((mul_le_mul_of_nonneg_right
      (weight_bound hk hs e.high) hB.le).trans ?_)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right he hK.le) (C_pos _).le) hB.le).trans_eq ?_
    ring
  have hθ : |(d : ℝ) * ((2 : ℝ) ^ u * a / 3 ^ s) - l| ≤ 1 := by
    have hl' : 65536 * (l : ℝ) ≤ d * (x : ℝ) + 65536 := by exact_mod_cast hl
    have hr' : (d : ℝ) * y ≤ 65536 * (l + 1 : ℝ) := by exact_mod_cast hr
    rw [abs_le]
    constructor
    · linarith only [hl',mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg d)]
    linarith only [hr',mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg d)]
  have hc' : (Packet.mk u 0 l d).bill n (raised k q) (raised k q) < P * K := by
    simpa only [Packet.bill,Packet.row,Packet.loss,Packet.index,mul_zero,zero_mul] using hc
  have he := Packet.sound (F := ⟨u,0,l,d⟩) (n := n) (h := 0) hd (by dsimp; omega)
    (by simp) hθ hp (fun t _ j _ => hw _ _) (fun j _ => hw _ _) hc'
  exact he.trans_eq (by ring)

theorem Spot.join (h₁ : Spot k q U x y) (h₂ : Spot k q U y z) : Spot k q U x z := by
  intro s u a B e hs hu ha hb
  rcases le_total (65536 * ((2 : ℝ) ^ u * a / 3 ^ s)) y with h | h
  · exact h₁ _ _ _ _ e hs hu ha h
  exact h₂ _ _ _ _ e hs hu h hb

theorem Spot.outer (h : Spot k q U x 32768) : Outer k q U ((x : ℝ) / 65536) := by
  intro s u a B e hs hu hx
  refine h _ _ _ _ e hs hu ?_ ?_
  · rwa [div_le_iff₀ (by norm_num : 0 < (65536 : ℝ)),mul_comm] at hx
  have hb : (2 : ℝ) ^ (u + 1) * a ≤ 3 ^ s := by exact_mod_cast e.center
  rw [pow_succ] at hb
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  norm_num
  linarith only [hb]

private theorem split_norm (ha : 0 < a) (d u : ℕ) :
    ‖refLawDft (d + 1) (2 ^ (u + 1) * (a : ResidueGroup (d + 1)))‖ ≤
      (‖refLawDft (d + 1) (2 ^ u * (a : ResidueGroup (d + 1)))‖ +
       ‖refLawDft d (2 ^ u * (a : ResidueGroup d))‖) / 2 := by
  let m := 2 ^ u * a.toNat
  have h (s : ℕ) : (m : ResidueGroup s) = 2 ^ u * (a : ResidueGroup s) := by
    rw [show m = 2 ^ u * a.toNat by rfl,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      ← Int.cast_natCast,Int.toNat_of_nonneg ha.le]
  have he : ((2 * m : ℕ) : ResidueGroup (d + 1)) = 2 ^ (u + 1) * a := by
    rw [Nat.cast_mul,Nat.cast_ofNat,h,pow_succ' (2 : ResidueGroup (d + 1)) u,mul_assoc]
  have hb : ‖Seed.Y (d + 1) (2 * m)‖ ≤ (‖Seed.Y (d + 1) m‖ + ‖Seed.Y d m‖) / 2 := by
    rw [Seed.Y_step,norm_div,Complex.norm_ofNat]
    refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans ?_) (by norm_num)
    rw [norm_mul,AddChar.norm_apply,one_mul]
  simpa only [Seed.Y,he,h,Seed.conjugate,Complex.norm_conj] using hb

private theorem one_price (hk : 22 ≤ k) (hs : k + 1 ≤ d + 1) (ht : d + 1 ≤ 190) :
    C d ≤ (weights (k + 1) 1 : ℝ) / K * C (d + 1) := by
  simpa only [arc_eq,Nat.add_sub_cancel] using
    weight_bound (j := 1) (by omega : 22 ≤ k + 1) hs ht

private theorem combine_price (hi : K * K + q * weights (k + 1) 1 ≤ 2 * r * K) :
    (1 + (q : ℝ) / K * ((weights (k + 1) 1 : ℝ) / K)) / 2 ≤ (r : ℝ) / K := by
  have h : (K : ℝ) * K + q * (weights (k + 1) 1 : ℝ) ≤ 2 * r * (K : ℝ) :=
    by exact_mod_cast hi
  have hp : 0 < (K : ℝ) := by norm_num [K]
  field_simp
  linarith only [h]

theorem Outer.step (h : Outer k q U v) (hk : 22 ≤ k) (hv : v ≤ 1 / 3)
    (hm : q ≤ r) (hi : K * K + q * weights (k + 1) 1 ≤ 2 * r * K) :
    Outer (k + 1) r (U + 1) (2 * v / 3) := by
  intro s u a B e hs hu hθ
  have hB := e.budget.pos
  have hK : 0 < (K : ℝ) := by norm_num [K]
  rcases le_or_gt v ((2 : ℝ) ^ u * a / 3 ^ s) with ha | ha
  · exact (h s u a B e (by omega) (by omega) ha).trans_le
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hm) hK.le) (C_pos _).le) hB.le)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0)
  change 2 * v / 3 ≤ (2 : ℝ) ^ (w + 1) * a / 3 ^ (d + 1) at hθ
  change (2 : ℝ) ^ (w + 1) * a / 3 ^ (d + 1) < v at ha
  have ht : (2 : ℝ) ^ w * a / 3 ^ d = 3 / 2 * ((2 : ℝ) ^ (w + 1) * a / 3 ^ (d + 1)) := by
    rw [pow_succ,pow_succ]
    field_simp
    <;> ring
  have hc : (2 : ℤ) ^ (w + 1) * a ≤ 3 ^ d := by
    have he : (2 : ℝ) ^ w * a / 3 ^ d ≤ 1 / 2 := by rw [ht]; linarith only [ha,hv]
    rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_right_comm,← pow_succ] at he
    exact_mod_cast he
  have he : Trial d w a B := by
    refine ⟨by omega,by have := e.high; omega,e.pos,e.odd,hc,?_,e.budget.restrict (by omega)⟩
    simpa only [map_intCast] using e.unit.map (residueReduction (Nat.le_succ d))
  have hh := h d w a B he (by omega) (by omega) (by rw [ht]; linarith only [hθ])
  have hp := e.budget.2 _ le_rfl _ (((isUnit_two_residueGroup _).pow w).mul e.unit)
  have hw := one_price hk hs e.high
  have hz := hh.trans_le (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (q : ℝ) / K)) hB.le)
  refine (split_norm e.pos d w).trans_lt
    ((div_lt_div_of_pos_right (add_lt_add_of_le_of_lt hp hz)
      (by norm_num : (0 : ℝ) < 2)).trans_le ?_)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (combine_price hi) (C_pos _).le) hB.le)
  ring

theorem Outer.win (h : Outer k K U v) (e : Trial s u a B)
    (hs : k ≤ s) (hu : U ≤ u) (hv : v ≤ (2 : ℝ) ^ u * a / 3 ^ s) :
    ‖refLawDft s (2 ^ u * (a : ResidueGroup s))‖ < C s * B := by
  simpa only [div_self (by norm_num [K] : (K : ℝ) ≠ 0),one_mul] using
    h _ _ _ _ e hs hu hv

end CollatzLocal.Narrow.PowerGuard
end
