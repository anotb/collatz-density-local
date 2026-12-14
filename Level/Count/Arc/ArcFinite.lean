module

public import Level.Dyadic.Center
public import Level.Count.Arc.ArcDelay
public import Level.Count.Arc.ArcInteger
public import Level.Count.Base.PrefixMarkRows

/-!
# Integer enclosures for a packet cut before the observed clock ends

A transported radius accompanies each approximate complex entry. The
local residual is charged before transport. Only the final row is
compared with the packet weights of the delayed estimate.
-/

@[expose] public section
namespace CollatzLocal.Narrow.ArcInteger
open Finset CollatzPosDens Five Five.Marked Five.Residual
open Five.Baby (checkTo checkTo_sound coord)
open scoped ComplexConjugate
noncomputable section

variable {s n t j u b : ℕ} {x : ResidueGroup s}

theorem entry_above (x : ResidueGroup s) (hj : t < j) : entry s t j x = 0 := by
  have hp := norm_packet_le s t j x
  rw [Nat.choose_eq_zero_of_lt hj, Nat.cast_zero, norm_le_zero_iff] at hp
  rw [entry, hp, zero_div]

theorem push_entry (x : ResidueGroup s) (t j : ℕ) :
    push x (fun t j => entry s t j x) t j = entry s (t+1) j x := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [push, entry_zero]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [push, ite_eq_right (Nat.succ_ne_zero _), Nat.succ_sub_one, entry_succ,
    add_div, mul_comm (entry s t j x)]
  split
  · rfl
  · rw [entry_above x (by omega : t < j+1), zero_div]
    rfl

def transport (B : ℕ → ℕ → ℝ) (t j : ℕ) : ℝ :=
  (if j ≤ t then B t j / 2 else 0) +
    (if j = 0 then 0 else B t (j-1) / 2)

theorem entry_transport (x : ResidueGroup s)
    (a : ℕ → ℕ → ℂ) (B : ℕ → ℕ → ℝ) (hj : j ≤ t+1)
    (h : ∀ i ≤ t, ‖entry s t i x - a t i‖ ≤ B t i) :
    ‖entry s (t+1) j x - push x a t j‖ ≤ transport B t j := by
  rw [← push_entry, push, push, add_sub_add_comm, transport]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · split
    next hle =>
      rw [← sub_div, norm_div, Complex.norm_ofNat]
      exact div_le_div_of_nonneg_right (h _ hle) (by norm_num)
    next => simp
  split
  next => simp
  next =>
    rw [← sub_div, ← sub_mul, norm_div, norm_mul, turn, AddChar.norm_apply,
      mul_one, Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right (h _ (by omega)) (by norm_num)

theorem entry_enclosure (x : ResidueGroup s) (a : ℕ → ℕ → ℂ) (B : ℕ → ℕ → ℝ)
    (ha : a 0 0 = 1) (hb : B 0 0 = 0)
    (he : ∀ t < n, ∀ j ≤ t+1, transport B t j + ‖residual x a t j‖ ≤ B (t+1) j) :
    ∀ j ≤ n, ‖entry s n j x - a n j‖ ≤ B n j := by
  induction n with
  | zero =>
    intro j hj
    obtain rfl := Nat.eq_zero_of_le_zero hj
    simp [entry_initial, ha, hb]
  | succ n ih =>
    intro j hj
    have hi := ih fun t ht => he t (by omega)
    refine (norm_sub_le_norm_sub_add_norm_sub _ (push x a n j) _).trans ?_
    exact (add_le_add (entry_transport x a B hj hi) le_rfl).trans (he n (by omega) j hj)

theorem delayCharge_eq (x : ResidueGroup s) (n j : ℕ) :
    delayCharge x n j =
      ‖entry s n j x‖ * (if j < s then delayWeight s / delayWeight (s-j) else 0) := by
  rw [delayCharge, entry, norm_div, norm_pow, Complex.norm_ofNat]
  split <;> ring

theorem delayCharge_neg (x : ResidueGroup s) (n j : ℕ) :
    delayCharge (-x) n j = delayCharge x n j := by
  have he : Binary.packet s n j (-x) = conj (Binary.packet s n j x) := by
    rw [Binary.packet, Binary.packet, map_sum]
    refine sum_congr rfl fun _ _ => ?_
    rw [← AddChar.map_neg_eq_conj, neg_mul, neg_mul]
  simp only [delayCharge, he, Complex.norm_conj]

end

def weightNum (k : ℕ) : ℕ := unmarkedNum k ^ 2 * max k 435 ^ 5
def weightDen (k : ℕ) : ℕ := unmarkedDen k ^ 2 * 435 ^ 5

def PacketPrice (s j K w : ℕ) : Prop :=
  s ≤ j ∨ weightNum (s+9) * K^2 * weightDen (s-j+9) ≤
    w^2 * weightNum (s-j+9) * weightDen (s+9)

instance (s j K w : ℕ) : Decidable (PacketPrice s j K w) := by
  unfold PacketPrice; infer_instance

theorem weightDen_pos (k : ℕ) : 0 < weightDen k := by
  have h := unmarkedDen_pos k
  unfold weightDen
  positivity

theorem delayWeight_sq (s : ℕ) :
    delayWeight s ^ 2 = (weightNum (s+9) : ℝ) / weightDen (s+9) :=
  unmarkedWeight_sq _

theorem PacketPrice.bound {s j K w : ℕ} (hk : 0 < K) (h : PacketPrice s j K w) :
    (if j < s then delayWeight s / delayWeight (s-j) else 0) ≤ (w : ℝ) / K := by
  split
  next hj =>
    have h' := h.resolve_left (not_le.mpr hj)
    rw [div_le_div_iff₀ (delayWeight_pos _) (Nat.cast_pos.mpr hk)]
    apply le_of_sq_le_sq _ (mul_nonneg (by positivity) (delayWeight_pos _).le)
    rw [mul_pow, mul_pow, delayWeight_sq, delayWeight_sq, div_mul_eq_mul_div,
      ← mul_div_assoc, div_le_div_iff₀ (Nat.cast_pos.mpr (weightDen_pos _))
        (Nat.cast_pos.mpr (weightDen_pos _))]
    exact_mod_cast h'
  next => positivity

def Transport (B : ℕ → ℕ → ℕ) (t j q : ℕ) : Prop :=
  (if j ≤ t then B t j else 0) + (if j = 0 then 0 else B t (j-1)) +
    2*q ≤ 2*B (t+1) j

instance (B : ℕ → ℕ → ℕ) (t j q : ℕ) : Decidable (Transport B t j q) := by
  unfold Transport; infer_instance

theorem Transport.bound {B : ℕ → ℕ → ℕ} {t j q M : ℕ} (hm : 0 < M)
    (h : Transport B t j q) :
    transport (fun i k => (B i k : ℝ) / M) t j + (q : ℝ) / M ≤ (B (t+1) j : ℝ) / M := by
  have he : ((if j ≤ t then B t j else 0 : ℕ) : ℝ) +
      ((if j = 0 then 0 else B t (j-1) : ℕ) : ℝ) + 2*q ≤ 2 * (B (t+1) j : ℝ) :=
    by unfold Transport at h; exact_mod_cast h
  rw [transport]
  split_ifs at he ⊢ <;> push_cast at he <;> field_simp <;> linarith only [he]

namespace Receipt

def packetDebit (c : Receipt) (B : ℕ → ℕ → ℕ) : ℕ :=
  tally (fun j => ((c.a c.n j).b + B c.n j) * c.w j) (c.n+1)

def acceptPacket (c : Receipt) (B : ℕ → ℕ → ℕ) (s u b l r d : ℕ) : Bool :=
  decide (0 < c.M ∧ 0 < c.K ∧ 0 < d ∧ c.n ≤ u+17 ∧ c.n ≤ delayCut s ∧
    (c.a 0 0).x = c.M ∧ (c.a 0 0).y = 0 ∧ B 0 0 = 0) &&
  checkTo (fun t => checkTo (fun j => decide (Valid (c.a t j))) (t+1)) (c.n+1) &&
  checkTo (fun t => checkTo (fun j => decide (Rotation ((l+d*b*2^u)*3^j)
    (d*2^(t+1)) (c.z t j) ∧ Variation r d t j (c.v t j))) (t+1)) c.n &&
  checkTo (fun t => checkTo (fun j => decide (Paid R48 (left c.a t j) (right c.a t j)
    (c.z t (j-1)) (c.a (t+1) j) (c.v t (j-1)) (c.q t j) ∧
    Transport B t j (c.q t j))) (t+2)) c.n &&
  checkTo (fun j => decide (PacketPrice s j c.K (c.w j))) (c.n+1) &&
  decide (1000 * c.packetDebit B ≤ 999 * (c.M*c.K))

theorem packetBound {c : Receipt} {B : ℕ → ℕ → ℕ} {s : ℕ} {x : ResidueGroup s}
    (hm : 0 < c.M) (hk : 0 < c.K)
    (ha : ∀ j ≤ c.n, Valid (c.a c.n j))
    (hB : ∀ j ≤ c.n, ‖entry s c.n j x - value c.M (c.a c.n j)‖ ≤ (B c.n j : ℝ) / c.M)
    (hw : ∀ j ≤ c.n, PacketPrice s j c.K (c.w j))
    (hb : 1000 * c.packetDebit B ≤ 999 * (c.M*c.K)) :
    ∑ j ∈ range (c.n+1), delayCharge x c.n j ≤ 0.999 := by
  refine le_trans (b := (c.packetDebit B : ℝ) / (c.M*c.K)) ?_ ?_
  · rw [packetDebit, tally_eq, Nat.cast_sum, sum_div]
    refine sum_le_sum fun j hj => ?_
    have hj' := mem_range_succ_iff.mp hj
    have hn : ‖entry s c.n j x‖ ≤
        ((c.a c.n j).b : ℝ) / c.M + (B c.n j : ℝ) / c.M := by
      rw [add_comm]
      exact (norm_le_norm_sub_add _ _).trans (add_le_add (hB j hj') ((ha j hj').norm _))
    rw [delayCharge_eq]
    have hp : 0 ≤ (if j < s then delayWeight s / delayWeight (s-j) else 0) := by
      split
      · exact div_nonneg (delayWeight_pos _).le (delayWeight_pos _).le
      · exact le_rfl
    refine (mul_le_mul hn ((hw j hj').bound hk) hp (by positivity)).trans_eq ?_
    push_cast
    ring
  · have he : 1000 * (c.packetDebit B : ℝ) ≤ 999 * (c.M * (c.K : ℝ)) :=
      by exact_mod_cast hb
    rw [div_le_iff₀ (by positivity)]
    linarith only [he]

theorem packet {c : Receipt} {B : ℕ → ℕ → ℕ} {s u b l r d : ℕ}
    (h : c.acceptPacket B s u b l r d = true) {a : ℤ}
    (hdv : (2 : ℤ)^17 ∣ a + b*3^s)
    (hi : |(2 : ℝ)^u * a / 3^s - (l : ℝ)/d| ≤ (r : ℝ)/d) :
    c.n ≤ delayCut s ∧ ∑ j ∈ range (c.n+1),
      delayCharge (2^u * (a : ResidueGroup s)) c.n j ≤ 0.999 := by
  simp only [acceptPacket, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hm,hk,hd,hn,hn',hx,hy,hB⟩,ha⟩,hz⟩,hq⟩,hw⟩,hb⟩
  have hvalid (i : ℕ) (hi : i ≤ c.n) (j : ℕ) (hj : j ≤ i) : Valid (c.a i j) := by
    have he := check_step (m := fun t => t+1) ha (Nat.lt_succ_of_le hi) (Nat.lt_succ_of_le hj)
    exact of_decide_eq_true he
  have hz' (t : ℕ) (ht : t < c.n) (j : ℕ) (hj : j ≤ t) :
      Rotation ((l+d*b*2^u)*3^j) (d*2^(t+1)) (c.z t j) ∧ Variation r d t j (c.v t j) := by
    have he := check_step (m := fun t => t+1) hz ht (Nat.lt_succ_of_le hj)
    exact of_decide_eq_true he
  let x := -(2^u * (a : ResidueGroup s))
  let A (t j : ℕ) := value c.M (c.a t j)
  let Z (t j : ℕ) := value R48 (c.z t j)
  let E (t j : ℕ) := variation ((r : ℝ)/d) t j + 32/(R48 : ℝ)
  have he (t : ℕ) (ht : t < c.n) (j : ℕ) (hj : j ≤ t) :
      ‖turn x t j - Z t j‖ ≤ E t j := by
    rw [phase_eq hdv (ht.trans_le hn)]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add (interval_phase hi u b t j) (midpoint hd u b t j _ (hz' t ht j hj).1))
  refine ⟨hn', ?_⟩
  have hcharge : ∑ j ∈ range (c.n+1), delayCharge x c.n j ≤ 0.999 := by
    refine packetBound (B := B) hm hk (hvalid _ le_rfl) ?_
      (fun j hj => of_decide_eq_true (checkTo_sound hw (Nat.lt_succ_of_le hj))) hb
    refine entry_enclosure x A (fun i j => (B i j : ℝ) / c.M) ?_ ?_ ?_
    · have hne : (c.M : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
      simp [A, value, coord, hx, hy, hne]
    · simp [hB]
    intro t ht j hj
    have hq' : Paid R48 (left c.a t j) (right c.a t j)
        (c.z t (j-1)) (c.a (t+1) j) (c.v t (j-1)) (c.q t j) ∧
        Transport B t j (c.q t j) :=
      of_decide_eq_true (check_step (m := fun t => t+2) hq ht (Nat.lt_succ_of_le hj))
    refine le_trans (add_le_add le_rfl ((residual_le_fee x A t j hj (he t ht)).trans ?_))
      (hq'.2.bound hm)
    exact fee_bound hm (by decide : 0 < R48) hvalid ht hj
      (Variation.bound hd (hz' t ht (j-1) (by omega)).2) hq'.1
  simpa only [x, delayCharge_neg] using hcharge

end Receipt

end CollatzLocal.Narrow.ArcInteger
end

/-!
# Integer address ranges for the two spectral certificates

A receipt may cover several adjacent real cells and any number of odd
residue lifts. The long branch may choose its mesh independently for
each depth and skip. Only positive centered numerators are needed.
-/

@[expose] public section
namespace CollatzLocal.Narrow.ArcInteger
open CollatzPosDens

def Window (i D l r d : ℕ) : Prop :=
  0 < d ∧ l*D ≤ i*d + r*D ∧ (i+1)*d ≤ (l+r)*D

theorem Window.bounds {i D l r d : ℕ} (h : Window i D l r d) (hd : 0 < D) :
    (l : ℝ)/d - r/d ≤ i/(D : ℝ) ∧ ((i : ℝ)+1)/D ≤ l/(d : ℝ) + r/d := by
  obtain ⟨h₀,h₁,h₂⟩ := h
  have ha : (l : ℝ)*D ≤ i*(d : ℝ) + r*(D : ℝ) := by exact_mod_cast h₁
  have hb : ((i : ℝ)+1)*d ≤ (l+(r : ℝ))*D := by exact_mod_cast h₂
  constructor
  · rw [← sub_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [ha]
  rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
  exact hb

def LowCover (k : ℕ) : Prop :=
  ∀ s, k ≤ s → s ≤ 10 → ∀ u ≤ 277, 0 < discount u → ∀ a : ℕ,
    0 < a → Odd a → 2^(u+1)*a ≤ 3^s → ¬3 ∣ a →
    ∃ b < 2^17, 2^17 ∣ a + b*3^s ∧ ∃ c : Receipt, c.accept s u b (2^u*a) 0 (3^s) = true

def HighCover : Prop :=
  ∀ u ≤ 277, 0 < discount u → ∀ i < 4096, ∀ b < 2^17, Odd b →
    ∀ s, 11 ≤ s → s ≤ 176 → 2^(u+13) ≤ (i+1)*3^s →
      ∃ l r d, Window i 8192 l r d ∧ ∃ c : Receipt, c.accept s u b l r d = true

def PacketCover (cap : ℕ) : Prop :=
  ∀ s, 41 ≤ s → s ≤ cap → ∀ u, 2^(u+1) ≤ 3^s → ∃ G : ℕ, 0 < G ∧
    ∀ i < G, 2^u * (2*G) ≤ (i+1)*3^s → ∀ b < 2^17, Odd b →
      ∃ l r d, Window i (2*G) l r d ∧
      ∃ (c : Receipt) (B : ℕ → ℕ → ℕ), c.acceptPacket B s u b l r d = true

theorem discount_pos {v : ℕ} (h : 0 < skipDiscount v) : 0 < discount v := by
  rw [discount_eq, lt_div_iff₀ (by norm_num : (0 : ℝ) < 1000), zero_mul] at h
  exact Nat.cast_pos.mp h

theorem arc_cover (h₀ : LowCover 1) (h₁ : HighCover) : ArcCover := by
  constructor
  · intro s hs ht u hu hp a ha ho he hx
    obtain ⟨k,rfl⟩ : ∃ k : ℕ, a = (k : ℤ) := ⟨a.toNat, (Int.toNat_of_nonneg ha.le).symm⟩
    have hk : 0 < k := by exact_mod_cast ha
    have ho' : Odd k := by exact_mod_cast ho
    have he' : 2^(u+1)*k ≤ 3^s := by exact_mod_cast he
    have ht' : k < 3^s := by
      rw [pow_succ', mul_assoc] at he'
      have hp2 : 0 < (2 : ℕ)^u := by positivity
      have h : k ≤ 2^u*k := le_mul_of_one_le_left hk.le hp2
      omega
    have hx' : ¬3 ∣ k := by
      rw [Int.cast_natCast] at hx
      have hu' := (isResidueUnit_iff_isUnit hs _).mpr hx
      rwa [IsResidueUnit, ZMod.val_natCast_of_lt ht'] at hu'
    obtain ⟨b,hb,hd,c,hc⟩ := h₀ s hs ht u hu (discount_pos hp) k hk ho' he' hx'
    refine ⟨b,hb,by exact_mod_cast hd,?_⟩
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_zero,
      Int.cast_natCast,zero_div] using Receipt.sound hc
  intro u hu hp i hi b hb ho s hs ht he
  obtain ⟨l,r,d,hwin,c,hc⟩ := h₁ u hu (discount_pos hp) i hi b hb ho s hs ht he
  have hh := hwin.bounds (by decide)
  rw [Nat.cast_ofNat] at hh
  exact ⟨_,_,hh.1,hh.2,Receipt.sound hc⟩

theorem real_cell {a : ℤ} {s u G : ℕ} (hG : 0 < G) (ha : 0 < a)
    (hb : 2^(u+1) * a ≤ (3 : ℤ)^s) :
    ∃ i < G, (2 : ℕ)^u * (2*G) ≤ (i+1)*3^s ∧
      (i : ℝ)/((2*G : ℕ) : ℝ) ≤ (2 : ℝ)^u * a / 3^s ∧
      (2 : ℝ)^u * a / 3^s ≤ ((i : ℝ)+1)/((2*G : ℕ) : ℝ) := by
  let x := (2 : ℝ)^u * a / 3^s
  let D := 2*G
  have hd : (0 : ℝ) < D := by unfold D; positivity
  have hp : (1 : ℝ) ≤ a := by exact_mod_cast (show (1 : ℤ) ≤ a by omega)
  have hx : 0 ≤ x := by unfold x; positivity
  have hh : x ≤ 1/2 := by
    have h : (2 : ℝ) ^ (u+1) * a ≤ 3 ^ s := by exact_mod_cast hb
    rw [pow_succ] at h
    unfold x
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_right_comm]
    exact h
  let i := min ⌊D*x⌋₊ (G-1)
  have hl : (i : ℝ) / D ≤ x := by
    rw [div_le_iff₀ hd, mul_comm]
    exact (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (by positivity))
  have hu : x ≤ ((i : ℝ)+1) / D := by
    rw [le_div_iff₀ hd, mul_comm]
    unfold i
    rcases le_total ⌊D*x⌋₊ (G-1) with h | h
    · rw [min_eq_left h]
      exact (Nat.lt_floor_add_one _).le
    rw [min_eq_right h, Nat.cast_sub hG, Nat.cast_one, sub_add_cancel]
    apply le_trans (mul_le_mul_of_nonneg_left hh hd.le)
    unfold D
    push_cast
    linarith
  refine ⟨i, by unfold i; omega, ?_, hl, hu⟩
  unfold x at hu
  rw [div_le_div_iff₀ (by positivity) hd] at hu
  have h : (2 : ℝ)^u * D ≤ ((i : ℝ)+1) * 3^s :=
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hp) hd.le).trans hu
  exact_mod_cast h

theorem PacketCover.rows {cap : ℕ} (h : PacketCover cap) : DelayRows cap := by
  intro s hs hcap x hx
  obtain ⟨u,a,ho,he,_,_,rfl⟩ := Binary.center (by omega) x hx
  have hp : 0 < |a| := abs_pos.mpr (by rintro rfl; simp at ho)
  have hu : (2 : ℕ)^(u+1) ≤ 3^s := by
    have hh := (le_mul_of_one_le_right (by positivity : (0 : ℤ) ≤ 2^(u+1))
      (by omega : 1 ≤ |a|)).trans he
    exact_mod_cast hh
  obtain ⟨G,hG,hcells⟩ := h s hs hcap u hu
  obtain ⟨i,hig,hdepth,hl,hr⟩ := real_cell hG hp he
  have hao : Odd |a| := by
    rcases le_total 0 a with ha | ha
    · rwa [abs_of_nonneg ha]
    rw [abs_of_nonpos ha]
    exact ho.neg
  obtain ⟨b,hb,hbo,hdiv⟩ := odd_lift s hao
  obtain ⟨l,r,d,hwin,c,B,hc⟩ := hcells i hig hdepth b hb hbo
  have hbounds := hwin.bounds (by positivity)
  have hi : |(2 : ℝ)^u * (|a| : ℤ) / 3^s - (l : ℝ)/d| ≤ (r : ℝ)/d :=
    abs_le.mpr ⟨by linarith only [hl,hbounds.1], by linarith only [hr,hbounds.2]⟩
  obtain ⟨hn,hcost⟩ := Receipt.packet hc hdiv hi
  refine ⟨c.n, hn, ?_⟩
  rcases le_total 0 a with ha | ha
  · rwa [abs_of_nonneg ha] at hcost
  simpa only [abs_of_nonpos ha, Int.cast_neg, mul_neg, delayCharge_neg] using hcost

end CollatzLocal.Narrow.ArcInteger
end

/-! # The first low-frequency certificates -/

@[expose] public section
namespace CollatzLocal.Narrow.ArcInteger
open Five.Baby

private def values (a : List ℕ) (j : ℕ) : ℕ := a[j]?.getD 0
private def nums (a : List (List ℕ)) (t j : ℕ) : ℕ := values (a[t]?.getD []) j
private def pts (a : List (List Point)) (t j : ℕ) : Point := (a[t]?.getD [])[j]?.getD origin

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

private def s1a1 : Receipt where
  n := 2
  M := 1125899906842624
  K := 268435456
  a := pts
   [[⟨1125899906842624, 0, 1125899906842624⟩],
   [⟨562949953421312, 0, 562949953421312⟩, ⟨-281474976710658, -487528960722124, 562949953421315⟩],
   [⟨281474976710656, 0, 281474976710656⟩, ⟨-281474976710657, -1, 281474976710658⟩, ⟨-140737488355329, -243764480361062, 281474976710658⟩]]
  z := pts
   [[⟨-140737488355329, -243764480361062, 0⟩],
   [⟨-140737488355328, 243764480361061, 0⟩, ⟨281474976710656, 0, 0⟩]]
  w := values [268435456, 386605020, 410767834]
  v := fun _ _ => 32
  q := nums
   [[2, 66],
   [2, 34, 35]]

private theorem s1a1_ok : s1a1.accept 1 0 87381 1 0 3 = true := by
  decide +kernel

theorem s1a1_tested : ∃ b : ℕ, b < 2^17 ∧
    (2 : ℤ)^17 ∣ 1 + b*3^1 ∧ Tested 1 0 b (2^0 * (1 : ℝ) / 3^1) 0 := by
  refine ⟨87381, by decide, by decide, ?_⟩
  convert Receipt.sound s1a1_ok using 1 <;> norm_num

private def s2a1 : Receipt where
  n := 3
  M := 1125899906842624
  K := 268435456
  a := pts
   [[⟨1125899906842624, 0, 1125899906842624⟩],
   [⟨562949953421312, 0, 562949953421312⟩, ⟨-528999917101780, -192540223754334, 562949953421314⟩],
   [⟨281474976710656, 0, 281474976710656⟩, ⟨-215622341786244, -373468851220752, 431244683572485⟩, ⟨215622341786241, -180928627466418, 281474976710657⟩],
   [⟨140737488355328, 0, 140737488355328⟩, ⟨-2, -277198739343585, 277198739343586⟩, ⟨0, 96270111877169, 96270111877169⟩, ⟨107811170893120, -90464313733209, 140737488355328⟩]]
  z := pts
   [[⟨-264499958550890, -96270111877167, 0⟩],
   [⟨48877616764646, -277198739343585, 0⟩, ⟨-140737488355328, 243764480361061, 0⟩],
   [⟨215622341786241, -180928627466418, 0⟩, ⟨-140737488355329, -243764480361062, 0⟩, ⟨281474976710656, 0, 0⟩]]
  w := values [268435456, 378943951, 545761115, 579871184]
  v := fun _ _ => 32
  q := nums
   [[2, 66],
   [2, 34, 35],
   [2, 18, 27, 19]]

private theorem s2a1_ok : s2a1.accept 2 0 29127 1 0 9 = true := by
  decide +kernel

theorem s2a1_tested : ∃ b : ℕ, b < 2^17 ∧
    (2 : ℤ)^17 ∣ 1 + b*3^2 ∧ Tested 2 0 b (2^0 * (1 : ℝ) / 3^2) 0 := by
  refine ⟨29127, by decide, by decide, ?_⟩
  convert Receipt.sound s2a1_ok using 1 <;> norm_num

private def s2a2 : Receipt where
  n := 2
  M := 1125899906842624
  K := 268435456
  a := pts
   [[⟨1125899906842624, 0, 1125899906842624⟩],
   [⟨562949953421312, 0, 562949953421312⟩, ⟨431244683572484, 361857254932832, 562949953421312⟩],
   [⟨281474976710656, 0, 281474976710656⟩, ⟨-48877616764648, 84658515589249, 97755233529295⟩, ⟨48877616764645, -277198739343586, 281474976710657⟩]]
  z := pts
   [[⟨215622341786242, 180928627466416, 0⟩],
   [⟨-264499958550890, -96270111877167, 0⟩, ⟨-140737488355329, -243764480361062, 0⟩]]
  w := values [268435456, 378943951, 545761115]
  v := fun _ _ => 32
  q := nums
   [[2, 66],
   [2, 34, 34]]

private theorem s2a2_ok : s2a2.accept 2 1 29127 2 0 9 = true := by
  decide +kernel

theorem s2a2_tested : ∃ b : ℕ, b < 2^17 ∧
    (2 : ℤ)^17 ∣ 1 + b*3^2 ∧ Tested 2 1 b (2^1 * (1 : ℝ) / 3^2) 0 := by
  refine ⟨29127, by decide, by decide, ?_⟩
  convert Receipt.sound s2a2_ok using 1 <;> norm_num

private def s2a4 : Receipt where
  n := 4
  M := 1125899906842624
  K := 268435456
  a := pts
   [[⟨1125899906842624, 0, 1125899906842624⟩],
   [⟨562949953421312, 0, 562949953421312⟩, ⟨97755233529294, 554397478687168, 562949953421311⟩],
   [⟨281474976710656, 0, 281474976710656⟩, ⟨264499958550889, 458127366810000, 528999917101777⟩, ⟨-264499958550888, -96270111877168, 281474976710656⟩],
   [⟨140737488355328, 0, 140737488355328⟩, ⟨-1, 180928627466416, 180928627466417⟩, ⟨-1, -277198739343586, 277198739343587⟩, ⟨-132249979275444, -48135055938584, 140737488355328⟩],
   [⟨70368744177664, 0, 70368744177664⟩, ⟨12219404191161, 21164628897311, 24438808382323⟩, ⟨-78344393828884, -183831526538398, 199829612905228⟩, ⟨-66124989637723, -162666897641085, 175593376420537⟩, ⟨-66124989637722, -24067527969292, 70368744177664⟩]]
  z := pts
   [[⟨48877616764647, 277198739343584, 0⟩],
   [⟨215622341786242, 180928627466416, 0⟩, ⟨-140737488355328, 243764480361061, 0⟩],
   [⟨-264499958550890, -96270111877167, 0⟩, ⟨-140737488355329, -243764480361062, 0⟩, ⟨281474976710656, 0, 0⟩],
   [⟨48877616764646, -277198739343585, 0⟩, ⟨-140737488355328, 243764480361061, 0⟩, ⟨281474976710656, 0, 0⟩, ⟨281474976710656, 0, 0⟩]]
  w := values [268435456, 378943951, 545761115, 579871184, 616113133]
  v := fun _ _ => 32
  q := nums
   [[2, 66],
   [2, 34, 34],
   [2, 18, 33, 18],
   [2, 10, 13, 18, 10]]

private theorem s2a4_ok : s2a4.accept 2 2 29127 4 0 9 = true := by
  decide +kernel

theorem s2a4_tested : ∃ b : ℕ, b < 2^17 ∧
    (2 : ℤ)^17 ∣ 1 + b*3^2 ∧ Tested 2 2 b (2^2 * (1 : ℝ) / 3^2) 0 := by
  refine ⟨29127, by decide, by decide, ?_⟩
  convert Receipt.sound s2a4_ok using 1 <;> norm_num

theorem first_low (h : LowCover 3) : LowCover 1 := by
  intro s hs ht u hu hdisc a ha ho he hx
  rcases le_or_gt 3 s with h₃ | h₃
  · exact h s h₃ ht u hu hdisc a ha ho he hx
  have hu' : u ≤ 2 := by
    by_contra! hl
    have hp : (2:ℕ)^4 ≤ 3^2 := by
      refine le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ u+1)) ?_
      exact (le_mul_of_one_le_right (Nat.zero_le ((2:ℕ)^(u+1))) ha).trans
        (he.trans (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)))
    exact absurd hp (by decide)
  obtain ⟨k,hk⟩ := ho
  interval_cases s <;> interval_cases u <;> norm_num at he
  · have : a = 1 := by omega
    rw [this]
    exact ⟨87381, by decide, by decide, s1a1, s1a1_ok⟩
  · omega
  · omega
  · have : a = 1 := by omega
    rw [this]
    exact ⟨29127, by decide, by decide, s2a1, s2a1_ok⟩
  · have : a = 1 := by omega
    rw [this]
    exact ⟨29127, by decide, by decide, s2a2, s2a2_ok⟩
  · have : a = 1 := by omega
    rw [this]
    exact ⟨29127, by decide, by decide, s2a4, s2a4_ok⟩

theorem finite_cover (h₀ : LowCover 3) (h₁ : HighCover) : ArcCover :=
  arc_cover (first_low h₀) h₁

end CollatzLocal.Narrow.ArcInteger
end
