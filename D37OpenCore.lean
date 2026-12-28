module
public import D37HeaderShape
public import D37StageBase
public import Level.Five.GateNarrowLiftAdvance

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Opening
open Finset _root_.CollatzLocal.Five _root_.CollatzLocal.Fold CollatzPosDens.Level.FixedTime

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

variable {q R C k b d x y : ℕ} {G : Finset ℕ}

def Cell (G : Finset ℕ) (q k b d : ℕ) : Prop :=
  Deficit G (q + 50) (13*k) (78*k+12*b) d

theorem Cell.mono {b' d' : ℕ} (h : Cell G q k b d)
    (hb : b ≤ b') (hd : d' ≤ d) : Cell G q k b' d' :=
  Deficit.mono h (by omega) (by omega) hd

theorem Cell.empty (G : Finset ℕ) (q k b : ℕ) : Cell G q k b 0 :=
  Deficit.zero _ _ _ _

theorem Cell.inherit (h : Cell G q k b d) : Cell G q (k+1) b d :=
  Deficit.inherit h (by omega) (by omega) (by omega) le_rfl

theorem physical {w : BWord} (hx : 0 < x) (hy : y < 3^q)
    (hm : numerator w + 3 ^ ones w * y ≡ 2 ^ w.length * x [MOD 3 ^ (q + ones w)]) :
    BValid (x : ℚ) w ∧ 0 < clockSrc x w ∧ clockSrc x w % 3 ^ q = y := by
  obtain ⟨a,ha⟩ := Nat.modEq_iff_dvd.mp hm
  have hz : (2:ℚ)^w.length*x - (numerator w + (3:ℚ)^ones w*y) =
      (3:ℚ)^(q+ones w) * a := by exact_mod_cast ha
  have hs : (3:ℚ)^ones w * bsrc w x + numerator w = (2:ℚ)^w.length*x := by
    have eq := congrArg (fun u : ℚ => (2 : ℚ)^w.length * u) (affine_identity w x)
    rw [numerator_id]
    rw [bwt,mul_add,← mul_assoc,mul_div_cancel₀ _ (by positivity)] at eq
    exact eq.symm
  have hz' : bsrc w x = ((y : ℤ) + 3 ^ q * a : ℤ) := by
    apply mul_left_cancel₀ (by positivity : (3:ℚ) ^ ones w ≠ 0)
    push_cast
    rw [pow_add] at hz
    rw [← hs] at hz
    linear_combination hz
  have hv := bvalid_iff_exists_int.mpr (show ∃ z : ℤ, bsrc w x = z from ⟨_,hz'⟩)
  have hp := bsrc_pos_of_valid (n:=(x : ℤ)) (v:=w) (by omega) (by simpa using hv)
  push_cast at hp
  rw [clockSrc_eq hx hv] at hp hz'
  have hm' : y ≡ clockSrc x w [MOD 3^q] := by
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨a, ?_⟩
    have hc : (clockSrc x w : ℤ) = y + 3^q * a := by exact_mod_cast hz'
    rw [hc]
    push_cast
    ring
  exact ⟨hv,by exact_mod_cast hp,(show clockSrc x w % 3^q = y % 3^q from hm'.symm).trans
    (Nat.mod_eq_of_lt hy)⟩

theorem route (h : Routed G q R C x) (hx : 0 < x) :
    ∃ w : BWord, w.length = C ∧ ones w = R ∧ BValid (x:ℚ) w ∧
      0 < clockSrc x w ∧ clockSrc x w % 3^q ∈ G := by
  obtain ⟨w,rfl,rfl,z,hz,hb,hm⟩ := h
  obtain ⟨a,b,c⟩ := physical hx hb hm
  exact ⟨w,rfl,rfl,a,b,c.symm ▸ hz⟩

noncomputable def failures (G : Finset ℕ) (q R C i : ℕ) : Finset ℕ := by
  classical
  exact ((range (3^(q+R-1))).filter
    (fun X => ¬ Routed G q R C (i+3*X))).image (fun X => i+3*X)

theorem failures_card (G : Finset ℕ) (q R C i : ℕ) :
    (failures G q R C i).card ≤ bad G q R C i := by
  classical
  exact card_image_le

theorem failures_sub (G : Finset ℕ) (q R C : ℕ) (hq : 0 < q) {i : ℕ} (hi : i < 3) :
    failures G q R C i ⊆ range (3^(q+R)) := by
  classical
  intro a ha
  obtain ⟨X,hX,rfl⟩ := mem_image.mp ha
  have := mem_range.mp (mem_filter.mp hX).1
  have he : 3^(q+R) = 3 * 3^(q+R-1) := by
    rw [← pow_succ', show q+R-1+1 = q+R by omega]
  rw [mem_range, he]
  omega

theorem route_outside (G : Finset ℕ) (q R C : ℕ) (hq : 0 < q)
    (hx : ¬3 ∣ x) (ho : x % 3^(q+R) ∉ failures G q R C 1 ∪ failures G q R C 2) :
    Routed G q R C x := by
  classical
  let t := x % 3^(q+R)
  have he : 3^(q+R) = 3 * 3^(q+R-1) := by
    rw [← pow_succ', show q+R-1+1 = q+R by omega]
  have ht : t < 3 * 3^(q+R-1) := he ▸ Nat.mod_lt x (by positivity : 0 < 3^(q+R))
  have hu : t % 3 = x % 3 := by
    unfold t
    rw [he,Nat.mod_mod_of_dvd _ (dvd_mul_right 3 _)]
  have hl : t / 3 < 3^(q+R-1) := by omega
  suffices h : Routed G q R C t from h.congr (Nat.mod_modEq _ _)
  by_contra hn
  have hm : t ∈ failures G q R C (t % 3) := by
    refine mem_image.mpr ⟨t / 3,mem_filter.mpr ⟨mem_range.mpr hl,?_⟩,Nat.mod_add_div _ _⟩
    simpa only [Nat.mod_add_div] using hn
  apply ho
  rcases (show t % 3 = 1 ∨ t % 3 = 2 by omega) with h | h
  · exact mem_union_left _ (h ▸ hm)
  · exact mem_union_right _ (h ▸ hm)

#print axioms physical
#print axioms route_outside

def address : ℕ := 231286882018804460

def Ends (q : ℕ) (good : ℕ → Prop) (x : ℕ) : Prop :=
  ∃ v : BWord, Header.Shape v ∧ ∃ z : ℕ, z < 3^q ∧ z % 3^37 = address ∧
    good z ∧ numerator v + 3^50 * z ≡ 2^1707 * x [MOD 3^(q+50)]

noncomputable def preface (q : ℕ) (good : ℕ → Prop) : Finset ℕ := by
  classical
  exact (range (3^(q+50))).filter (Ends q good)

noncomputable def native (good : ℕ → Prop) := preface 1560 good

theorem mem_preface {x q : ℕ} {good : ℕ → Prop} :
    x ∈ preface q good ↔ x < 3^(q+50) ∧ Ends q good x := by
  classical
  simp only [preface,mem_filter,mem_range]

open Classical in
def toll (good : ℕ → Prop) (q w z : ℕ) : Prop :=
  8192 * #{v ∈ range (3^(1560-q)) | ¬ good (z + 3^q*v)} ≤ w * 3^(1560-q)

def CoarseCell (good : ℕ → Prop) (q w k b d : ℕ) : Prop :=
  Cell (preface q (toll good q w)) q k b d

variable {q w x R C : ℕ} {good : ℕ → Prop}

theorem pre_lift (hq : 37 ≤ q) (hq' : q ≤ 1560)
    (hx : x ∈ preface q (toll good q w)) :
    8192 * #{v ∈ range (3^(1560-q)) | x + 3^(q+50)*v ∉ native good} ≤ w * 3^(1560-q) := by
  classical
  obtain ⟨hu,p,hp,z,hz,hn,ht,he⟩ := mem_preface.mp hx
  obtain ⟨t,ht'⟩ := lift_congruence (1560-q) he
  unfold toll at ht
  refine le_trans (Nat.mul_le_mul_left _ ?_) ht
  apply card_le_card_of_injOn fun v => (t + 2^1707*v)%3^(1560-q)
  · intro v hv
    have hl := Nat.mod_lt (t + 2^1707*v) (by positivity : 0 < 3^(1560-q))
    refine mem_filter.mpr ⟨mem_range.mpr hl,fun hg => (mem_filter.mp hv).2 ?_⟩
    have hv' := lift_lt hu (mem_range.mp (mem_filter.mp hv).1)
    have hz' := lift_lt hz hl
    have hm := ht' v
    rw [← pow_add,show q+50+(1560-q) = 1560+50 by omega] at hv'
    rw [← pow_add,Nat.add_sub_of_le hq'] at hz'
    rw [Nat.add_sub_of_le hq'] at hm
    refine mem_preface.mpr ⟨hv',p,hp,_,hz',?_,hg,hm⟩
    rw [← Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 hq),Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hz,hn]
  · intro a ha b hb e
    exact high_injective 1707 (1560-q) t (mem_filter.mp ha).1 (mem_filter.mp hb).1 e

open Classical in
theorem routed_lift (hq : 37 ≤ q) (hq' : q ≤ 1560)
    (h : Routed (preface q (toll good q w)) (q+50) R C x) :
    8192 * #{v ∈ range (3^(1560-q)) |
      ¬ Routed (native good) (1560+50) R C (x + 3^(q+50+R)*v)} ≤ w * 3^(1560-q) := by
  obtain ⟨p,hp,hr,z,hz,hb,hc⟩ := h
  obtain ⟨t,ht⟩ := lift_congruence (1560-q) hc
  refine le_trans (Nat.mul_le_mul_left _ ?_) (pre_lift hq hq' hz)
  apply card_le_card_of_injOn fun v => (t + 2^C*v)%3^(1560-q)
  · intro v hv
    have hl := Nat.mod_lt (t + 2^C*v) (by positivity : 0 < 3^(1560-q))
    refine mem_filter.mpr ⟨mem_range.mpr hl,fun hg => (mem_filter.mp hv).2 ?_⟩
    have hm := ht v
    rw [show q+50+(1560-q) = 1560+50 by omega] at hm
    exact ⟨p,hp,hr,_,hg,(mem_preface.mp hg).1,hm⟩
  · intro a ha b hb e
    exact high_injective C (1560-q) t (mem_filter.mp ha).1 (mem_filter.mp hb).1 e

#print axioms mem_preface
#print axioms pre_lift
#print axioms routed_lift

end CollatzLocal.Narrow.DensityRoute.Port.Opening
end
