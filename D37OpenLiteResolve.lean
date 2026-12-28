module
public import D37OpenLite
public import D37PassLite
public import D37HeaderLite
public import Level.Five.GateNarrowLiftShort
public import Level.Five.GateNarrowProfileCyclic
public import Mathlib.Data.Int.ModEq
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Opening
open Finset _root_.CollatzLocal.Fold CollatzPosDens.Level.FixedTime LiftReplay

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192


variable {x y m e U : ℕ} {cost : ℕ → ℕ} {slots : List ℕ}

def Displaced (x y m e U : ℕ) (cost : ℕ → ℕ) (slots : List ℕ) (i j : ℕ) : Prop :=
  ∃ H, Readings 13 x y (m+e) cost slots H ∧
    H ≤ (2^m*3^14)*(6*U) ∧ j ≡ i+H [MOD 2^m]

def flip (m i : ℕ) := (2^m*3^14 - 3^14*i)%2^m

theorem flip_spec {i : ℕ} (hi : i < 2^m) : flip m i + 3^14*i ≡ 0 [MOD 2^m] := by
  have hl : 3^14*i ≤ 2^m*3^14 := (Nat.mul_le_mul_left _ hi.le).trans_eq (mul_comm _ _)
  refine ((Nat.mod_modEq _ _).add_right _).trans ?_
  rw [Nat.sub_add_cancel hl]
  exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)

theorem flip_injective (m : ℕ) : Set.InjOn (flip m) ↑(range (2^m)) := by
  intro i hi j hj he
  have h := (flip_spec (mem_range.mp hi)).trans (flip_spec (mem_range.mp hj)).symm
  rw [he] at h
  have hu := Nat.ModEq.cancel_left_of_coprime
    (((show Nat.Coprime 2 3 by decide).pow_left m).pow_right 14) (h.add_left_cancel' _)
  exact hu.eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)

theorem flip_expand {F : ℝ → ℝ} {R : ℕ → ℕ → Prop}
    (h : Gauss.Expands F (range (2^m)) R) :
    Gauss.Expands F (range (2^m)) (fun i j => R (flip m i) (flip m j)) := by
  have hs : (range (2^m)).image (flip m) ⊆ range (2^m) := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.mod_lt _ (by positivity))
  have he := eq_of_subset_of_card_le hs (le_of_eq (card_image_of_injOn (flip_injective m)).symm)
  intro A ha B hb hr
  have hg := h _ ((image_mono (flip m) ha).trans hs) _ ((image_mono (flip m) hb).trans hs) (by
    intro i hi j hj hR
    obtain ⟨a,ha',rfl⟩ := mem_image.mp hi
    rw [← he] at hj
    obtain ⟨b,hb',rfl⟩ := mem_image.mp hj
    exact mem_image_of_mem _ (hr a ha' b hb' hR))
  rw [card_image_of_injOn ((flip_injective _).mono (by exact_mod_cast ha)),
      card_image_of_injOn ((flip_injective _).mono (by exact_mod_cast hb))] at hg
  exact hg

theorem flip_move {i j H : ℕ} (hi : i < 2^m) (hj : j < 2^m)
    (h : flip m j ≡ flip m i + H [MOD 2^m]) :
    (H:ℤ) + 3^14*((j:ℤ)-i) ≡ 0 [ZMOD (2:ℤ)^m] := by
  have hh : H + 3^14*j ≡ 3^14*i [MOD 2^m] := by
    apply Nat.ModEq.add_left_cancel' (flip m i)
    rw [← add_assoc]
    exact ((h.symm.add_right _).trans (flip_spec hj)).trans (flip_spec hi).symm
  have he := Int.natCast_modEq_iff.mpr hh
  push_cast at he
  rw [mul_sub,← add_sub_assoc]
  exact Int.modEq_zero_iff_dvd.mpr (Int.modEq_iff_dvd.mp he.symm)

def correctionBase (x y m e k : ℕ) : ℤ :=
  let M := (2:ℤ)^m
  let Q := (3:ℤ)^14
  let u := (2^m:ℕ).gcdA (3^14)
  M * ((u*((k:ℤ)*((2:ℤ)^(m+e)*x)-(k:ℤ)*((3:ℤ)^13*y))) % Q)

theorem base_bounds (x y m e k : ℕ) :
    0 ≤ correctionBase x y m e k ∧ correctionBase x y m e k < (2:ℤ)^m*3^14 := by
  unfold correctionBase
  dsimp only
  exact ⟨mul_nonneg (by positivity) (Int.emod_nonneg _ (by positivity)),
    mul_lt_mul_of_pos_left (Int.emod_lt_of_pos _ (by positivity)) (by positivity)⟩

theorem base_mod {H : ℕ} (h : Readings 13 x y (m+e) cost slots H) (v : ℤ)
    (hv : (H:ℤ)+3^14*v ≡ 0 [ZMOD (2:ℤ)^m]) :
    correctionBase x y m e slots.length ≡ (H:ℤ)+3^14*v [ZMOD (2:ℤ)^m*3^14] := by
  apply (Int.modEq_and_modEq_iff_modEq_mul (m:=(2:ℤ)^m) (n:=(3:ℤ)^14) (by
    simpa using (((show Nat.Coprime 2 3 by decide).pow_left m).pow_right 14))).mp
  constructor
  · exact (Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).trans hv.symm
  · have hc := h.modEq
    have he := Int.natCast_modEq_iff.mpr hc
    have hu := Int.gcd_a_modEq (2^m) (3^14)
    rw [show Nat.gcd (2^m) (3^14) = 1 from
      (((show Nat.Coprime 2 3 by decide).pow_left m).pow_right 14).gcd_eq_one] at hu
    push_cast at he hu
    have hv' : (slots.length:ℤ)*((2:ℤ)^(m+e)*x) - (slots.length:ℤ)*((3:ℤ)^13*y) ≡
        H [ZMOD (3:ℤ)^14] := by
      apply Int.ModEq.add_right_cancel' ((slots.length:ℤ)*((3:ℤ)^13*y))
      rw [sub_add_cancel]
      exact he.symm
    unfold correctionBase
    dsimp only
    refine ((Int.mod_modEq _ _).mul_left _).trans ?_
    rw [← mul_assoc]
    have ht := hu.mul_right ((slots.length:ℤ)*((2:ℤ)^(m+e)*x)-(slots.length:ℤ)*((3:ℤ)^13*y))
    rw [one_mul] at ht
    exact (ht.trans hv').trans Int.modEq_add_fac_self.symm

private theorem choose_t {M base W : ℤ} {B : ℕ} (hm : 0 < M)
    (hb : 0 ≤ base) (hb' : base < M)
    (hw : -M < W) (hw' : W < M*(B+1)) (he : base ≡ W [ZMOD M]) :
    ∃ t : ℕ, t ≤ B+1 ∧ W + M*t = base + M*B := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp he
  have hl : -1 ≤ k := by
    by_contra! hh
    have := mul_le_mul_of_nonneg_left (show k ≤ -2 by omega) hm.le
    linarith only [hk,hw,hb',this]
  have hu : k ≤ ↑B := by
    by_contra! hh
    have := mul_le_mul_of_nonneg_left (show (B:ℤ)+1 ≤ k by omega) hm.le
    linarith only [hk,hw',hb,this]
  refine ⟨((B:ℤ)-k).toNat,by omega,?_⟩
  rw [Int.toNat_of_nonneg (by omega)]
  linarith only [hk]

theorem carry_position {i j H : ℕ} (hi : i < 2^m) (hj : j < 2^m)
    (h : Readings 13 x y (m+e) cost slots H)
    (hu : H ≤ (2^m*3^14)*(6*U)) (hd : flip m j ≡ flip m i + H [MOD 2^m]) :
    ∃ t : ℕ, t ≤ 6*U+1 ∧
      ((H:ℤ)+3^14*((j:ℤ)-i)) + 2^m*3^14*t =
        correctionBase x y m e slots.length + (2:ℤ)^m*3^14*(6*U:ℕ) := by
  obtain ⟨hb,hb'⟩ := base_bounds x y m e slots.length
  apply choose_t (by positivity) hb hb' _ _ (base_mod h _ (flip_move hi hj hd))
  · have h' : (i:ℤ) < (2:ℤ)^m := by exact_mod_cast hi
    linarith only [h', Int.natCast_nonneg H, Int.natCast_nonneg j]
  · have h' : (j:ℤ) < (2:ℤ)^m := by exact_mod_cast hj
    have hu' : (H:ℤ) ≤ (2:ℤ)^m*3^14*(6*U:ℕ) := by exact_mod_cast hu
    linarith only [h',hu',Int.natCast_nonneg i]

def Pairs (x y m e U C : ℕ) : Prop :=
  ∀ t : ℕ, t ≤ 6*U+26 →
    ∃ H K, Slot 13 x y (m+e) 78 H ∧ Slot 13 x y (m+e) 78 K ∧ H+K = C + (2^m*3^14)*t

theorem widen {D L L' H : ℕ} (h : Slot 13 x y D L H) (hl : L ≤ L') :
    Slot 13 x y D L' H := by
  obtain ⟨hm,b,w,hw,hb,hr,he⟩ := h
  exact ⟨hm,b,w,hw,hb.trans hl,hr,he⟩

theorem exact_motion {C : ℕ} {out : List ℕ} {F : ℝ → ℝ}
    (hclock : 78 ≤ cost 0) (hp : (0::0::slots).Perm out)
    (corr : Pairs x y m e U C)
    (h : Gauss.Expands F (range (2^m)) (Displaced x y m e U cost slots)) :
    ∃ (c : ℤ) (R : ℕ → ℕ → Prop),
      Gauss.Expands F (range (2^m)) R ∧
      ∀ i < 2^m, ∀ j < 2^m, R i j →
        ∃ H : ℕ, Readings 13 x y (m+e) cost out H ∧
          (H:ℤ)+3^14*((j:ℤ)-i)=c := by
  refine ⟨(C:ℤ)+correctionBase x y m e slots.length+(2:ℤ)^m*3^14*(6*U:ℕ),
    _,flip_expand h,?_⟩
  intro i hi j hj hmove
  obtain ⟨H,hr,hu,hd⟩ := hmove
  obtain ⟨t,ht,he⟩ := carry_position hi hj hr hu hd
  obtain ⟨A,B,ha,hb,hab⟩ := corr t (by omega)
  have hr' : Readings 13 x y (m+e) cost (0::0::slots) (A+(B+H)) :=
    .cons (widen ha hclock) (.cons (widen hb hclock) hr)
  refine ⟨_,hr'.perm hp,?_⟩
  have he' := congrArg (fun n : ℕ => (n:ℤ)) hab
  push_cast at he' he ⊢
  linarith only [he,he']

#print axioms flip_expand
#print axioms carry_position
#print axioms exact_motion


/-- Four deadlines with the same upper bound per completed row. -/
structure Available (x y m e U : ℕ) (cost : ℕ → ℕ) : Prop where
  short : CanClose x y m e (m-584) 10 U cost
  middle : CanClose x y m e (m-164) 9 U cost
  long : CanClose x y m e (m-64) 8 U cost
  top : CanClose x y m e m 5 U cost

def Scene (m : ℕ) (cost : ℕ → ℕ) : Prop :=
  ∀ x : ℕ, ¬3 ∣ x → ∃ e y C U : ℕ,
    38 ≤ e ∧ e ≤ 57 ∧ 186 ≤ U ∧ (y=1 ∨ y=2) ∧
      Available x y m e U cost ∧ Pairs x y m e U C

def Resolves (p : ℕ) (s : List ℕ) : Prop :=
  ∀ x y e U : ℕ, ¬3 ∣ x → 38 ≤ e → e ≤ 57 → 186 ≤ U → (y=1 ∨ y=2) →
    Available x y (Lite.mWidth (Lite.old p)) e U (Lite.clock p) →
    Gauss.Expands (Gauss.shift ((Lite.shift p : ℝ)/512)) (range (2^(Lite.mWidth (Lite.old p))))
      (Displaced x y (Lite.mWidth (Lite.old p)) e U (Lite.clock p) s)

theorem physical_lite {p : ℕ} (s : List ℕ)
    (scene : Scene (Lite.mWidth (Lite.old p)) (Lite.clock p))
    (hp : (0::0::s).Perm ((Lite.model p).copies id))
    (hL : 78 ≤ Lite.clock p 0)
    (motion : Resolves p s) : Pass.Measured p := by
  intro i hi a _
  have hx : ¬ 3 ∣ i+3*a := by omega
  obtain ⟨e,y,C,U,he,he',hu,hy,hh,hc⟩ := scene _ hx
  obtain ⟨c,R,hr,h⟩ := exact_motion hL hp hc (motion _ _ _ _ hx he he' hu hy hh)
  exact ⟨_,y,c,R,hy,hr,h⟩

theorem scene (avail : Header.Terminal) (hm : 584 ≤ m) : Scene m cost := by
  intro x hx
  obtain ⟨e,y,C,U,he,he',hu,hy,top,pair⟩ := avail x m hx (by omega)
  refine ⟨e,y,C,U,he,he',hu,hy,⟨(close10 hx hm he).mono hu,?_,
    (close8 hx (by omega) he).mono hu,?_⟩,pair⟩
  · apply CanClose.mono (B:=186) _ hu
    intro j b hl w hw ho
    have h := Header.close13_mid hx hw rfl ho (by omega : m-164+185 ≤ m+e) hl y
    rwa [Nat.sub_add_cancel (by omega : 164 ≤ m)] at h
  · intro j b hl w hw ho
    exact top b _ w hw ho hl

#print axioms scene
#print axioms physical_lite

end CollatzLocal.Narrow.DensityRoute.Port.Opening
end
