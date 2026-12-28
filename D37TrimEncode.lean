module
public import D37TrimResolve
public import D37TrimMachine
public import D37TrimEntry
public import D37CurvatureLiteProfiles

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Trim
open Finset _root_.CollatzLocal.Narrow.LiftReplay Bellman
open scoped Pointwise
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

def Measured (p : ℕ) : Prop :=
  ∀ i : ℕ, i=1 ∨ i=2 → ∀ a < 3^(Lite.degree p),
    ∃ (D y : ℕ) (c : ℤ) (R : ℕ → ℕ → Prop), (y=1 ∨ y=2) ∧
      Gauss.Expands (Gauss.shift ((Lite.shift p : ℝ)/512))
        (range (2^(Lite.mWidth (Lite.old p)))) R ∧
      ∀ X < 2^(Lite.mWidth (Lite.old p)), ∀ Y < 2^(Lite.mWidth (Lite.old p)), R X Y →
        ∃ (H : ℕ) (v : ℤ), Readings (Lite.degree p) (i+3*a) y D
          (clock p) ((Lite.model p).copies id) H ∧
          (H:ℤ)+3^(Lite.degree p+1)*v=c ∧
          (2:ℤ)^36*v ≡ (Y:ℤ)-X [ZMOD (3:ℤ)^(Lite.old p-1)]



private theorem align_digits {D y : ℕ} (hy : y=1 ∨ y=2) (p : ℕ) :
    ∃ (A : ℕ) (digit : ℕ → ℕ), D ≤ A ∧ (∀ j, clock p j ≤ A) ∧
      (∀ j, digit j = 1 ∨ digit j = 2) ∧
      ∀ j, 2^(A-clock p j)*digit j ≡ 2^(A-D)*y [MOD 3] := by
  let A := D+6210
  let cost := fun i => Nat.casesOn (motive:=fun _ => ℕ) i 0 (clock p)
  have hD : D ≤ A := Nat.le_add_right _ _
  have hL (j) : clock p j ≤ A := by
    unfold clock Lite.lag A
    omega
  have hC (i) : cost i ≤ A := by
    cases i with
    | zero => exact Nat.zero_le _
    | succ j => exact hL j
  obtain ⟨d,hd,hc,_⟩ := digit_compat hD hC (Nat.zero_le _) hy
  exact ⟨A,fun j => d (j+1),hD,hL,fun j => hd (j+1),fun j => hc (j+1)⟩

private theorem reference {u t a v c : ℤ} (r e : ℕ)
    (h : (2:ℤ)^e*u + 3^(r+1)*t = a)
    (he : u+3^(r+1)*v=c) :
    (a-2^e*c)/3^(r+1) + 2^e*v = t := by
  have hh : a - 2^e*c = 3^(r+1)*(t-2^e*v) := by rw [← h,← he]; ring
  rw [hh,Int.mul_ediv_cancel_left _ (by positivity),sub_add_cancel]

theorem measured_encoded {p : ℕ} (hn : 0 < Lite.old p)
    (h : Measured p) : Encoded p := by
  intro i hi a ha
  obtain ⟨D,y,c,R,hy,hr,hmove⟩ := h i hi a ha
  obtain ⟨A,digit,hD,hL,hdig,hc⟩ := align_digits (D:=D) hy p
  let n := Lite.old p
  let r := Lite.degree p
  let E := A-D
  let slots := (Lite.model p).copies id
  let val := (slots.map fun j => (2:ℤ)^A*(↑(i+3*a)) -
    3^r*(2^(A-clock p j) * digit j)).sum
  let K := (val-2^E*c)/3^(r+1)
  let b := ((2 : RingAt n)^A)⁻¹
  have hb : (2:RingAt n)^A*b=1 := ZMod.mul_inv_of_unit _ (two_unit n A)
  have hb' : IsUnit b := ⟨⟨b, 2^A, (mul_comm _ _).trans hb, hb⟩,rfl⟩
  let r₀ := ((2:RingAt n)^36)⁻¹
  have hr₀ : (2:RingAt n)^36*r₀=1 := ZMod.mul_inv_of_unit _ (two_unit n 36)
  have hr₁ : IsUnit r₀ := ⟨⟨r₀,2^36,(mul_comm _ _).trans hr₀,hr₀⟩,rfl⟩
  refine ⟨digit,hdig,R,b*2^E*r₀,b*K,(hb'.mul (two_unit n E)).mul hr₁,hr,?_⟩
  intro X hX Y hY hxy
  obtain ⟨H,v,hH,he,hv⟩ := hmove X hX Y hY hxy
  obtain ⟨t,ht,ht'⟩ := hH.writes hD hL hc
  have hw : Writes r i a A (clock p) digit slots (K+2^E*v) := by
    rw [show K+2^E*v=t from reference r E ht' he]
    exact ht
  have hm := hw.mem hn b hb
  have hmt : (2:RingAt n)^36*(v:RingAt n) = (Y:RingAt n)-X := by
    have ht := (ZMod.intCast_eq_intCast_iff ((2:ℤ)^36*v) ((Y:ℤ)-X) (Route.P n)).mpr (by
      unfold Route.P
      push_cast
      exact hv)
    simp only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_sub,Int.cast_natCast] at ht
    exact ht
  have htt : (v:RingAt n) = r₀*((Y:RingAt n)-X) := by
    rw [← hmt,← mul_assoc,mul_comm r₀,hr₀,one_mul]
  rw [Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,htt,mul_add,
    ← mul_assoc b,← mul_assoc] at hm
  simpa only [pile,slots,r,n,Profile.copies,List.map_append,List.map_replicate,id_eq]
    using hm


#print axioms measured_encoded


open Opening
def Scene (m : ℕ) (cost : ℕ → ℕ) : Prop :=
  ∀ x : ℕ, ¬3 ∣ x → ∃ e y C U : ℕ,
    38 ≤ e ∧ e ≤ 57 ∧ 186 ≤ U ∧ (y=1 ∨ y=2) ∧
      Available x y m e U cost ∧ Pairs60 x y m e U C

theorem scene {m : ℕ} {cost : ℕ → ℕ} (hm : 584 ≤ m) : Scene m cost := by
  intro x hx
  obtain ⟨e,y,C,U,he,he',hu,hy,top,pair⟩ := terminal x m hx (by omega)
  refine ⟨e,y,C,U,he,he',hu,hy,⟨(close10 hx hm he).mono hu,?_,
    (close8 hx (by omega) he).mono hu,?_⟩,pair⟩
  · apply CanClose.mono (B:=186) _ hu
    intro j b hl w hw ho
    have h := Header.close13_mid hx hw rfl ho (by omega : m-164+185 ≤ m+e) hl y
    rwa [Nat.sub_add_cancel (by omega : 164 ≤ m)] at h
  · intro j b hl w hw ho
    exact top b _ w hw ho hl

def Good (p i : ℕ) (bs : List Part) : Prop :=
  1 ≤ i ∧ i ≤ 133 ∧ 0 < Lite.old p ∧ 584 ≤ width p ∧ 0 < Strategy.target i ∧
  (3 ≤ Lite.num p 0 ∨ (Lite.num p 0 = 2 ∧ Lite.num p 1 = 1)) ∧
  (Pass.motion p).length ≤ 6 ∧
  frames bs = frames (Strategy.parts i) ∧
  Bellman.Fits (width p) (Lite.shift p) (Strategy.target i) 0 bs ∧
  Ordered p (width p) 0 0 10 bs

theorem Good.encoded {p i : ℕ} {bs : List Part} (h : Good p i bs) : Encoded p := by
  obtain ⟨h₁,h₂,hn,hm,ht,hs,hl,he,hf,ho⟩ := h
  have game := Strategy.game i h₁ h₂
  rw [← he] at game
  have hp : (0::0::Pass.motion p).Perm ((Lite.model p).copies id) := by
    rw [Pass.head_row p hs]
    exact List.Perm.cons _ (List.Perm.cons _ (List.perm_append_comm
      (l₁:=Pass.lows p) (l₂:=[Pass.lead p])))
  have hw : Lite.mWidth (Lite.old p) = 36 + width p := by unfold width at hm ⊢;omega
  have hc : 60 ≤ clock p 0 := Nat.le_add_right _ _
  apply measured_encoded hn
  intro z hz a _
  have hx : ¬ 3 ∣ z+3*a := by omega
  obtain ⟨e,y,C,U,_,he',_,hy,hh,hd⟩ := Trim.scene (cost:=clock p) hm _ hx
  obtain ⟨c,R,hr,hmv⟩ := Trim.exact_motion hn hw (by positivity) hc hp hd
    (Trim.realizes Bellman.angular hl ho hf ht game _ _ _ _ he' hh)
  exact ⟨_,y,c,R,hy,hr,hmv⟩

#print axioms scene
#print axioms Good.encoded

end CollatzLocal.Narrow.DensityRoute.Port.Trim
end
