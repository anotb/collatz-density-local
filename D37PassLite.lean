module
public import D37LiteGeom
public import Level.Five.GateNarrowLiftFrame
public import Level.Five.GateNarrowCompactClose

/-! A common change of scale for the rank-thirteen opening. The slot order
may depend on the displacement, but its multiplicities must be unchanged. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Pass
open Finset _root_.CollatzLocal.Narrow.LiftReplay

def Measured (p : ℕ) : Prop :=
  ∀ i : ℕ, i=1 ∨ i=2 → ∀ a < 3^(Lite.degree p),
    ∃ (D y : ℕ) (c : ℤ) (R : ℕ → ℕ → Prop), (y=1 ∨ y=2) ∧
      Gauss.Expands (Gauss.shift ((Lite.shift p : ℝ)/512))
        (range (2^(Lite.mWidth (Lite.old p)))) R ∧
      ∀ X < 2^(Lite.mWidth (Lite.old p)), ∀ Y < 2^(Lite.mWidth (Lite.old p)), R X Y →
        ∃ H : ℕ, Readings (Lite.degree p) (i+3*a) y D
          (Lite.clock p) ((Lite.model p).copies id) H ∧
          (H:ℤ)+3^(Lite.degree p+1)*((Y:ℤ)-X)=c


theorem slots_perm {p i a y D H : ℕ} {s : List ℕ}
    (h : Readings (Lite.degree p) (i+3*a) y D (Lite.clock p) s H)
    (hp : s.Perm ((Lite.model p).copies id)) :
    Readings (Lite.degree p) (i+3*a) y D (Lite.clock p) ((Lite.model p).copies id) H :=
  h.perm hp

private theorem align_digits {D y : ℕ} (hy : y=1 ∨ y=2) (p : ℕ) :
    ∃ (A : ℕ) (digit : ℕ → ℕ), D ≤ A ∧ (∀ j, Lite.clock p j ≤ A) ∧
      (∀ j, digit j = 1 ∨ digit j = 2) ∧
      ∀ j, 2^(A-Lite.clock p j)*digit j ≡ 2^(A-D)*y [MOD 3] := by
  let A := D+6210
  let cost := fun i => Nat.casesOn (motive:=fun _ => ℕ) i 0 (Lite.clock p)
  have hD : D ≤ A := Nat.le_add_right _ _
  have hL (j) : Lite.clock p j ≤ A := by
    unfold Lite.clock Lite.rank Lite.lag A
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
    (h : Measured p) : Lite.Encoded p := by
  intro i hi a ha
  obtain ⟨D,y,c,R,hy,hr,hmove⟩ := h i hi a ha
  obtain ⟨A,digit,hD,hL,hdig,hc⟩ := align_digits (D:=D) hy p
  let n := Lite.old p
  let r := Lite.degree p
  let E := A-D
  let slots := (Lite.model p).copies id
  let val := (slots.map fun j => (2:ℤ)^A*(↑(i+3*a)) -
    3^r*(2^(A-Lite.clock p j) * digit j)).sum
  let K := (val-2^E*c)/3^(r+1)
  let b := ((2 : RingAt n)^A)⁻¹
  have hb : (2:RingAt n)^A*b=1 := ZMod.mul_inv_of_unit _ (two_unit n A)
  have hb' : IsUnit b := ⟨⟨b, 2^A, (mul_comm _ _).trans hb, hb⟩,rfl⟩
  refine ⟨digit,hdig,R,b*2^E,b*K,hb'.mul (two_unit n E),hr,?_⟩
  intro X hX Y hY hxy
  obtain ⟨H,hH,he⟩ := hmove X hX Y hY hxy
  obtain ⟨t,ht,ht'⟩ := hH.writes hD hL hc
  have hw : Writes r i a A (Lite.clock p) digit slots (K+2^E*((Y:ℤ)-X)) := by
    rw [show K+2^E*((Y:ℤ)-X)=t from reference r E ht' he]
    exact ht
  have hm := hw.mem hn b hb
  rw [Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_sub,
    Int.cast_natCast,Int.cast_natCast,mul_add,← mul_assoc] at hm
  simpa only [Lite.pile,slots,r,n,Profile.copies,List.map_append,List.map_replicate,id_eq]
    using hm

#print axioms slots_perm
#print axioms measured_encoded
end CollatzLocal.Narrow.DensityRoute.Port.Pass
end
