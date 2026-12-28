module
public import D37CarryFloor
public import D37OpenLiteResolve

/-! Reuse the checked dictionary. Its shift occupies two bits, so every
correction uses at most 57+3 positions. -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Trim
open Finset _root_.CollatzLocal.Narrow.LiftReplay
open scoped Pointwise
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

open CollatzPosDens.Level.FixedTime _root_.CollatzLocal.Fold
open _root_.CollatzLocal.Narrow.DensityRoute.Port.Header (upperSlot correction Upper Pairs)
open _root_.CollatzLocal.Narrow.DensityRoute.Port.Header.Five (Prices Row)
def Terminal : Prop :=
  ∀ x m : ℕ, ¬3 ∣ x → 64 ≤ m →
    ∃ e y C U : ℕ, 38 ≤ e ∧ e ≤ 57 ∧ 186 ≤ U ∧ (y=1 ∨ y=2) ∧
      (∀ b L : ℕ, ∀ w : BWord, w.length+b=m → ones w ≤ 5 → m+e ≤ L+b →
        ∃ H, Slot 13 x y (m+e) L H ∧
          H ≡ 2^b*(3^(13-ones w)*numerator w) [MOD 2^m] ∧ H ≤ (2^m*3^14)*U) ∧
      ∀ t : ℕ, t ≤ 6*U+26 →
        ∃ H K, Slot 13 x y (m+e) 60 H ∧ Slot 13 x y (m+e) 60 K ∧
          H+K = C + (2^m*3^14)*t

/-- A pair may be completed by any two words at this common precision. -/
def Dictionary : Prop :=
  ∀ x : ℕ, ¬3 ∣ x → ∃ e b ζ C U : ℕ, 38 ≤ e ∧ e ≤ 57 ∧ e+b ≤ 60 ∧
    (ζ = 1 ∨ ζ = 2) ∧ 186 ≤ U ∧ U ≤ 57000 ∧ Upper (2^e*x) U ∧ Pairs x e b ζ C U

theorem terminal_of_dictionary (data : Dictionary) : Terminal := by
  intro x m hx hm
  obtain ⟨e,b,ζ,C,U,he,he',hb,hζ,hU,hU',hu,hp⟩ := data x hx
  let n := m-b
  have hn : n+b = m := by unfold n;omega
  let y := (2^n*ζ)%3
  have hy : y=1 ∨ y=2 := by
    have h : ¬3 ∣ 2^n*ζ := fun h => (Nat.prime_three.dvd_mul.mp h).elim
      (fun r => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow r))
      (by rcases hζ with rfl|rfl <;> decide)
    unfold y
    omega
  refine ⟨e,y,2^n*C,U,he,he',hU,hy,upperSlot hx he (by omega) hU' hu y,?_⟩
  have make : ∀ w : BWord, w.length = e+b → ones w = 13 →
      numerator w + 3^13*ζ ≡ 2^(e+b)*x [MOD 3^14] →
      Slot 13 x y (m+e) 60 (2^n*numerator w) := by
    intro w hw ho ha
    refine ⟨?_,n,w,by omega,by omega,ho,rfl⟩
    have h : 3^13*y ≡ 3^13*(2^n*ζ) [MOD 3^14] :=
      (Nat.mod_modEq (2^n*ζ) 3).mul_left' (3^13)
    rw [Nat.mul_left_comm] at h
    have h' := ha.mul_left (2^n)
    rw [mul_add,← mul_assoc (2^n) (2^(e+b)),← pow_add,show n+(e+b)=m+e by omega] at h'
    exact (h.add_left _).trans h'
  intro t ht
  obtain ⟨f,g,fl,gl,fo,go,fe,ge,s⟩ := hp t ht
  refine ⟨_,_,make f fl fo fe,make g gl go ge,?_⟩
  rw [← mul_add,s,mul_add,← mul_assoc (2^n) (2^b*3^14),← mul_assoc (2^n) (2^b),
    ← pow_add,hn]



#print axioms terminal_of_dictionary

def Table : Prop :=
  ∀ z < 3^14, ¬3 ∣ z →
    ∃ w c o b l e ζ U i j : ℕ, w ≤ 40 ∧ w ≤ j ∧ j < i ∧ i < e+b ∧
      38 ≤ e ∧ e ≤ 57 ∧ e+b ≤ 60 ∧ (ζ=1 ∨ ζ=2) ∧ 186 ≤ U ∧ U ≤ 57000 ∧
      6*U+26 < l ∧
      (2^i+3*2^j+9*c+3^13*ζ)%3^14 = (2^(e+b)*z)%3^14 ∧
      Prices ((2^e*z)%3^8) U ∧ Row w c o b l

theorem dictionary (data : Table) : Dictionary := by
  intro x hx
  have hz : ¬3 ∣ x%3^14 := fun h => hx (((Nat.mod_modEq x (3^14)).dvd_iff
    (by decide : 3 ∣ 3^14)).mp h)
  obtain ⟨w,c,o,b,l,e,ζ,U,i,j,hw,hwj,hji,hi,he,he',hb,hζ,hU,hU',hl,ha,hp,hr⟩ :=
    data _ (Nat.mod_lt _ (by positivity)) hz
  let a := 2^i+3*2^j+9*c
  have hm := Nat.mod_modEq x (3^14)
  have ha' : a+3^13*ζ ≡ 2^(e+b)*x [MOD 3^14] :=
    (show a+3^13*ζ ≡ 2^(e+b)*(x%3^14) [MOD 3^14] from ha).trans (hm.mul_left _)
  refine ⟨e,b,ζ,2*a+3^14*o,U,he,he',hb,hζ,hU,hU',?_,?_⟩
  · intro k hk hk' z hz' heq
    have heq' := heq.trans ((hm.of_dvd (by decide : 3^8 ∣ 3^14)).mul_left (2^e)).symm
    obtain ⟨u,hu,hu',hu''⟩ := hp k hk hk' z hz' heq'
    obtain ⟨v,_,vo,ve⟩ := hu''.read (by decide) hk'
    exact ⟨v,vo,by rw [ve,Nat.ModEq,hu',Nat.mod_eq_of_lt hz'],by rw [ve];exact hu⟩
  intro t ht
  obtain ⟨u,v,huv,hu,hv⟩ := hr t (ht.trans_lt hl)
  obtain ⟨f,fl,fo,fe⟩ := correction hwj hji hi (hu.read hw (by decide))
  obtain ⟨g,gl,go,ge⟩ := correction hwj hji hi (hv.read hw (by decide))
  have target (r : ℕ) : a+3^14*r+3^13*ζ ≡ 2^(e+b)*x [MOD 3^14] := by
    rw [add_right_comm a]
    exact (Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)).trans ha'
  refine ⟨f,g,fl,gl,fo,go,by rw [fe];exact target u,by rw [ge];exact target v,?_⟩
  rw [fe,ge]
  change a+3^14*u+(a+3^14*v) = _
  calc
    _ = 2*a+3^14*(u+v) := by ring
    _ = _ := by rw [huv];ring


open _root_.CollatzLocal.CarryCheck
theorem short_table {K F : ℕ → ℕ} {L : List (ℕ × ℕ)}
    (hk : Catalog K 0 10852) (hf : FeeTest F L 0 6561) (hs : Screened L)
    (hr : _root_.CollatzLocal.CarryCheck.Routed K F 0 3188646) : Table := by
  intro z hz hu
  obtain ⟨i,hi,rfl⟩ : ∃ i < 3188646, unitAt i = z := by
    refine ⟨z-1-z/3,by omega,?_⟩
    unfold unitAt
    omega
  obtain ⟨v,hv⟩ := hr.sound i (by omega) hi
  simp only [probe, Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq,Nat.blt_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hid,hw⟩,hij⟩,ha⟩,hb⟩,he⟩,he'⟩,ha'⟩,hp⟩,hp'⟩,hl⟩,eq⟩ := hv
  let r := K (idAt v)
  let e := durAt v-shift r
  let y := 2^e*unitAt i
  have hshift : shift r ≤ 3 := by unfold shift; omega
  have h : e+shift r = durAt v := Nat.sub_add_cancel hb
  have ht : (y%6561)%3 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 6561)]
    intro hx
    have hd : 3 ∣ y := Nat.dvd_of_mod_eq_zero hx
    exact (Nat.prime_three.dvd_mul.mp hd).elim
      (fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)) hu
  have hclass := prices hf hs (Nat.mod_lt y (by decide : 0 < 6561)) ht hp
  have hc : _root_.CollatzLocal.CarryCheck.Row (width r) (code r) (offset r) (length r) (shift r) :=
    hk.sound _ (Nat.zero_le _) hid
  exact ⟨width r,code r,offset r,shift r,length r,e,tagAt v,F (y%6561),hiAt v,loAt v,
    by unfold width; omega,hw,hij,by rw [h];exact ha,he,he',Nat.add_le_add he' hshift,
    by unfold tagAt;omega,(by decide : 186 ≤ 4601).trans hp,hp',hl,
    by rw [h];exact eq,hclass,hc.sound⟩



theorem terminal : Terminal :=
  terminal_of_dictionary (dictionary (short_table bank fees paid routing))

#print axioms terminal

end CollatzLocal.Narrow.DensityRoute.Port.Trim
end
