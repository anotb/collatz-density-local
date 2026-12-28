module
public import D37CarryPrice
public import D37CarryProbe

/-! The residue search reads its own duration, correction and price
from one witness at each unit of the fourteen-trit ring. -/
@[expose] public section
namespace CollatzLocal.CarryCheck
open Narrow.DensityRoute.Port.Header.Five (Table)
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
variable {K F : ℕ → ℕ} {a n X : ℕ}

theorem section_sound (h : sectionTest K F a X n = true) :
    ∀ i, a ≤ i → i < a+n → ∃ v, probe K F i v = true := by
  induction n with
  | zero => intros;omega
  | succ n ih =>
    simp only [sectionTest,Bool.and_eq_true] at h
    intro i hi hu
    by_cases he : i = a+n
    · subst i
      exact ⟨_,h.1⟩
    exact ih h.2 i hi (by omega)

theorem Routed.sound (h : Routed K F a n) :
    ∀ i, a ≤ i → i < n → ∃ v, probe K F i v = true := by
  induction h with
  | piece e => exact section_sound e
  | @add a b c _ _ ih jh =>
    intro i hi hu
    by_cases e : i < b
    · exact ih i hi e
    exact jh i (by omega) hu

theorem table_of_data {L : List (ℕ × ℕ)}
    (hk : Catalog K 0 10852) (hf : FeeTest F L 0 6561) (hs : Screened L)
    (hr : Routed K F 0 3188646) : Table := by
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
  have h : e+shift r = durAt v := Nat.sub_add_cancel hb
  have ht : (y%6561)%3 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 6561)]
    intro hx
    have hd : 3 ∣ y := Nat.dvd_of_mod_eq_zero hx
    exact (Nat.prime_three.dvd_mul.mp hd).elim
      (fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)) hu
  have hclass := prices hf hs (Nat.mod_lt y (by decide : 0 < 6561)) ht hp
  have hc : Row (width r) (code r) (offset r) (length r) (shift r) :=
    hk.sound _ (Nat.zero_le _) hid
  exact ⟨width r,code r,offset r,shift r,length r,e,tagAt v,F (y%6561),hiAt v,loAt v,
    by unfold width; omega,hw,hij,by rw [h];exact ha,he,he',by rw [h];exact ha',
    by unfold tagAt;omega,(by decide : 186 ≤ 4601).trans hp,hp',hl,
    by rw [h];exact eq,hclass,hc.sound⟩

#print axioms Routed.sound
#print axioms table_of_data
end CollatzLocal.CarryCheck
end
