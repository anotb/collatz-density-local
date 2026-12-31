module
public import D37Wall29Growth
public import D37TrimEntry

/-! Retain the certified lower bound 4601 on the size of the correction
parameter. It supplies the extra 13 bits of the terminal interval. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Trim
open _root_.CollatzLocal.CarryCheck
open _root_.CollatzLocal.Narrow.DensityRoute.Port.Header.Five (Prices Row)
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
def WideTable : Prop :=
  ∀ z < 3^14, ¬3 ∣ z →
    ∃ w c o b l e ζ U i j : ℕ, w ≤ 40 ∧ w ≤ j ∧ j < i ∧ i < e+b ∧
      38 ≤ e ∧ e ≤ 57 ∧ e+b ≤ 60 ∧ (ζ=1 ∨ ζ=2) ∧ 4601 ≤ U ∧ U ≤ 57000 ∧
      6*U+26 < l ∧
      (2^i+3*2^j+9*c+3^13*ζ)%3^14 = (2^(e+b)*z)%3^14 ∧
      Prices ((2^e*z)%3^8) U ∧ Header.Five.Row w c o b l

theorem long_table {K F : ℕ → ℕ} {L : List (ℕ × ℕ)}
    (hk : Catalog K 0 10852) (hf : FeeTest F L 0 6561) (hs : Screened L)
    (hr : _root_.CollatzLocal.CarryCheck.Routed K F 0 3188646) : WideTable := by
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
    by unfold tagAt;omega,hp,hp',hl,
    by rw [h];exact eq,hclass,hc.sound⟩




#print axioms long_table
end CollatzLocal.Narrow.DensityRoute.Port.Trim
end

@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Pass
open Finset _root_.CollatzLocal.CarryCheck
open Header.Five (Marks)
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

theorem select51_of_table (data : Trim.WideTable) (z : ℕ) (hz : ¬3 ∣ z) :
    ∃ (e r c b ζ o l : ℕ) (S : Finset ℕ),
      e ≤ 57 ∧ e+b ≤ 60 ∧ 4601 ≤ c ∧ 6*c+26 < l ∧
      r + 3^13*1 ≡ 2^e*z [MOD 3^14] ∧ HeaderInput e r c ∧
      Nonempty (Correction z (e+b) ζ o b l S) := by
  classical
  have hm := Nat.mod_modEq z (3^14)
  have hz' : ¬3 ∣ z%3^14 := fun h => hz ((hm.dvd_iff (by decide : 3 ∣ 3^14)).mp h)
  obtain ⟨w,k,o,b,l,e,ζ,c,i,j,hw,hwj,hji,hi,he,he',hb,hζ,hc,hc',hl,ha,hp,hrow⟩ :=
    data _ (Nat.mod_lt _ (by positivity)) hz'
  let r := (2^e*z + 3^13*2) % 3^14
  have hr : r ≡ 2^e*z + 3^13*2 [MOD 3^14] := Nat.mod_modEq _ _
  have hr8 : r ≡ 2^e*z [MOD 3^8] :=
    (hr.of_dvd (by decide : 3^8 ∣ 3^14)).trans (Nat.add_modEq_left_iff.mpr (by decide))
  have hunit : ¬3 ∣ r := by
    intro h
    have hu := (hr8.dvd_iff (by decide : 3 ∣ 3^8)).mp h
    exact (Nat.prime_three.dvd_mul.mp hu).elim
      (fun h' => (by decide : ¬3 ∣ (2:ℕ)) (Nat.prime_three.dvd_of_dvd_pow h')) hz
  have align : r + 3^13*1 ≡ 2^e*z [MOD 3^14] := by
    refine (hr.add_right _).trans ?_
    rw [Nat.add_assoc]
    exact Nat.add_modEq_left_iff.mpr (by decide)
  have hwit : HeaderInput e r c := by
    refine ⟨he,hunit,Nat.mod_lt _ (by positivity),by omega,hc',?_⟩
    intro n hn hn' x hx heq
    have heq' := (heq.trans hr8).trans ((hm.of_dvd (by decide : 3^8 ∣ 3^14)).mul_left (2^e)).symm
    obtain ⟨u,hu,hu',hu''⟩ := hp n hn hn' x hx heq'
    obtain ⟨v,_,vo,ve⟩ := hu''.read (by decide) hn'
    exact ⟨v,vo,by rw [ve,Nat.ModEq,hu',Nat.mod_eq_of_lt hx],by rw [ve];exact hu⟩
  let S := (range (o+2^b*l+1)).filter fun u => Marks w 11 (k+3^12*u)
  refine ⟨e,r,c,b,ζ,o,l,S,he',hb,hc,hl,align,hwit,⟨⟨w,i,j,k,hwj,hji,hi,?_,?_,hζ,?_⟩⟩⟩
  · intro u hu
    exact (mem_filter.mp hu).2.read hw (by decide)
  · exact (show 2^i+3*2^j+9*k+3^13*ζ ≡ 2^(e+b)*(z%3^14) [MOD 3^14] from ha).trans
      (hm.mul_left _)
  · intro t ht
    obtain ⟨u,v,huv,hu,hv⟩ := hrow t ht
    have hbound := Nat.mul_le_mul_left (2^b) ht.le
    exact ⟨u,mem_filter.mpr ⟨mem_range.mpr (by omega),hu⟩,
           v,mem_filter.mpr ⟨mem_range.mpr (by omega),hv⟩,huv⟩

theorem select51 (z : ℕ) (hz : ¬3 ∣ z) :
    ∃ (e r c b ζ o l : ℕ) (S : Finset ℕ),
      e ≤ 57 ∧ e+b ≤ 60 ∧ 4601 ≤ c ∧ 6*c+26 < l ∧
      r + 3^13*1 ≡ 2^e*z [MOD 3^14] ∧ HeaderInput e r c ∧
      Nonempty (Correction z (e+b) ζ o b l S) :=
  select51_of_table (Trim.long_table bank fees paid routing) z hz

#print axioms select51_of_table
#print axioms select51
end CollatzLocal.Narrow.DensityRoute.Port.Pass
end
end
