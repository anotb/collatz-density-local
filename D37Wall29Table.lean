module
public import D37Wall29Growth
public import D37TrimEntry

/-! Extract a common header and finite correction set from the checked table.
The residue adjustment fixes the upper-row target to one before scaling. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Pass
open Finset _root_.CollatzLocal.CarryCheck
open Header.Five (Marks)
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

theorem select64_of_table (data : Trim.Table) (z : ℕ) (hz : ¬3 ∣ z) :
    ∃ (e r c b ζ o l : ℕ) (S : Finset ℕ),
      e ≤ 57 ∧ e+b ≤ 60 ∧ 6*c+26 < l ∧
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
  refine ⟨e,r,c,b,ζ,o,l,S,he',hb,hl,align,hwit,⟨⟨w,i,j,k,hwj,hji,hi,?_,?_,hζ,?_⟩⟩⟩
  · intro u hu
    exact (mem_filter.mp hu).2.read hw (by decide)
  · exact (show 2^i+3*2^j+9*k+3^13*ζ ≡ 2^(e+b)*(z%3^14) [MOD 3^14] from ha).trans
      (hm.mul_left _)
  · intro t ht
    obtain ⟨u,v,huv,hu,hv⟩ := hrow t ht
    have hbound := Nat.mul_le_mul_left (2^b) ht.le
    exact ⟨u,mem_filter.mpr ⟨mem_range.mpr (by omega),hu⟩,
           v,mem_filter.mpr ⟨mem_range.mpr (by omega),hv⟩,huv⟩

theorem select64 (z : ℕ) (hz : ¬3 ∣ z) :
    ∃ (e r c b ζ o l : ℕ) (S : Finset ℕ),
      e ≤ 57 ∧ e+b ≤ 60 ∧ 6*c+26 < l ∧
      r + 3^13*1 ≡ 2^e*z [MOD 3^14] ∧ HeaderInput e r c ∧
      Nonempty (Correction z (e+b) ζ o b l S) :=
  select64_of_table (Trim.short_table bank fees paid routing) z hz

#print axioms select64_of_table
#print axioms select64
end CollatzLocal.Narrow.DensityRoute.Port.Pass
end
end
