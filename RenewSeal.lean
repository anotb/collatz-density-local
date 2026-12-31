module

public import RenewRead

public import RenewCheck0
public import RenewCheck1
public import RenewCheck2
public import RenewCheck3
public import RenewCheck4
public import RenewCheck5
public import RenewCheck6
public import RenewCheck7
public import RenewCheck8
public import RenewCheck9
public import RenewCheck10
public import RenewCheck11
public import RenewCheck12
public import RenewCheck13

/-!
# The 37/43 certificate

There are 243 low residues at each of fourteen credit levels. Each
low residue stands for 2187 choices of high trits. Checking all three
lifts per entry accounts for all 22,320,522 inequalities.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Renew

open Pack CollatzLocal.Batch

theorem root_price : 122000 * 134217727 ≤ 64 * weight 2187 243 Rise.packet tune 1 5 := by
  decide +kernel

private theorem coverage (c : Nat) (hc : c ≤ 13) :
    Pack.Cover (check c) 0 243 := by
  have h : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact credit0
  · exact credit1
  · exact credit2
  · exact credit3
  · exact credit4
  · exact credit5
  · exact credit6
  · exact credit7
  · exact credit8
  · exact credit9
  · exact credit10
  · exact credit11
  · exact credit12
  · exact credit13

theorem verified : Certificate :=
  from_grid (n:=2187) (k:=12) (r:=243) (p:=Rise.packet) (s:=tune)
    (by decide) (by decide) (by decide) root_price coverage

#print axioms verified

end CollatzLocal.Narrow.Renew
end
