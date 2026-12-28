module
public import D37SlideSum20R46
public import D37SlideSum20R50
public import D37SlideSum20R54
public import D37SlideSum20R58
public import D37SlideSum21R46
public import D37SlideSum21R50
public import D37SlideSum21R54
public import D37SlideSum21R58

@[expose] public section
namespace CollatzLocal.SlideRaw
open NoiseRaw

def PaidBands (xs : List Row) : Prop :=
  ∀ r : Nat, 46 ≤ r → r < 62 → Test xs r

theorem combine {xs : List Row}
    (a : ∀ i < 4, Test xs (46+i)) (b : ∀ i < 4, Test xs (50+i))
    (c : ∀ i < 4, Test xs (54+i)) (d : ∀ i < 4, Test xs (58+i)) :
    PaidBands xs := by
  intro r hr ht
  rcases Nat.lt_or_ge r 50 with h|h
  · exact Nat.add_sub_of_le hr ▸ a (r-46) (by omega)
  rcases Nat.lt_or_ge r 54 with h'|h'
  · exact Nat.add_sub_of_le h ▸ b (r-50) (by omega)
  rcases Nat.lt_or_ge r 58 with h''|h''
  · exact Nat.add_sub_of_le h' ▸ c (r-54) (by omega)
  exact Nat.add_sub_of_le h'' ▸ d (r-58) (by omega)

theorem paid : PaidBands set20 ∧ PaidBands set21 :=
  ⟨combine pay20_46 pay20_50 pay20_54 pay20_58,combine pay21_46 pay21_50 pay21_54 pay21_58⟩

#print axioms paid
end CollatzLocal.SlideRaw
end
