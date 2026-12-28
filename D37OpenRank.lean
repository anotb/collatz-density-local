module
public import D37OpenCore
public import D37StageBase
public import Level.Five.GateNarrowLiftBlock

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Opening
open Finset _root_.CollatzLocal.Five _root_.CollatzLocal.Fold CollatzPosDens.Level.FixedTime

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

open LiftReplay

def Fits (r l i a : ℕ) : Prop :=
  ∃ (w : BWord) (y b : ℕ), w.length = l ∧ ones w = r ∧
    (y = 1 ∨ y = 2) ∧
    numerator w + 3^r * (y+3*b) = 2^l * (i+3*a)

def Every (r l : ℕ) : Prop :=
  ∀ i a : ℕ, (i = 1 ∨ i = 2) → a < 3^r → Fits r l i a

theorem extend {r l i a : ℕ} (h : Fits r l i a) (n : ℕ) (hn : 0 < n) :
    ∃ y b : ℕ, (y = 1 ∨ y = 2) ∧ ∀ X : ℕ,
      Link n r l (LiftReplay.address r i a X) (y+3*((b+2^l*X)%3^(n-1))) := by
  obtain ⟨w,y,b,hl,hr,hy,he⟩ := h
  refine ⟨y,b,hy,fun X => ⟨w,hl,hr,?_⟩⟩
  have hc : 3^(n+r) = 3^r * (3 * 3^(n-1)) := by
    rw [← pow_succ', show n - 1 + 1 = n by omega, ← pow_add, add_comm r n]
  rw [hc]
  refine ((((Nat.mod_modEq (b+2^l*X) (3^(n-1))).mul_left' 3).add_left y).mul_left'
    (3^r) |>.add_left (numerator w)).trans ?_
  unfold Nat.ModEq
  congr 1
  unfold LiftReplay.address
  rw [mul_add (3:ℕ) b, ← add_assoc y, mul_add (3^r), ← add_assoc, he]
  ring

theorem grow {r l x R C q : ℕ} {G : Finset ℕ} (h : Every r l)
    (hq : 0 < q) (hf : Deficit G q R C x) :
    Deficit G q (R+r) (C+l) x := by
  classical
  intro i hi
  obtain ⟨a,ha,hw⟩ := worst_slice G hq R (C+l) r i
  obtain ⟨y,b,hy,hu⟩ := extend (h i a hi ha) (q+R) (by omega)
  have hcard : (slice G q R (C+l) r i a).card ≤ bad G q R C y := by
    apply card_le_card_of_injOn fun X => (b+2^l*X)%3^(q+R-1)
    · intro X hX
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),fun hy' => ?_⟩
      exact (mem_filter.mp hX).2 ((hu X).attach hy')
    · intro X hX Y hY he
      exact high_injective l (q+R-1) b (mem_filter.mp hX).1 (mem_filter.mp hY).1 he
  have hb := hw.trans (Nat.mul_le_mul_left _ hcard)
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb _)).trans ?_
  have he : 3^(q+(R+r)-1) = 3^r * 3^(q+R-1) := by
    rw [← pow_add, show r + (q+R-1) = q+(R+r)-1 by omega]
  rw [he,mul_pow,mul_pow,mul_assoc]
  exact Nat.mul_le_mul_left _ (hf y hy)

theorem all1 : Every 1 4 := by
  intro i a hi ha
  change a < 3 at ha
  rcases hi with rfl | rfl <;> interval_cases a
  · exact ⟨[false,true,false,false],1,1,by decide⟩
  · exact ⟨[false,true,false,false],2,6,by decide⟩
  · exact ⟨[false,false,false,true],1,12,by decide⟩
  · exact ⟨[true,false,false,false],2,2,by decide⟩
  · exact ⟨[false,false,true,false],2,8,by decide⟩
  · exact ⟨[true,false,false,false],1,13,by decide⟩

theorem all4 : Every 4 12 := by
  intro i a hi ha
  change a < 81 at ha
  rcases hi with rfl | rfl <;> interval_cases a
  · exact ⟨[false,true,false,true,false,true,false,true,false,false,false,false],1,5,by decide⟩
  · exact ⟨[false,true,false,false,true,false,true,true,false,false,false,false],2,58,by decide⟩
  · exact ⟨[false,false,false,true,false,true,false,true,true,false,false,false],2,114,by decide⟩
  · exact ⟨[false,true,false,true,true,true,false,false,false,false,false,false],1,149,by decide⟩
  · exact ⟨[false,true,true,false,false,true,true,false,false,false,false,false],2,202,by decide⟩
  · exact ⟨[false,false,false,true,false,true,false,false,true,false,true,false],1,267,by decide⟩
  · exact ⟨[false,false,false,true,true,false,true,true,false,false,false,false],2,314,by decide⟩
  · exact ⟨[false,true,true,false,false,false,true,true,false,false,false,false],1,357,by decide⟩
  · exact ⟨[false,false,false,false,false,true,false,false,true,true,true,false],2,420,by decide⟩
  · exact ⟨[false,true,false,true,false,true,true,false,false,false,false,false],2,458,by decide⟩
  · exact ⟨[false,true,false,false,true,false,true,false,true,false,false,false],2,514,by decide⟩
  · exact ⟨[false,false,false,true,false,false,false,true,true,false,true,false],1,571,by decide⟩
  · exact ⟨[false,true,false,true,false,false,true,true,false,false,false,false],1,613,by decide⟩
  · exact ⟨[false,true,true,true,false,false,true,false,false,false,false,false],2,650,by decide⟩
  · exact ⟨[false,false,false,false,false,true,true,true,true,false,false,false],2,722,by decide⟩
  · exact ⟨[false,false,false,true,true,false,true,false,true,false,false,false],2,770,by decide⟩
  · exact ⟨[false,true,true,false,false,false,true,false,true,false,false,false],1,813,by decide⟩
  · exact ⟨[false,false,false,false,false,true,true,false,true,false,true,false],1,875,by decide⟩
  · exact ⟨[false,true,false,true,false,false,false,true,false,true,false,false],2,918,by decide⟩
  · exact ⟨[false,true,false,false,true,false,false,false,true,false,true,false],1,971,by decide⟩
  · exact ⟨[false,false,false,true,false,true,false,true,false,true,false,false],1,1025,by decide⟩
  · exact ⟨[false,true,false,true,false,false,true,false,true,false,false,false],1,1069,by decide⟩
  · exact ⟨[false,true,true,false,false,true,false,true,false,false,false,false],2,1114,by decide⟩
  · exact ⟨[false,false,false,true,false,true,false,false,true,true,false,false],1,1177,by decide⟩
  · exact ⟨[false,true,false,false,false,false,false,true,true,true,false,false],1,1225,by decide⟩
  · exact ⟨[false,true,true,false,true,true,false,false,false,false,false,false],2,1258,by decide⟩
  · exact ⟨[false,false,false,true,false,false,false,false,false,true,true,true],1,1330,by decide⟩
  · exact ⟨[false,true,false,true,false,true,false,true,false,false,false,false],2,1370,by decide⟩
  · exact ⟨[false,true,false,false,false,false,true,true,true,false,false,false],2,1426,by decide⟩
  · exact ⟨[false,false,false,true,false,false,false,true,true,true,false,false],1,1481,by decide⟩
  · exact ⟨[false,true,false,true,true,true,false,false,false,false,false,false],2,1514,by decide⟩
  · exact ⟨[false,true,true,true,false,true,false,false,false,false,false,false],1,1557,by decide⟩
  · exact ⟨[false,false,false,false,false,true,true,true,false,true,false,false],1,1633,by decide⟩
  · exact ⟨[false,false,false,true,false,false,true,true,true,false,false,false],2,1682,by decide⟩
  · exact ⟨[false,true,true,false,true,false,true,false,false,false,false,false],1,1717,by decide⟩
  · exact ⟨[false,false,false,false,false,true,true,false,true,true,false,false],1,1785,by decide⟩
  · exact ⟨[false,true,false,false,false,true,true,true,false,false,false,false],1,1829,by decide⟩
  · exact ⟨[false,true,false,false,true,false,false,false,true,true,false,false],1,1881,by decide⟩
  · exact ⟨[false,false,false,true,false,false,false,true,true,false,true,false],2,1936,by decide⟩
  · exact ⟨[false,true,false,true,true,false,true,false,false,false,false,false],1,1973,by decide⟩
  · exact ⟨[false,true,true,true,true,false,false,false,false,false,false,false],1,2005,by decide⟩
  · exact ⟨[false,false,false,true,false,true,true,true,false,false,false,false],1,2085,by decide⟩
  · exact ⟨[false,true,false,false,false,true,false,true,false,true,false,false],2,2134,by decide⟩
  · exact ⟨[false,true,false,false,true,true,false,true,false,false,false,false],1,2181,by decide⟩
  · exact ⟨[false,false,false,false,false,true,true,false,true,false,true,false],2,2240,by decide⟩
  · exact ⟨[false,true,false,false,false,true,true,false,true,false,false,false],1,2285,by decide⟩
  · exact ⟨[false,true,false,false,false,false,true,true,false,true,false,false],1,2337,by decide⟩
  · exact ⟨[false,false,false,true,false,true,false,true,false,true,false,false],2,2390,by decide⟩
  · exact ⟨[false,false,false,true,true,true,false,true,false,false,false,false],1,2437,by decide⟩
  · exact ⟨[false,true,true,false,false,false,false,true,true,false,false,false],2,2482,by decide⟩
  · exact ⟨[false,false,false,true,false,true,true,false,true,false,false,false],1,2541,by decide⟩
  · exact ⟨[false,true,false,false,false,true,false,true,true,false,false,false],1,2589,by decide⟩
  · exact ⟨[false,true,false,false,true,true,true,false,false,false,false,false],2,2634,by decide⟩
  · exact ⟨[false,false,false,true,false,false,false,true,false,true,true,false],1,2695,by decide⟩
  · exact ⟨[false,true,false,true,false,false,false,true,true,false,false,false],2,2738,by decide⟩
  · exact ⟨[false,true,false,false,true,false,true,true,false,false,false,false],1,2789,by decide⟩
  · exact ⟨[false,false,false,true,false,true,false,true,true,false,false,false],1,2845,by decide⟩
  · exact ⟨[false,false,false,true,true,true,true,false,false,false,false,false],2,2890,by decide⟩
  · exact ⟨[false,true,true,true,false,true,false,false,false,false,false,false],2,2922,by decide⟩
  · exact ⟨[false,false,false,false,false,true,true,true,false,true,false,false],2,2998,by decide⟩
  · exact ⟨[false,false,false,true,true,false,true,true,false,false,false,false],1,3045,by decide⟩
  · exact ⟨[false,true,true,false,true,false,true,false,false,false,false,false],2,3082,by decide⟩
  · exact ⟨[false,false,false,false,false,true,true,false,true,true,false,false],2,3150,by decide⟩
  · exact ⟨[false,true,false,true,false,true,true,false,false,false,false,false],1,3189,by decide⟩
  · exact ⟨[false,true,false,false,true,false,true,false,true,false,false,false],1,3245,by decide⟩
  · exact ⟨[false,false,false,true,false,true,false,false,false,true,false,true],2,3301,by decide⟩
  · exact ⟨[false,true,false,true,true,false,true,false,false,false,false,false],2,3338,by decide⟩
  · exact ⟨[false,true,true,true,true,false,false,false,false,false,false,false],2,3370,by decide⟩
  · exact ⟨[false,false,false,true,false,true,true,true,false,false,false,false],2,3450,by decide⟩
  · exact ⟨[false,false,false,true,true,false,true,false,true,false,false,false],1,3501,by decide⟩
  · exact ⟨[false,true,false,false,true,true,false,true,false,false,false,false],2,3546,by decide⟩
  · exact ⟨[false,false,false,true,false,false,false,true,false,true,false,true],2,3605,by decide⟩
  · exact ⟨[false,true,false,false,false,true,true,false,true,false,false,false],2,3650,by decide⟩
  · exact ⟨[false,true,false,false,false,false,true,true,false,true,false,false],2,3702,by decide⟩
  · exact ⟨[false,false,false,true,false,true,false,false,false,true,true,false],2,3756,by decide⟩
  · exact ⟨[false,false,false,true,true,true,false,true,false,false,false,false],2,3802,by decide⟩
  · exact ⟨[false,true,true,false,false,true,false,true,false,false,false,false],1,3845,by decide⟩
  · exact ⟨[false,false,false,true,false,true,true,false,true,false,false,false],2,3906,by decide⟩
  · exact ⟨[false,true,false,false,false,true,false,true,true,false,false,false],2,3954,by decide⟩
  · exact ⟨[false,true,true,false,true,true,false,false,false,false,false,false],1,3989,by decide⟩
  · exact ⟨[false,false,false,true,false,false,false,true,false,true,true,false],2,4060,by decide⟩
  · exact ⟨[true,false,true,false,true,false,true,false,false,false,false,false],2,10,by decide⟩
  · exact ⟨[false,false,true,false,true,true,true,false,false,false,false,false],2,74,by decide⟩
  · exact ⟨[true,false,false,true,false,true,true,false,false,false,false,false],1,117,by decide⟩
  · exact ⟨[true,false,false,false,true,false,true,false,true,false,false,false],1,173,by decide⟩
  · exact ⟨[false,false,true,false,true,false,true,true,false,false,false,false],1,229,by decide⟩
  · exact ⟨[true,false,false,true,true,false,true,false,false,false,false,false],2,266,by decide⟩
  · exact ⟨[true,false,true,true,true,false,false,false,false,false,false,false],2,298,by decide⟩
  · exact ⟨[false,false,false,false,true,true,false,true,false,true,false,false],1,385,by decide⟩
  · exact ⟨[true,true,false,false,true,true,false,false,false,false,false,false],1,405,by decide⟩
  · exact ⟨[true,false,false,false,true,true,false,true,false,false,false,false],2,474,by decide⟩
  · exact ⟨[false,false,true,false,true,false,false,true,false,true,false,false],2,534,by decide⟩
  · exact ⟨[true,false,false,false,false,true,true,false,true,false,false,false],2,578,by decide⟩
  · exact ⟨[false,false,true,true,false,true,true,false,false,false,false,false],1,629,by decide⟩
  · exact ⟨[false,false,true,false,true,false,true,false,true,false,false,false],1,685,by decide⟩
  · exact ⟨[true,true,false,false,false,true,true,false,false,false,false,false],2,714,by decide⟩
  · exact ⟨[false,false,true,true,true,false,true,false,false,false,false,false],2,778,by decide⟩
  · exact ⟨[false,false,false,false,true,false,false,true,true,true,false,false],1,841,by decide⟩
  · exact ⟨[true,true,false,false,false,false,true,true,false,false,false,false],1,869,by decide⟩
  · exact ⟨[true,false,true,false,true,true,false,false,false,false,false,false],1,917,by decide⟩
  · exact ⟨[false,false,true,false,true,true,false,true,false,false,false,false],2,986,by decide⟩
  · exact ⟨[true,false,false,true,false,true,false,true,false,false,false,false],1,1029,by decide⟩
  · exact ⟨[true,false,false,false,true,false,true,true,false,false,false,false],2,1082,by decide⟩
  · exact ⟨[false,false,true,false,false,false,true,true,false,true,false,false],2,1142,by decide⟩
  · exact ⟨[true,false,false,true,true,true,false,false,false,false,false,false],1,1173,by decide⟩
  · exact ⟨[true,false,true,false,false,true,true,false,false,false,false,false],2,1226,by decide⟩
  · exact ⟨[false,false,true,false,false,false,true,false,true,true,false,false],2,1294,by decide⟩
  · exact ⟨[true,true,true,false,false,true,false,false,false,false,false,false],1,1301,by decide⟩
  · exact ⟨[true,false,true,false,false,false,true,true,false,false,false,false],1,1381,by decide⟩
  · exact ⟨[false,false,false,false,true,true,true,true,false,false,false,false],1,1445,by decide⟩
  · exact ⟨[true,false,false,true,false,true,true,false,false,false,false,false],2,1482,by decide⟩
  · exact ⟨[false,false,true,true,false,true,false,true,false,false,false,false],1,1541,by decide⟩
  · exact ⟨[false,false,true,false,true,false,true,true,false,false,false,false],2,1594,by decide⟩
  · exact ⟨[true,true,false,false,false,true,false,true,false,false,false,false],2,1626,by decide⟩
  · exact ⟨[false,false,true,true,true,true,false,false,false,false,false,false],1,1685,by decide⟩
  · exact ⟨[false,false,false,false,true,true,false,true,false,true,false,false],2,1750,by decide⟩
  · exact ⟨[true,true,true,false,true,false,false,false,false,false,false,false],1,1749,by decide⟩
  · exact ⟨[true,false,true,false,false,false,true,false,true,false,false,false],1,1837,by decide⟩
  · exact ⟨[false,false,false,false,true,true,true,false,true,false,false,false],1,1901,by decide⟩
  · exact ⟨[true,false,false,true,false,false,false,true,false,true,false,false],2,1942,by decide⟩
  · exact ⟨[false,false,true,true,false,true,true,false,false,false,false,false],2,1994,by decide⟩
  · exact ⟨[false,false,true,false,true,false,true,false,true,false,false,false],2,2050,by decide⟩
  · exact ⟨[true,true,false,true,false,true,false,false,false,false,false,false],1,2069,by decide⟩
  · exact ⟨[true,false,true,false,false,true,false,true,false,false,false,false],2,2138,by decide⟩
  · exact ⟨[false,false,false,false,true,true,false,true,true,false,false,false],1,2205,by decide⟩
  · exact ⟨[true,true,false,false,true,false,true,false,false,false,false,false],1,2229,by decide⟩
  · exact ⟨[true,false,true,false,true,true,false,false,false,false,false,false],2,2282,by decide⟩
  · exact ⟨[false,false,true,false,true,false,false,true,true,false,false,false],2,2354,by decide⟩
  · exact ⟨[true,false,false,true,false,true,false,true,false,false,false,false],2,2394,by decide⟩
  · exact ⟨[true,false,false,false,false,false,true,true,true,false,false,false],2,2450,by decide⟩
  · exact ⟨[false,false,true,false,true,false,false,false,true,false,true,false],1,2507,by decide⟩
  · exact ⟨[true,true,false,true,true,false,false,false,false,false,false,false],1,2517,by decide⟩
  · exact ⟨[true,false,true,true,false,true,false,false,false,false,false,false],1,2581,by decide⟩
  · exact ⟨[false,false,true,false,false,false,false,false,true,true,true,false],2,2660,by decide⟩
  · exact ⟨[true,true,true,true,false,false,false,false,false,false,false,false],1,2645,by decide⟩
  · exact ⟨[true,false,true,false,true,false,true,false,false,false,false,false],1,2741,by decide⟩
  · exact ⟨[false,false,true,false,true,true,true,false,false,false,false,false],1,2805,by decide⟩
  · exact ⟨[true,false,false,false,false,true,true,true,false,false,false,false],1,2853,by decide⟩
  · exact ⟨[false,false,true,true,false,true,false,true,false,false,false,false],2,2906,by decide⟩
  · exact ⟨[false,false,true,false,false,false,true,true,true,false,false,false],2,2962,by decide⟩
  · exact ⟨[true,false,false,true,true,false,true,false,false,false,false,false],1,2997,by decide⟩
  · exact ⟨[true,false,true,true,true,false,false,false,false,false,false,false],1,3029,by decide⟩
  · exact ⟨[false,false,true,false,false,false,true,false,true,false,true,false],1,3115,by decide⟩
  · exact ⟨[true,true,true,false,true,false,false,false,false,false,false,false],2,3114,by decide⟩
  · exact ⟨[true,false,false,false,true,true,false,true,false,false,false,false],1,3205,by decide⟩
  · exact ⟨[false,false,false,false,true,true,true,false,true,false,false,false],2,3266,by decide⟩
  · exact ⟨[true,false,false,false,false,true,true,false,true,false,false,false],1,3309,by decide⟩
  · exact ⟨[false,false,true,false,false,true,true,true,false,false,false,false],1,3365,by decide⟩
  · exact ⟨[false,false,true,false,true,false,false,false,true,true,false,false],1,3417,by decide⟩
  · exact ⟨[true,true,false,true,false,true,false,false,false,false,false,false],2,3434,by decide⟩
  · exact ⟨[false,false,true,true,true,false,true,false,false,false,false,false],1,3509,by decide⟩
  · exact ⟨[false,false,false,false,true,true,false,true,true,false,false,false],2,3570,by decide⟩
  · exact ⟨[true,true,false,false,true,false,true,false,false,false,false,false],2,3594,by decide⟩
  · exact ⟨[true,false,false,false,true,true,true,false,false,false,false,false],2,3658,by decide⟩
  · exact ⟨[false,false,true,false,true,true,false,true,false,false,false,false],1,3717,by decide⟩
  · exact ⟨[true,false,false,true,false,false,false,true,true,false,false,false],2,3762,by decide⟩
  · exact ⟨[true,false,false,false,true,false,true,true,false,false,false,false],1,3813,by decide⟩
  · exact ⟨[false,false,true,false,false,false,true,true,false,true,false,false],1,3873,by decide⟩
  · exact ⟨[true,true,false,true,true,false,false,false,false,false,false,false],2,3882,by decide⟩
  · exact ⟨[true,false,true,true,false,true,false,false,false,false,false,false],2,3946,by decide⟩
  · exact ⟨[false,false,true,false,false,false,true,false,true,true,false,false],1,4025,by decide⟩
  · exact ⟨[true,true,true,true,false,false,false,false,false,false,false,false],2,4010,by decide⟩

theorem move {q R C x : ℕ} {G : Finset ℕ} (hq : 0 < q) (h : Deficit G q R C x) :
    Deficit G q (R+13) (C+40) x := by
  have h₁ := grow all4 hq h
  have h₂ := grow all4 hq h₁
  have h₃ := grow all4 hq h₂
  have h₄ := grow all1 hq h₃
  rw [show R+4+4+4+1=R+13 by omega,show C+12+12+12+4=C+40 by omega] at h₄
  exact h₄

#print axioms all4
#print axioms move

theorem Cell.advance {G : Finset ℕ} {k q b b' d d' : ℕ}
    (h : Cell G q k b' d') (hb : b' ≤ b+3) (hd : d ≤ d') :
    Cell G q (k+1) b d := by
  have hm := move (by omega : 0 < q+50) h
  unfold Cell
  rw [Nat.mul_succ 13 k]
  exact hm.mono (by omega) (by omega) hd

#print axioms Cell.advance

end CollatzLocal.Narrow.DensityRoute.Port.Opening
end
