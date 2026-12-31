module
public import D37DeltaOctType
import Mathlib.Tactic.Ring

/-! The cost of a low displacement counts the marks of its three-bit
suffix. Multiplication by an odd number permutes the low indices. Each
fixed low move contributes a translation on the remaining high bits. -/

@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Oct

open Finset Gauss CollatzPosDens.Level.FixedTime _root_.CollatzLocal.Fold

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

private def bits : ℕ → BWord
  | 0 => [false,false,false]
  | 1 => [false,false,true]
  | 2 => [false,true,false]
  | 3 => [true,true,true]
  | 4 => [true,false,false]
  | 5 => [true,false,true]
  | 6 => [true,true,false]
  | _ => [false,true,true]

private theorem chart (r : ℕ) (hr : r < 8) :
    (bits r).length = 3 ∧ ones (bits r) = cost r ∧ cost r ≤ 3 ∧
      r ≡ 3^(3-cost r) * numerator (bits r) [MOD 8] := by
  have aux : ∀ t : Fin 8, (bits t.val).length = 3 ∧ ones (bits t.val) = cost t.val ∧
      cost t.val ≤ 3 ∧ t.val ≡ 3^(3-cost t.val) * numerator (bits t.val) [MOD 8] := by
    decide +kernel
  exact aux ⟨r,hr⟩

private def orient (u i : ℕ) := (u*i)%8

private theorem invol {u i : ℕ} (hu : Odd u) (hi : i < 8) :
    orient u (orient u i) = i := by
  have he : u*u ≡ 1 [MOD 8] := by
    obtain ⟨v,hv⟩ := hu
    have h : u%8 = 1 ∨ u%8 = 3 ∨ u%8 = 5 ∨ u%8 = 7 := by omega
    unfold Nat.ModEq
    rw [Nat.mul_mod]
    rcases h with h | h | h | h <;> rw [h]
  have g : orient u (orient u i) ≡ i [MOD 8] := by
    apply (Nat.mod_modEq _ _).trans
    apply ((Nat.mod_modEq (u*i) 8).mul_left u).trans
    rw [← mul_assoc]
    simpa only [one_mul] using he.mul_right i
  exact g.eq_of_lt_of_lt (Nat.mod_lt _ (by decide)) hi

private def label (u : ℕ) (p : ℕ × ℕ) := (orient u p.1,p.2)

private theorem labels {u : ℕ} (hu : Odd u) (m : ℕ) :
    Set.BijOn (label u) ↑(range 8 ×ˢ range (2^m)) ↑(range 8 ×ˢ range (2^m)) := by
  have hm : Set.MapsTo (label u) ↑(range 8 ×ˢ range (2^m)) ↑(range 8 ×ˢ range (2^m)) :=
    fun _ h => mem_product.mpr
      ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),(mem_product.mp h).2⟩
  have h (p : ℕ × ℕ) (hp : p ∈ range 8 ×ˢ range (2^m)) : label u (label u p) = p :=
    Prod.ext (invol hu (mem_range.mp (mem_product.mp hp).1)) rfl
  exact ⟨hm,fun p hp q hq e => (h p hp).symm.trans ((congrArg (label u) e).trans (h q hq)),
    fun p hp => ⟨label u p,hm hp,h p hp⟩⟩

private theorem low {i j k q : ℕ} (hi : i < 8) (hk : 3 ≤ k) :
    orient (q*3^(k-3)) j ≡ orient (q*3^(k-3)) i +
       q*3^(k-cost (delta i j))*numerator (bits (delta i j)) [MOD 8] := by
  let u := q*3^(k-3)
  obtain ⟨_,_,hc,hm⟩ := chart (delta i j) (Nat.mod_lt _ (by decide))
  have hj : j ≡ i + delta i j [MOD 8] := by unfold Nat.ModEq delta; omega
  have hd : u * delta i j ≡ q*3^(k-cost (delta i j))*numerator (bits (delta i j)) [MOD 8] := by
    have e := hm.mul_left u
    unfold u at e ⊢
    rwa [← mul_assoc (q*3^(k-3)) (3^(3-cost (delta i j))),
      mul_assoc q (3^(k-3)) (3^(3-cost (delta i j))), ← pow_add,
      show k-3+(3-cost (delta i j)) = k-cost (delta i j) by omega] at e
  apply (Nat.mod_modEq (u*j) 8).trans
  apply (hj.mul_left u).trans
  rw [mul_add]
  exact (Nat.mod_modEq (u*i) 8).symm.add hd

private theorem append_num (w l : BWord) :
    numerator (w ++ l) = 2^l.length * numerator w + 3^(ones w) * numerator l := by
  induction w with
  | nil => simp [ones,numerator]
  | cons b w ih =>
    cases b <;> simp [numerator,ih,ones,pow_succ,pow_add]
    ring

private theorem extend {m k q i j : ℕ} {t : ℝ} {l : BWord}
    (hl : l.length = 3) (hc : ones l ≤ k)
    (hij : j ≡ i + q*3^(k-ones l)*numerator l [MOD 8]) (hj : j < 8)
    (prev : Expands (shift t) (range (2^m)) (Row m (k-ones l) q)) :
    ExpandedAt (Row (m+3) k q) 3 m t i j := by
  let b := (i + q*3^(k-ones l)*numerator l)/8
  have hb : j + 8*b = i + q*3^(k-ones l)*numerator l := by
    unfold b
    unfold Nat.ModEq at hij
    rw [Nat.mod_eq_of_lt hj] at hij
    rw [hij, Nat.mod_add_div]
  apply prev.transport _ _ (rotate_bij m 0) (rotate_bij m b)
  rintro x hx y _ ⟨w,hw,hc',he⟩
  refine ⟨w ++ l,by rw [List.length_append, hw, hl],by rw [ones_append]; omega,?_⟩
  have hz := mem_range.mp hx
  have h : (y+b)%2^m ≡ x + q*3^(k-ones l-ones w)*numerator w + b [MOD 2^m] :=
    (Nat.mod_modEq _ _).trans (he.add_right b)
  simp only [pack, add_zero, Nat.mod_eq_of_lt hz,ones_append,append_num,hl]
  rw [Nat.add_comm m 3, pow_add]
  apply ((h.mul_left' (2^3)).add_left j).trans
  have hpow : 3^(k-ones l) = 3^(k-(ones w+ones l))*3^(ones w) := by
    rw [← pow_add, show k-(ones w+ones l)+ones w=k-ones l by omega]
  apply congrArg (fun t => t % (2^3*2^m))
  rw [show k-ones l-ones w = k-(ones w+ones l) by omega]
  calc
    _ = (j+8*b) + 8*x + 8*(q*3^(k-(ones w+ones l))*numerator w) := by ring
    _ = _ := by rw [hb,hpow]; ring

theorem lift {m k : ℕ} {v a d s : ℝ} (cmp : Compare v) (hk : 3 ≤ k)
    (ha : 0 < a) (hsq : a^2 ≤ 1/10) (hd : 0 ≤ d) (hda : d*a ≤ 2/3)
    (hs : 0 < s) (hv : s^2 ≤ 1-v*a^2)
    (prev : ∀ j : ℕ, j ≤ 3 → Radius m (k-j) (d-j*a)) :
    Radius (m+3) k (s*d) := by
  intro q hq
  let u := q*3^(k-3)
  have hu : Odd u := hq.mul (Bellman.odd3 _)
  let H (i j x y : ℕ) := Row (m+3) k q (pack 3 (orient u i,x)) (pack 3 (orient u j,y))
  have cells (i : ℕ) (hi : i < 8) (j : ℕ) :
      Expands (shift (d-(cost (delta i j):ℝ)*a)) (range (2^m)) (H i j) := by
    obtain ⟨hl,ho,hc,_⟩ := chart (delta i j) (Nat.mod_lt _ (by decide))
    apply extend (q:=q) (k:=k) (i:=orient u i) (j:=orient u j) hl (by omega)
      (by rw [ho]; exact low hi hk) (Nat.mod_lt _ (by decide))
    rw [ho]
    exact prev _ hc q hq
  have product : Expands (shift (s*d)) (range 8 ×ˢ range (2^m))
      (fun x y => H x.1 y.1 x.2 y.2) := by
    classical
    have hn : 0 < ((range (2^m)).card : ℝ) := by rw [card_range]; positivity
    intro U hU V hV hUV
    rw [fiber_mean hU,fiber_mean hV,show ((range 8).card:ℝ) = 8 by norm_num]
    refine cmp ha hsq hd hda hs hv _ _ (fun _ _ => ⟨by positivity,
      (div_le_one hn).mpr (Nat.cast_le.mpr (card_filter_le _ _))⟩) (fun _ _ => by positivity) ?_
    intro i hi j hj
    apply cells i hi j _ (filter_subset _ _) _ (filter_subset _ _)
    intro x hx y hy hxy
    exact mem_filter.mpr ⟨hy,hUV (i,x) (mem_filter.mp hx).2 (j,y)
      (mem_product.mpr ⟨mem_range.mpr hj,hy⟩) hxy⟩
  have bij : Set.BijOn (pack 3 ∘ label u) ↑(range 8 ×ˢ range (2^m)) ↑(range (2^(m+3))) := by
    rw [Nat.add_comm m 3]
    exact (pack_bij 3 m).comp (labels hu m)
  exact product.transport _ _ bij bij (fun _ _ _ _ e => e)

#print axioms lift
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Oct
end
end
