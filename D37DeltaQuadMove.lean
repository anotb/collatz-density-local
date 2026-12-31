module
public import D37DeltaQuadType
public import D37ClipLiteLift
import Mathlib.Tactic.Ring

/-! The cost of a low displacement counts the marks of its four-bit
suffix. Multiplication by an odd number permutes the low indices. Each
fixed low move contributes a translation on the remaining high bits. -/

@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Quad

open Finset Gauss CollatzPosDens.Level.FixedTime _root_.CollatzLocal.Fold

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

private def bits : ℕ → BWord
  | 0  => [false,false,false,false]
  | 1  => [false,false,false,true]
  | 2  => [false,false,true,false]
  | 3  => [true,true,true,true]
  | 4  => [false,true,false,false]
  | 5  => [true,true,false,true]
  | 6  => [true,true,true,false]
  | 7  => [false,false,true,true]
  | 8  => [true,false,false,false]
  | 9  => [true,false,false,true]
  | 10 => [true,false,true,false]
  | 11 => [false,true,true,true]
  | 12 => [true,true,false,false]
  | 13 => [false,true,false,true]
  | 14 => [false,true,true,false]
  | _  => [true,false,true,true]

-- The suffix has its first mark normalized to one.  Each subsequent
-- coefficient is divided by three, and 3^4 is one modulo sixteen.
private theorem chart (r : ℕ) (hr : r < 16) :
    (bits r).length = 4 ∧ ones (bits r) = cost r ∧ cost r ≤ 4 ∧
      r ≡ 3^(5-cost r) * numerator (bits r) [MOD 16] := by
  have aux : ∀ t : Fin 16, (bits t.val).length = 4 ∧ ones (bits t.val) = cost t.val ∧
      cost t.val ≤ 4 ∧ t.val ≡ 3^(5-cost t.val) * numerator (bits t.val) [MOD 16] := by
    decide +kernel
  exact aux ⟨r,hr⟩

private def orient (u i : ℕ) := (u*i)%16

private theorem cancel_orient {u v i : ℕ} (he : u*v ≡ 1 [MOD 16]) (hi : i < 16) :
    orient u (orient v i) = i := by
  have g : orient u (orient v i) ≡ i [MOD 16] := by
    apply (Nat.mod_modEq _ _).trans
    apply ((Nat.mod_modEq (v*i) 16).mul_left u).trans
    rw [← mul_assoc]
    simpa only [one_mul] using he.mul_right i
  exact g.eq_of_lt_of_lt (Nat.mod_lt _ (by decide)) hi

private def label (u : ℕ) (p : ℕ × ℕ) := (orient u p.1,p.2)

private theorem labels {u : ℕ} (hu : Odd u) (m : ℕ) :
    Set.BijOn (label u) ↑(range 16 ×ˢ range (2^m)) ↑(range 16 ×ˢ range (2^m)) := by
  have he : u^3*u ≡ 1 [MOD 16] := by
    have aux : ∀ t : Fin 16, t.val%2 = 1 → t.val^4 % 16 = 1 := by decide +kernel
    obtain ⟨v,hv⟩ := hu
    unfold Nat.ModEq
    rw [← pow_succ, Nat.pow_mod]
    exact aux ⟨u%16,Nat.mod_lt _ (by decide)⟩ (show (u%16)%2 = 1 by omega)
  have hm (v : ℕ) : Set.MapsTo (label v) ↑(range 16 ×ˢ range (2^m))
      ↑(range 16 ×ˢ range (2^m)) :=
    fun _ h => mem_product.mpr
      ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),(mem_product.mp h).2⟩
  have h (p : ℕ × ℕ) (hp : p ∈ range 16 ×ˢ range (2^m)) : label (u^3) (label u p) = p :=
    Prod.ext (cancel_orient he (mem_range.mp (mem_product.mp hp).1)) rfl
  refine ⟨hm u,fun p hp q hq e =>
    (h p hp).symm.trans ((congrArg (label (u^3)) e).trans (h q hq)), ?_⟩
  intro p hp
  refine ⟨label (u^3) p, hm _ hp, ?_⟩
  rw [mul_comm] at he
  exact Prod.ext (cancel_orient he (mem_range.mp (mem_product.mp hp).1)) rfl

private theorem low {i j k q : ℕ} (hi : i < 16) (hk : 4 ≤ k) :
    orient (q*3^(k-1)) j ≡ orient (q*3^(k-1)) i +
       q*3^(k-cost (delta i j))*numerator (bits (delta i j)) [MOD 16] := by
  let u := q*3^(k-1)
  obtain ⟨_,_,hc,hm⟩ := chart (delta i j) (Nat.mod_lt _ (by decide))
  have hj : j ≡ i + delta i j [MOD 16] := by unfold Nat.ModEq delta; omega
  have hd : u * delta i j ≡ q*3^(k-cost (delta i j))*numerator (bits (delta i j)) [MOD 16] := by
    have e := hm.mul_left u
    unfold u at e
    rw [← mul_assoc (q*3^(k-1)) (3^(5-cost (delta i j))),
      mul_assoc q (3^(k-1)) (3^(5-cost (delta i j))), ← pow_add,
      show k-1+(5-cost (delta i j)) = k-cost (delta i j)+4 by omega,
      pow_add 3 (k-cost (delta i j)) 4] at e
    have hp : 3^4 ≡ 1 [MOD 16] := by decide
    apply e.trans
    simpa only [mul_one] using
      ((hp.mul_left (3^(k-cost (delta i j)))).mul_left q).mul_right (numerator (bits (delta i j)))
  apply (Nat.mod_modEq (u*j) 16).trans
  apply (hj.mul_left u).trans
  rw [mul_add]
  exact (Nat.mod_modEq (u*i) 16).symm.add hd

private theorem append_num (w l : BWord) :
    numerator (w ++ l) = 2^l.length * numerator w + 3^(ones w) * numerator l := by
  induction w with
  | nil => simp [ones,numerator]
  | cons b w ih =>
    cases b <;> simp [numerator,ih,ones,pow_succ,pow_add]
    ring

private theorem extend {m k q i j : ℕ} {t : ℝ} {l : BWord}
    (hl : l.length = 4) (hc : ones l ≤ k)
    (hij : j ≡ i + q*3^(k-ones l)*numerator l [MOD 16]) (hj : j < 16)
    (prev : Expands (shift t) (range (2^m)) (Row m (k-ones l) q)) :
    ExpandedAt (Row (m+4) k q) 4 m t i j := by
  let b := (i + q*3^(k-ones l)*numerator l)/16
  have hb : j + 16*b = i + q*3^(k-ones l)*numerator l := by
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
  rw [Nat.add_comm m 4, pow_add]
  apply ((h.mul_left' (2^4)).add_left j).trans
  have hpow : 3^(k-ones l) = 3^(k-(ones w+ones l))*3^(ones w) := by
    rw [← pow_add, show k-(ones w+ones l)+ones w=k-ones l by omega]
  apply congrArg (fun t => t % (2^4*2^m))
  rw [show k-ones l-ones w = k-(ones w+ones l) by omega]
  calc
    _ = (j+16*b) + 16*x + 16*(q*3^(k-(ones w+ones l))*numerator w) := by ring
    _ = _ := by rw [hb,hpow]; ring

theorem lift {m k : ℕ} {v a d s : ℝ} (cmp : Compare v) (hk : 4 ≤ k)
    (ha : 0 < a) (hd : 4*a < d) (hda : d*a ≤ 39/100)
    (hs : 0 < s) (hv : s^2 ≤ 1-v*a^2)
    (prev : ∀ j : ℕ, j ≤ 4 → Radius m (k-j) (d-j*a)) :
    Radius (m+4) k (s*d) := by
  intro q hq
  let u := q*3^(k-1)
  have hu : Odd u := hq.mul (show Odd (3:ℕ) from ⟨1,rfl⟩).pow
  let H (i j x y : ℕ) := Row (m+4) k q (pack 4 (orient u i,x)) (pack 4 (orient u j,y))
  have cells (i : ℕ) (hi : i < 16) (j : ℕ) :
      Expands (shift (d-(cost (delta i j):ℝ)*a)) (range (2^m)) (H i j) := by
    obtain ⟨hl,ho,hc,_⟩ := chart (delta i j) (Nat.mod_lt _ (by decide))
    apply extend (q:=q) (k:=k) (i:=orient u i) (j:=orient u j) hl (by omega)
      (by rw [ho]; exact low hi hk) (Nat.mod_lt _ (by decide))
    rw [ho]
    exact prev _ hc q hq
  have product : Expands (shift (s*d)) (range 16 ×ˢ range (2^m))
      (fun x y => H x.1 y.1 x.2 y.2) := by
    classical
    have hn : 0 < ((range (2^m)).card : ℝ) := by rw [card_range]; positivity
    intro U hU V hV hUV
    rw [fiber_mean hU,fiber_mean hV,show ((range 16).card:ℝ) = 16 by norm_num]
    refine cmp ha hd hda hs hv _ _ (fun _ _ => ⟨by positivity,
      (div_le_one hn).mpr (Nat.cast_le.mpr (card_filter_le _ _))⟩) (fun _ _ => by positivity) ?_
    intro i hi j hj
    apply cells i hi j _ (filter_subset _ _) _ (filter_subset _ _)
    intro x hx y hy hxy
    exact mem_filter.mpr ⟨hy,hUV (i,x) (mem_filter.mp hx).2 (j,y)
      (mem_product.mpr ⟨mem_range.mpr hj,hy⟩) hxy⟩
  have bij : Set.BijOn (pack 4 ∘ label u) ↑(range 16 ×ˢ range (2^m)) ↑(range (2^(m+4))) := by
    rw [Nat.add_comm m 4]
    exact (pack_bij 4 m).comp (labels hu m)
  exact product.transport _ _ bij bij (fun _ _ _ _ e => e)

#print axioms lift
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Quad
end
end
