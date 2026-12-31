module
public import D37DeltaIcePentaSmall
public import D37ClipLiteLift
import Mathlib.Tactic.Ring

/-! The cost of a low displacement counts the marks of its five-bit
suffix. Multiplication by an odd number permutes the low indices. Each
fixed low move contributes a translation on the remaining high bits. -/

@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Penta

open Finset Gauss CollatzPosDens.Level.FixedTime _root_.CollatzLocal.Fold

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

private def bits : ℕ → BWord
  | 0  => [false,false,false,false,false]
  | 1  => [false,false,false,false,true]
  | 2  => [false,false,false,true,false]
  | 3  => [true,true,true,true,true]
  | 4  => [false,false,true,false,false]
  | 5  => [true,true,true,false,true]
  | 6  => [true,true,true,true,false]
  | 7  => [true,false,false,true,true]
  | 8  => [false,true,false,false,false]
  | 9  => [true,true,false,false,true]
  | 10 => [true,true,false,true,false]
  | 11 => [true,false,true,true,true]
  | 12 => [true,true,true,false,false]
  | 13 => [false,false,true,false,true]
  | 14 => [false,false,true,true,false]
  | 15 => [true,true,false,true,true]
  | 16 => [true,false,false,false,false]
  | 17 => [true,false,false,false,true]
  | 18 => [true,false,false,true,false]
  | 19 => [false,true,true,true,true]
  | 20 => [true,false,true,false,false]
  | 21 => [false,true,true,false,true]
  | 22 => [false,true,true,true,false]
  | 23 => [false,false,false,true,true]
  | 24 => [true,true,false,false,false]
  | 25 => [false,true,false,false,true]
  | 26 => [false,true,false,true,false]
  | 27 => [false,false,true,true,true]
  | 28 => [false,true,true,false,false]
  | 29 => [true,false,true,false,true]
  | 30 => [true,false,true,true,false]
  | _  => [false,true,false,true,true]

-- Normalize the low word by the first mark. The factor 3^8 is one modulo 32.
private theorem chart (r : ℕ) (hr : r < 32) :
    (bits r).length = 5 ∧ ones (bits r) = cost r ∧ cost r ≤ 5 ∧
      r ≡ 3^(9-cost r) * numerator (bits r) [MOD 32] := by
  have aux : ∀ t : Fin 32, (bits t.val).length = 5 ∧ ones (bits t.val) = cost t.val ∧
      cost t.val ≤ 5 ∧ t.val ≡ 3^(9-cost t.val) * numerator (bits t.val) [MOD 32] := by
    decide +kernel
  exact aux ⟨r,hr⟩

private def orient (u i : ℕ) := (u*i)%32

private theorem cancel_orient {u v i : ℕ} (he : u*v ≡ 1 [MOD 32]) (hi : i < 32) :
    orient u (orient v i) = i := by
  have g : orient u (orient v i) ≡ i [MOD 32] := by
    apply (Nat.mod_modEq _ _).trans
    apply ((Nat.mod_modEq (v*i) 32).mul_left u).trans
    rw [← mul_assoc]
    simpa only [one_mul] using he.mul_right i
  exact g.eq_of_lt_of_lt (Nat.mod_lt _ (by decide)) hi

private def label (u : ℕ) (p : ℕ × ℕ) := (orient u p.1,p.2)

private theorem labels {u : ℕ} (hu : Odd u) (m : ℕ) :
    Set.BijOn (label u) ↑(range 32 ×ˢ range (2^m)) ↑(range 32 ×ˢ range (2^m)) := by
  have he : u^7*u ≡ 1 [MOD 32] := by
    have aux : ∀ t : Fin 32, t.val%2 = 1 → t.val^8 % 32 = 1 := by decide +kernel
    obtain ⟨v,hv⟩ := hu
    unfold Nat.ModEq
    rw [← pow_succ, Nat.pow_mod]
    exact aux ⟨u%32,Nat.mod_lt _ (by decide)⟩ (show (u%32)%2 = 1 by omega)
  have hm (v : ℕ) : Set.MapsTo (label v) ↑(range 32 ×ˢ range (2^m))
      ↑(range 32 ×ˢ range (2^m)) :=
    fun _ h => mem_product.mpr
      ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),(mem_product.mp h).2⟩
  have h (p : ℕ × ℕ) (hp : p ∈ range 32 ×ˢ range (2^m)) : label (u^7) (label u p) = p :=
    Prod.ext (cancel_orient he (mem_range.mp (mem_product.mp hp).1)) rfl
  refine ⟨hm u,fun p hp q hq e =>
    (h p hp).symm.trans ((congrArg (label (u^7)) e).trans (h q hq)), ?_⟩
  intro p hp
  refine ⟨label (u^7) p, hm _ hp, ?_⟩
  rw [mul_comm] at he
  exact Prod.ext (cancel_orient he (mem_range.mp (mem_product.mp hp).1)) rfl

private theorem low {i j k q : ℕ} (hi : i < 32) (hk : 5 ≤ k) :
    orient (q*3^(k-1)) j ≡ orient (q*3^(k-1)) i +
       q*3^(k-cost (delta i j))*numerator (bits (delta i j)) [MOD 32] := by
  let u := q*3^(k-1)
  obtain ⟨_,_,hc,hm⟩ := chart (delta i j) (Nat.mod_lt _ (by decide))
  have hj : j ≡ i + delta i j [MOD 32] := by unfold Nat.ModEq delta; omega
  have hd : u * delta i j ≡ q*3^(k-cost (delta i j))*numerator (bits (delta i j)) [MOD 32] := by
    have e := hm.mul_left u
    unfold u at e
    rw [← mul_assoc (q*3^(k-1)) (3^(9-cost (delta i j))),
      mul_assoc q (3^(k-1)) (3^(9-cost (delta i j))), ← pow_add,
      show k-1+(9-cost (delta i j)) = k-cost (delta i j)+8 by omega,
      pow_add 3 (k-cost (delta i j)) 8] at e
    have hp : 3^8 ≡ 1 [MOD 32] := by decide
    apply e.trans
    simpa only [mul_one] using
      ((hp.mul_left (3^(k-cost (delta i j)))).mul_left q).mul_right (numerator (bits (delta i j)))
  apply (Nat.mod_modEq (u*j) 32).trans
  apply (hj.mul_left u).trans
  rw [mul_add]
  exact (Nat.mod_modEq (u*i) 32).symm.add hd

private theorem append_num (w l : BWord) :
    numerator (w ++ l) = 2^l.length * numerator w + 3^(ones w) * numerator l := by
  induction w with
  | nil => simp [ones,numerator]
  | cons b w ih =>
    cases b <;> simp [numerator,ih,ones,pow_succ,pow_add]
    ring

private theorem extend {m k q i j r : ℕ} {t : ℝ} {l : BWord}
    (hl : l.length = r) (hc : ones l ≤ k)
    (hij : j ≡ i + q*3^(k-ones l)*numerator l [MOD (2^r)]) (hj : j < (2^r))
    (prev : Expands (shift t) (range (2^m)) (Row m (k-ones l) q)) :
    ExpandedAt (Row (m+r) k q) r m t i j := by
  let b := (i + q*3^(k-ones l)*numerator l)/(2^r)
  have hb : j + (2^r)*b = i + q*3^(k-ones l)*numerator l := by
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
  rw [Nat.add_comm m r, pow_add]
  apply ((h.mul_left' (2^r)).add_left j).trans
  have hpow : 3^(k-ones l) = 3^(k-(ones w+ones l))*3^(ones w) := by
    rw [← pow_add, show k-(ones w+ones l)+ones w=k-ones l by omega]
  apply congrArg (fun t => t % (2^r*2^m))
  rw [show k-ones l-ones w = k-(ones w+ones l) by omega]
  calc
    _ = (j+(2^r)*b) + (2^r)*x + (2^r)*(q*3^(k-(ones w+ones l))*numerator w) := by ring
    _ = _ := by rw [hb,hpow]; ring

theorem lift {m k : ℕ} {v a d s : ℝ} (cmp : Small v) (hk : 5 ≤ k)
    (ha : 0 < a) (hd : 5*a < d) (hda : d*a ≤ 22/100)
    (hs : 0 < s) (hv : s^2 ≤ 1-v*a^2)
    (prev : ∀ j : ℕ, j ≤ 5 → Radius m (k-j) (d-j*a)) :
    Radius (m+5) k (s*d) := by
  intro q hq
  let u := q*3^(k-1)
  have hu : Odd u := hq.mul (show Odd (3:ℕ) from ⟨1,rfl⟩).pow
  let H (i j x y : ℕ) := Row (m+5) k q (pack 5 (orient u i,x)) (pack 5 (orient u j,y))
  have cells (i : ℕ) (hi : i < 32) (j : ℕ) :
      Expands (shift (d-(cost (delta i j):ℝ)*a)) (range (2^m)) (H i j) := by
    obtain ⟨hl,ho,hc,_⟩ := chart (delta i j) (Nat.mod_lt _ (by decide))
    apply extend (r:=5) (q:=q) (k:=k) (i:=orient u i) (j:=orient u j) hl (by omega)
      (by rw [ho]; exact low hi hk) (Nat.mod_lt _ (by decide))
    rw [ho]
    exact prev _ hc q hq
  have product : Expands (shift (s*d)) (range 32 ×ˢ range (2^m))
      (fun x y => H x.1 y.1 x.2 y.2) := by
    classical
    have hn : 0 < ((range (2^m)).card : ℝ) := by rw [card_range]; positivity
    intro U hU V hV hUV
    rw [fiber_mean hU,fiber_mean hV,show ((range 32).card:ℝ) = 32 by norm_num]
    refine cmp ha hd hda hs hv _ _ (fun _ _ => ⟨by positivity,
      (div_le_one hn).mpr (Nat.cast_le.mpr (card_filter_le _ _))⟩) (fun _ _ => by positivity) ?_
    intro i hi j hj
    apply cells i hi j _ (filter_subset _ _) _ (filter_subset _ _)
    intro x hx y hy hxy
    exact mem_filter.mpr ⟨hy,hUV (i,x) (mem_filter.mp hx).2 (j,y)
      (mem_product.mpr ⟨mem_range.mpr hj,hy⟩) hxy⟩
  have bij : Set.BijOn (pack 5 ∘ label u) ↑(range 32 ×ˢ range (2^m)) ↑(range (2^(m+5))) := by
    rw [Nat.add_comm m 5]
    exact (pack_bij 5 m).comp (labels hu m)
  exact product.transport _ _ bij bij (fun _ _ _ _ e => e)

private def binary (a : ℝ) (i j : ℕ) := if i = j then (0:ℝ) else a

private theorem binary_bound {a d t : ℝ} (ha : 0 < a) (hd : 0 < d) (ht : 0 < t)
    (hs : t^2 ≤ d^2*(1-a^2/4)) : DigitBound (range 2) (binary a) (t/d) := by
  have hh : (t/d)^2 ≤ 1-a^2/4 := by
    rw [div_pow,div_le_iff₀ (pow_pos hd _),mul_comm (1-a^2/4)]
    exact hs
  refine DigitBound.of_range (D := a) ⟨0,by decide⟩ (div_pos ht hd) ?_ ?_ ?_ ?_
  · intro i _
    simp [binary]
  · intro i _ j _ k _
    by_cases he : i = j
    · simp [binary,he]
    by_cases hf : j = k
    · simp [binary,hf]
    simp only [binary,ite_eq_right he,ite_eq_right hf]
    split <;> linarith only [ha]
  · intro i _ j _
    unfold binary
    split <;> linarith only [ha]
  · linarith only [hh]

theorem one : Clip.One := by
  intro m k a d t hk ha hd ht hs stay mark q hq
  let R (i j x y : ℕ) := Row (m+1) k q (pack 1 (i,x)) (pack 1 (j,y))
  have cells (i : ℕ) (hi : i ∈ range 2) (j : ℕ) (hj : j ∈ range 2) :
      Expands (shift (d-binary a i j)) (range (2^m)) (R i j) := by
    rw [mem_range] at hi hj
    by_cases he : i = j
    · subst j
      rw [binary,ite_eq_left rfl,sub_zero]
      apply extend (r:=1) (q:=q) (k:=k) (i:=i) (j:=i) (l:=[false]) rfl
        (show 0 ≤ k by omega) _ hi
      · exact stay q hq
      · simp [numerator,Nat.ModEq]
    rw [binary,ite_eq_right he]
    have hodd : Odd (q*3^(k-1)) := hq.mul (show Odd (3:ℕ) from ⟨1,rfl⟩).pow
    have hlow : j ≡ i + q*3^(k-1) [MOD 2] := by
      obtain ⟨u,hu⟩ := hodd
      unfold Nat.ModEq
      omega
    apply extend (r:=1) (q:=q) (k:=k) (i:=i) (j:=j) (l:=[true]) rfl hk _ hj
    · exact mark q hq
    · simpa only [show ones [true] = 1 by rfl,show numerator [true] = 1 by rfl,mul_one,pow_one]
        using hlow
  have hp := (binary_bound ha hd ht hs).product (T:=range (2^m)) (H:=R)
    ⟨0,mem_range.mpr (by positivity)⟩ hd.le cells
  rw [div_mul_cancel₀ _ hd.ne'] at hp
  have hb : Set.BijOn (pack 1) ↑(range 2 ×ˢ range (2^m)) ↑(range (2^(m+1))) := by
    rw [Nat.add_comm m 1]
    exact pack_bij 1 m
  exact hp.transport _ _ hb hb (fun _ _ _ _ e => e)

theorem full {m k : ℕ} {t : ℝ} (hk : m ≤ k) : Radius m k t := by
  induction m generalizing k t with
  | zero =>
    intro q _ U hu V hv he
    have hsub : U ⊆ V := fun i hi => he i hi i (hu hi) (row_diag _ _ _ _)
    rcases U.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
    · simp
    have eq : U = range (2^0) := by
      apply Subset.antisymm hu
      intro i hi
      have h₁ := mem_range.mp (hu hx)
      have h₂ := mem_range.mp hi
      rw [pow_zero] at h₁ h₂
      rwa [show i = x by omega]
    have eq' : V = range (2^0) := Subset.antisymm hv (eq ▸ hsub)
    rw [eq,eq',div_self (by rw [card_range]; positivity),shift_one]
  | succ m ih =>
    let u := max t 1
    have hp : 0 < u := zero_lt_one.trans_le (le_max_right _ _)
    apply thin (le_max_left t 1)
    refine one (a:=1) (d:=2*u) (by omega) zero_lt_one (by positivity) hp ?_
      (ih (by omega)) (ih (by omega))
    change u^2 ≤ _
    linarith only [sq_nonneg u]

#print axioms lift
#print axioms one
#print axioms full
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Penta
end
end
