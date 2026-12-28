module
public import D37Lite
public import D37LadderCore

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Ladder
set_option maxHeartbeats 18000000
set_option maxRecDepth 12288
set_option exponentiation.threshold 500000


open Premium (exp)
open Lite (Witness D K B Coarse Good mem_coarse Valid Advance advance grow_lifts Geometry laws profile)
open Finset Opening _root_.CollatzLocal.Five _root_.CollatzLocal.Fold CollatzPosDens.Level.FixedTime

def Entry (w p : ℕ → ℕ) (k : ℕ) (G : Finset ℕ) : Prop :=
  ∀ i < k, ∀ a : ℕ, a = 1 ∨ a = 2 →
    ∃ A : Finset ℕ, 3^(340 + 49) * p i ≤ 1000000 * A.card ∧
      ∀ x ∈ A, x < 3^(340+50) ∧ x % 3 = a ∧ Good G 340 (w i) x

variable {G : Finset ℕ} {k d i z m n x : ℕ} {w p : ℕ → ℕ}
private theorem init_card {q i : ℕ} {A G : Finset ℕ} (hq : 0 < q)
    (hA : ∀ x ∈ A, x < 3^q ∧ x%3=i ∧ x ∈ G) :
    bad G q 0 0 i + A.card ≤ 3^(q-1) := by
  classical
  let u := range (3^(q-1))
  let p := fun a => Routed G q 0 0 (i+3*a)
  have h : A.card ≤ (u.filter p).card := by
    apply card_le_card_of_injOn fun x => x/3
    · intro x hx
      obtain ⟨hb,hd,hg⟩ := hA x hx
      have he : i+3*(x/3) = x := by rw [← hd,Nat.mod_add_div]
      refine mem_filter.mpr ⟨mem_range.mpr ?_,?_⟩
      · rw [show 3^q=3*3^(q-1) by rw [← pow_succ',show q-1+1=q by omega]] at hb
        change x / 3 < 3^(q-1)
        omega
      · unfold p
        rw [he]
        exact ⟨[],rfl,rfl,x,hg,hb,by simp [numerator,Nat.ModEq]⟩
    · intro x hx y hy e
      change x/3 = y/3 at e
      have := (hA x hx).2.1.trans (hA y hy).2.1.symm
      omega
  have he : (u.filter (fun a => ¬ p a)).card + (u.filter p).card = 3^(q-1) := by
    rw [add_comm,card_filter_add_card_filter_not,card_range]
  exact (Nat.add_le_add_left h _).trans_eq he

private theorem split_nat (f : ℕ → ℕ) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    ∑ x ∈ range (m*n), f x =
    ∑ a ∈ range m, ∑ b ∈ range n, f (a+m*b) := by
  trans ∑ p ∈ range m ×ˢ range n, f (p.1+m*p.2)
  swap
  · rw [sum_product]
  symm
  refine sum_bij (fun ab _ => ab.1 + m*ab.2) ?_ ?_ ?_ ?_
  · intro a ha
    exact mem_range.mpr (lift_lt (mem_range.mp (mem_product.mp ha).1)
      (mem_range.mp (mem_product.mp ha).2))
  · intro a ha b hb he
    have h₁ := mem_range.mp (mem_product.mp ha).1
    have h₂ := mem_range.mp (mem_product.mp hb).1
    have hz := congrArg (· % m) he
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h₁,Nat.mod_eq_of_lt h₂] at hz
    rw [hz] at he
    exact Prod.ext hz (Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel he))
  · intro b hb
    refine ⟨(b%m,b/m),mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm),
      mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).mpr ?_)⟩,Nat.mod_add_div b m⟩
    exact (mem_range.mp hb).trans_eq (mul_comm _ _)
  · intros
    rfl


private theorem initial_price {N p a u : ℕ}
    (h : (1000000-p)^65536 * 2^d ≤ 1000000^65536)
    (ht : N*p ≤ 1000000*a) (ha : u+a ≤ N) :
    u^65536 * 2^d ≤ N^65536 := by
  have hs : 1000000*u ≤ (1000000-p)*N := by
    rw [Nat.sub_mul,mul_comm p]
    omega
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 1000000^65536)
  calc
    _ = (1000000*u)^65536 * 2^d := by rw [mul_pow,mul_assoc]
    _ ≤ ((1000000-p)*N)^65536 * 2^d :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs _)
    _ = ((1000000-p)^65536 * 2^d) * N^65536 := by rw [mul_pow,mul_right_comm]
    _ ≤ _ := Nat.mul_le_mul_right _ h


def SourceCell (w : ℕ → ℕ) (G : Finset ℕ) (i : ℕ) :=
  Cell (Coarse G 340 (w i)) 340

theorem first_cell {s : Witness} (hr : Ready w p k s n)
    (seed : Entry w p k G) (hi : i < k) :
    Valid (SourceCell w G i) (s.coarse i 0) := by
  have h : initial p s i = true := Prior.scan_at hr.first (Nat.zero_le i) (by omega)
  simp only [initial,Bool.and_eq_true,decide_eq_true_eq] at h
  unfold Valid SourceCell
  rw [h.1.1.1,h.1.1.2]
  intro a ha
  obtain ⟨A,hA,hx⟩ := seed i hi a ha
  have hmem (x : ℕ) (hz : x ∈ A) :
      x < 3^(340+50) ∧ x%3=a ∧ x ∈ Coarse G 340 (w i) := by
    obtain ⟨hl,hd,hg⟩ := hx x hz
    exact ⟨hl,hd,mem_coarse.mpr ⟨hl,hg⟩⟩
  exact initial_price h.2 hA (init_card (by decide) hmem)


open Classical in
private theorem point_cost {f : ℕ → Prop} (hw : w k = 8192)
    (h : ∀ i < k, ¬ f i → 8192*x ≤ w i*n) (hx : x ≤ n) :
    8192*x ≤ (w 0 + ∑ i ∈ range k, (w (i+1)-w i)*(if f i then 1 else 0))*n := by
  have part (j : ℕ) (hj : j ≤ k) :
      min (8192*x) (w j*n) ≤ (w 0 + ∑ i ∈ range j, (w (i+1)-w i)*(if f i then 1 else 0))*n := by
    induction j with
    | zero => simp
    | succ j ih =>
      have old := ih (by omega)
      rw [sum_range_succ,← add_assoc,add_mul]
      by_cases hf : f j
      · rw [ite_eq_left hf,mul_one]
        have inc : w (j+1)*n ≤ w j*n + (w (j+1)-w j)*n := by
          rw [← add_mul]
          exact Nat.mul_le_mul_right _ (by omega)
        omega
      · have hs := h j hj hf
        omega
  have total := part k le_rfl
  rw [hw,min_eq_left (Nat.mul_le_mul_left 8192 hx)] at total
  exact total

open Classical in
private theorem add_counts {p : ℕ → ℕ → Prop} {f : ℕ → Prop}
    (hw : w k = 8192) (hm : 0 < m) (h : ∀ a, ∀ i < k, ¬ p i a →
      8192 * #{v ∈ range n | f (a+m*v)} ≤ w i*n) :
    8192 * #{v ∈ range (m*n) | f v} ≤
      (w 0*m + ∑ i ∈ range k, (w (i+1)-w i)*#{x ∈ range m | p i x})*n := by
  rw [card_filter,split_nat _ hm,mul_sum]
  have hs (a : ℕ) :
      8192 * (∑ v ∈ range n, if f (a+m*v) then 1 else 0) ≤
        (w 0 + ∑ i ∈ range k, (w (i+1)-w i)*(if p i a then 1 else 0))*n := by
    rw [← card_filter]
    exact point_cost (f:=fun i => p i a) hw (h a)
      ((card_filter_le _ _).trans_eq (card_range _))
  refine (sum_le_sum fun a _ => hs a).trans_eq ?_
  rw [← sum_mul,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm m (w 0),sum_comm]
  simp only [← mul_sum,card_filter]

noncomputable def boxes (n : ℕ) (p : ℕ → Prop) : ℕ := by
  classical
  exact ((range n).filter p).card

private theorem boxes_eq (n : ℕ) (p : ℕ → Prop) [dp : DecidablePred p] :
    boxes n p = ((range n).filter p).card := by
  have e : (fun x => Classical.propDecidable (p x)) = dp := Subsingleton.elim _ _
  change (@Finset.filter ℕ p (fun x => Classical.propDecidable (p x)) (range n)).card = _
  rw [e]

private theorem boxes_bad (G : Finset ℕ) (q R C i : ℕ) :
    bad G q R C i = boxes (3^(q+R-1)) (fun x => ¬Routed G q R C (i+3*x)) := by
  classical
  unfold bad
  exact (boxes_eq _ _).symm


private theorem add_boxes {p : ℕ → ℕ → Prop} {f : ℕ → Prop}
    (hw : w k = 8192) (hm : 0 < m) (h : ∀ a, ∀ i < k, ¬ p i a →
      8192 * boxes n (fun v => f (a+m*v)) ≤ w i*n) :
    8192 * boxes (m*n) f ≤
      (w 0*m + ∑ i ∈ range k, (w (i+1)-w i)*boxes m (p i))*n := by
  unfold boxes at *
  exact add_counts hw hm h

theorem bad_tiers (hw : w k = 8192) (G : Finset ℕ) (R C i : ℕ) :
    8192 * bad G 1610 R C i ≤
      (w 0*3^(390+R-1) + ∑ j ∈ range k,
        (w (j+1)-w j)*bad (Coarse G 340 (w j)) 390 R C i) * 3^1220 := by
  classical
  let p := fun j x => ¬ Routed (Coarse G 340 (w j)) 390 R C (i+3*x)
  let f := fun x => ¬ Routed G 1610 R C (i+3*x)
  let m : ℕ := 3^(390+R-1)
  have he : 3^(390+R) = 3*m := by
    unfold m
    rw [← pow_succ',show 390+R-1+1=390+R by omega]
  have hsize : 3^(1610+R-1) = m*3^1220 := by
    unfold m
    rw [← pow_add,show 390+R-1+1220=1610+R-1 by omega]
  simp only [boxes_bad,hsize]
  apply add_boxes (p:=p) (f:=f) (m:=m) (n:=3^1220) hw (by unfold m; positivity)
  intro a j _ hj
  have hg := grow_lifts (not_not.mp hj : Routed (Coarse G 340 (w j)) 390 R C (i+3*a))
  rw [he] at hg
  unfold f
  rw [boxes_eq]
  simpa only [mul_add,← add_assoc,← mul_assoc] using hg

private theorem round_coarse {e : ℕ} (h : x^65536 * 2^(256*e) ≤ m^65536)
    (he : e < 4096) : x * 274877906944 ≤ m * Prior.upper e := by
  have hu : x^256*2^e ≤ m^256 := by
    apply (Nat.pow_le_pow_iff_left (by decide : (256:ℕ) ≠ 0)).mp
    rw [mul_pow,← pow_mul,← pow_mul,← pow_mul, Nat.mul_comm e]
    exact h
  apply (Nat.pow_le_pow_iff_left (by decide : (256:ℕ) ≠ 0)).mp
  calc
    _ = x^256 * 2^9728 := by rw [mul_pow,show (274877906944:ℕ)^256 = 2^9728 by decide +kernel]
    _ ≤ x^256 * (Prior.upper e ^ 256 * 2^e) :=
      Nat.mul_le_mul_left _ (Prior.upper_enclosed he)
    _ = x^256 * 2^e * Prior.upper e ^ 256 := by rw [mul_assoc,mul_comm (2^e)]
    _ ≤ m^256 * Prior.upper e ^ 256 := Nat.mul_le_mul_right _ hu
    _ = _ := (mul_pow _ _ _).symm

private theorem finish_price {p : ℕ} (he : d = 256 * (d/256))
    (hp : p^256 * 2^(d/256) ≤ 2^13056)
    (hx : x * 2^51 ≤ m*p) : x^65536 * 2^d ≤ m^65536 := by
  have h : x^256*2^(d/256) ≤ m^256 := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^13056)
    calc
      _ = (x*2^51)^256 * 2^(d/256) := by rw [mul_pow,← pow_mul,mul_right_comm,show (51:ℕ)*256=13056 by decide]
      _ ≤ (m*p)^256 * 2^(d/256) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hx _)
      _ = m^256 * (p^256 * 2^(d/256)) := by rw [mul_pow,mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ hp
  have hf := Nat.pow_le_pow_left h 256
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul, Nat.mul_comm (d/256), ← he] at hf
  exact hf


theorem payment_eq (w : ℕ → ℕ) (z k : ℕ) :
    payment w z k = w 0*274877906944 + ∑ i ∈ range k, (w (i+1)-w i)*Prior.upper (exp z i) := by
  induction k with
  | zero => simp [payment]
  | succ k ih => rw [payment,ih,sum_range_succ,add_assoc]

private theorem paid {f : ℕ → ℕ}
    (hy : 8192*x ≤ (w 0*m + ∑ j ∈ range k, (w (j+1)-w j)*f j)*n)
    (h : ∀ j < k, (f j)^65536 * 2^(256*exp z j) ≤ m^65536) :
    x * 2^51 ≤ (m*n)*payment w z k := by
  have hs : (w 0*m + ∑ j ∈ range k, (w (j+1)-w j)*f j)*274877906944 ≤ m*payment w z k := by
    rw [payment_eq,add_mul,mul_add,sum_mul,mul_sum]
    refine Nat.add_le_add (le_of_eq (by ring)) (sum_le_sum fun j hj => ?_)
    rw [mul_assoc,mul_left_comm m]
    exact Nat.mul_le_mul_left _ (round_coarse (h j (mem_range.mp hj)) (Nat.mod_lt _ (by decide)))
  calc
    _ = 8192*x*274877906944 := by ring
    _ ≤ ((w 0*m + ∑ j ∈ range k, (w (j+1)-w j)*f j)*n)*274877906944 := Nat.mul_le_mul_right _ hy
    _ ≤ (m*payment w z k)*n := by rw [mul_right_comm]; exact Nat.mul_le_mul_right _ hs
    _ = _ := by ring

theorem stairs (hw : w k = 8192) (G : Finset ℕ) :
    Stair w k (SourceCell w G) (Cell G 1560) := by
  intro z hz h i hi
  simp only [invoice,Bool.and_eq_true,decide_eq_true_eq] at hz
  let R := 13*K z
  let C := 78*K z + 12*B z
  change bad G 1610 R C i ^65536 * 2^(D z) ≤ (3^(1610+R-1))^65536
  have he : 3^(1610+R-1) = 3^(390+R-1)*3^1220 := by
    rw [← pow_add,show 390+R-1+1220=1610+R-1 by omega]
  rw [he]

  exact finish_price hz.1 hz.2
    (paid (z:=z) (f:=fun j => bad (Coarse G 340 (w j)) 390 R C i)
      (bad_tiers hw G R C i) (fun j hj => h j hj i hi))

theorem run {s : Witness} (hr : Ready w p k s n) (hs : s.profile = profile)
    (h : Entry w p k G) (hm : Geometry) : Valid (Cell G 1560) (s.fine n) := by
  have hc (i : ℕ) (_hi : i < k) : Advance (SourceCell w G i) :=
    advance (Coarse G 340 (w i)) 340
  have hh (i : ℕ) (hi : i < k) (j : ℕ) (hj : j ≤ s.top i) :
      Valid (SourceCell w G i) (s.coarse i j) :=
    sheet_sound hr hs hi (hc _ hi) (laws hm _ 340) (first_cell hr h hi) hj
  exact fine_sound hr hs (advance G 1560) hc (laws hm G 1560) hh
    (stairs hr.terminal G) (Nat.le_refl n)

#print axioms first_cell
#print axioms bad_tiers
#print axioms payment_eq
#print axioms stairs
#print axioms run
end CollatzLocal.Narrow.DensityRoute.Port.Ladder
end
