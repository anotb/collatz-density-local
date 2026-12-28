module
public import D37LiteSeed
public import D37LitePrices
public import D37LiteLaw

/-! One coarse depth, three tolerance tests, and the rank-13-only cascade. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Lite

open Finset Opening _root_.CollatzLocal.Five _root_.CollatzLocal.Fold CollatzPosDens.Level.FixedTime
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

variable {G : Finset ℕ} {q k b d i j z w m n t x R C : ℕ}

theorem advance (G : Finset ℕ) (q : ℕ) : Advance (Cell G q) := by
  intro u a z k b d h hu ha hd
  have h₀ : Cell G q u (b+3*(k-u)) d := h.mono ha hd
  clear h ha hd
  induction k, hu using Nat.le_induction generalizing b with
  | base => simpa using h₀
  | succ k hk ih =>
    have hs : Cell G q u (b + 3 + 3 * (k-u)) d := by
      rwa [show b+3+3*(k-u) = b+3*(k+1-u) by omega]
    exact (ih (b:=b+3) hs).advance le_rfl le_rfl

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

def SourceCell (G : Finset ℕ) (i : ℕ) :=
  Cell (Coarse G 340 (wOf i)) 340

theorem first_cell (seed : Seed G) (hi : i < 3) :
    Valid (SourceCell G i) (ledger.coarse i 0) := by
  have h : initial ledger i = true := Prior.scan_at first (Nat.zero_le _) hi
  simp only [initial,Bool.and_eq_true,decide_eq_true_eq] at h
  unfold Valid SourceCell
  rw [h.1.1.1,h.1.1.2]
  intro a ha
  obtain ⟨A,hA,hx⟩ := seed i hi a ha
  have hmem (x : ℕ) (hz : x ∈ A) :
      x < 3^(340+50) ∧ x%3=a ∧ x ∈ Coarse G 340 (wOf i) := by
    obtain ⟨hl,hd,hg⟩ := hx x hz
    exact ⟨hl,hd,mem_coarse.mpr ⟨hl,hg⟩⟩
  exact initial_price h.2 hA (init_card (by decide) hmem)

open Classical in
theorem grow_lifts (h : Routed (Coarse G 340 w) 390 R C x) :
    8192 * #{v ∈ range (3^1220) |
      ¬ Routed G 1610 R C (x + 3^(390+R)*v)} ≤ w * 3^1220 := by
  obtain ⟨p,hp,hr,z,hz,hb,hc⟩ := h
  obtain ⟨t,ht⟩ := lift_congruence 1220 hc
  have hmax : 8192 * #{j ∈ range (3^1220) | z + 3^390*j ∉ G} ≤ w*3^1220 :=
    (mem_coarse.mp hz).2
  refine le_trans (Nat.mul_le_mul_left _ ?_) hmax
  apply card_le_card_of_injOn fun v => (t + 2^C*v)%3^1220
  · intro v hv
    have hl := Nat.mod_lt (t + 2^C*v) (by positivity : 0 < 3^1220)
    refine mem_filter.mpr ⟨mem_range.mpr hl,fun hg => (mem_filter.mp hv).2 ?_⟩
    have hv' := lift_lt hb hl
    rw [← pow_add] at hv'
    exact ⟨p,hp,hr,_,hg,hv',ht v⟩
  · intro a ha b hb e
    exact high_injective C 1220 t (mem_filter.mp ha).1 (mem_filter.mp hb).1 e

open Classical in
private theorem point_cost {p : ℕ → Prop}
    (h : ∀ i < 3, ¬ p i → 8192*x ≤ wOf i*n)
    (hx : x ≤ n) :
    8192*x ≤ (3 + 5*(if p 0 then 1 else 0) + 120*(if p 1 then 1 else 0) +
        8064*(if p 2 then 1 else 0))*n := by
  have h0 : ¬p 0 → 8192*x ≤ 3*n := h 0 (by decide)
  have h1 : ¬p 1 → 8192*x ≤ 8*n := h 1 (by decide)
  have h2 : ¬p 2 → 8192*x ≤ 128*n := h 2 (by decide)
  by_cases a : p 0
  · rw [ite_eq_left a]
    by_cases b : p 1
    · rw [ite_eq_left b]
      by_cases c : p 2
      · rw [ite_eq_left c]
        exact Nat.mul_le_mul_left _ hx
      · rw [ite_eq_right c]
        exact h2 c
    · have hh := h1 b
      rw [ite_eq_right b]
      split <;> omega
  · have hh := h0 a
    rw [ite_eq_right a]
    split_ifs <;> omega

open Classical in
private theorem three_count {p : ℕ → ℕ → Prop} {f : ℕ → Prop}
    (hm : 0 < m) (h : ∀ a, ∀ i < 3, ¬ p i a →
      8192 * #{v ∈ range n | f (a+m*v)} ≤ wOf i*n) :
    8192 * #{v ∈ range (m*n) | f v} ≤
      (3*m + 5*#{x ∈ range m | p 0 x} + 120*#{x ∈ range m | p 1 x} +
       8064*#{x ∈ range m | p 2 x})*n := by
  rw [card_filter,split_nat _ hm,mul_sum]
  have hs (a : ℕ) :
      8192 * (∑ v ∈ range n, if f (a+m*v) then 1 else 0) ≤
        (3 + 5*(if p 0 a then 1 else 0) + 120*(if p 1 a then 1 else 0) +
        8064*(if p 2 a then 1 else 0))*n := by
    rw [← card_filter]
    exact point_cost (p:=fun i => p i a) (h a)
      ((card_filter_le _ _).trans_eq (card_range _))
  refine (sum_le_sum fun a _ => hs a).trans_eq ?_
  rw [← sum_mul]
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_range, card_filter,
    Nat.cast_id]
  ring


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

private theorem three_boxes {p : ℕ → ℕ → Prop} {f : ℕ → Prop}
    (hm : 0 < m) (h : ∀ a, ∀ i < 3, ¬ p i a →
      8192 * boxes n (fun v => f (a+m*v)) ≤ wOf i*n) :
    8192 * boxes (m*n) f ≤
      (3*m + 5*boxes m (p 0) + 120*boxes m (p 1) + 8064*boxes m (p 2))*n := by
  unfold boxes at *
  exact three_count hm h

theorem bad_three (G : Finset ℕ) (R C i : ℕ) :
    8192 * bad G 1610 R C i ≤
      (3*3^(390+R-1) + 5*bad (Coarse G 340 3) 390 R C i +
        120*bad (Coarse G 340 8) 390 R C i +
        8064*bad (Coarse G 340 128) 390 R C i) * 3^1220 := by
  classical
  let p := fun j x => ¬ Routed (Coarse G 340 (wOf j)) 390 R C (i+3*x)
  let f := fun x => ¬ Routed G 1610 R C (i+3*x)
  let m : ℕ := 3^(390+R-1)
  have he : 3^(390+R) = 3*m := by
    unfold m
    rw [← pow_succ',show 390+R-1+1=390+R by omega]
  have hsize : 3^(1610+R-1) = m*3^1220 := by
    unfold m
    rw [← pow_add,show 390+R-1+1220=1610+R-1 by omega]
  simp only [boxes_bad,hsize]
  apply three_boxes (p:=p) (f:=f) (m:=m) (n:=3^1220) (by unfold m; positivity)
  intro a j _ hj
  have hg := grow_lifts (not_not.mp hj : Routed (Coarse G 340 (wOf j)) 390 R C (i+3*a))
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

private theorem paid {x₀ x₁ x₂ : ℕ}
    (hy : 8192*x ≤ (3*m + 5*x₀ + 120*x₁ + 8064*x₂)*n)
    (h₀ : x₀^65536 * 2^(256*exp z 0) ≤ m^65536)
    (h₁ : x₁^65536 * 2^(256*exp z 1) ≤ m^65536)
    (h₂ : x₂^65536 * 2^(256*exp z 2) ≤ m^65536) :
    x * 2^51 ≤ (m*n)*pay z := by
  have ha := round_coarse h₀ (Nat.mod_lt _ (by decide))
  have hb := round_coarse h₁ (Nat.mod_lt _ (by decide))
  have hc := round_coarse h₂ (Nat.mod_lt _ (by decide))
  have hs : (3*m + 5*x₀ + 120*x₁ + 8064*x₂)*274877906944 ≤ m*pay z := by
    unfold pay
    simp only [mul_add,add_mul]
    linarith only [ha,hb,hc]
  calc
    _ = 8192*x*274877906944 := by ring
    _ ≤ ((3*m + 5*x₀ + 120*x₁ + 8064*x₂)*n)*274877906944 := Nat.mul_le_mul_right _ hy
    _ ≤ (m*pay z)*n := by rw [mul_right_comm];exact Nat.mul_le_mul_right _ hs
    _ = _ := by ring

theorem stairs (G : Finset ℕ) : Stair (SourceCell G) (Cell G 1560) := by
  intro z hz h i hi
  simp only [bill,Bool.and_eq_true,decide_eq_true_eq] at hz
  let R := 13*K z
  let C := 78*K z + 12*B z
  change bad G 1610 R C i ^65536 * 2^(D z) ≤ (3^(1610+R-1))^65536
  have he : 3^(1610+R-1) = 3^(390+R-1)*3^1220 := by
    rw [← pow_add,show 390+R-1+1220=1610+R-1 by omega]
  rw [he]
  exact finish_price hz.1 hz.2
    (paid (z:=z) (bad_three G R C i) (h 0 (by decide) i hi)
      (h 1 (by decide) i hi) (h 2 (by decide) i hi))

theorem run {G : Finset ℕ} (h : Seed G) (hm : Geometry) :
    Cell G 1560 37 2076 1473773 := by
  have hc (i : ℕ) (_hi : i < 3) : Advance (SourceCell G i) :=
    advance (Coarse G 340 (wOf i)) 340
  have hw (i : ℕ) (hi : i < 3) (j : ℕ) (hj : j ≤ ledger.top i) :
      Valid (SourceCell G i) (ledger.coarse i j) :=
    sheet_sound ready rfl hi (hc _ hi) (laws hm _ 340) (first_cell h hi) hj
  have hf := fine_sound ready rfl (advance G 1560) hc (laws hm G 1560) hw
    (stairs G) (Nat.le_refl peak)
  unfold Valid at hf
  rwa [output.1,output.2.1,output.2.2] at hf

#print axioms advance
#print axioms first_cell
#print axioms grow_lifts
#print axioms bad_three
#print axioms stairs
#print axioms run

end CollatzLocal.Narrow.DensityRoute.Port.Lite
end
