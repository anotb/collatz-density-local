module
public import D37Endpoint
public import D37DeltaBloomTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Price both terminal patterns allowing just one doubling. The
exceptional endpoints need only the unshifted coordinates. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Decode.Cycle
open Finset Endpoint Packed
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000
variable {m Q v : ℕ} {p : ℚ} {u : List ℕ}
variable {T : Finset Label} {B : Finset ℕ} {P : Prices} {r d : ℤ}

theorem edge_count (ok : ∀ l ∈ T, l.ok m (range (3^m))) (hb : ∀ l ∈ T, Both m B l)
    (hr : ∀ l ∈ T, l.r=r) (hd : ∀ l ∈ T, l.d=d) :
    T.card ≤ B.card := by
  have eq {s t : Label} (hs : s ∈ T) (ht : t ∈ T) :
      3^(-r).toNat*(s.x:ℤ) - 3^r.toNat*s.y ≡
      3^(-r).toNat*(t.x:ℤ) - 3^r.toNat*t.y [ZMOD (3:ℤ)^m] := by
    have h := eqmod (ok _ hs)
    have g := eqmod (ok _ ht)
    rw [hr s hs,hd s hs] at h
    rw [hr t ht,hd t ht] at g
    exact h.symm.trans g
  rcases le_total 0 r with pos | neg
  · apply card_le_card_of_injOn Label.y (fun z hz => (hb _ hz).2.1)
    intro s hs t ht h
    change s.y=t.y at h
    have g := eq hs ht
    rw [h,show (-r).toNat=0 by omega,pow_zero,one_mul,one_mul] at g
    have hx := small_eq (rotX (ok _ hs)).1 (rotX (ok _ ht)).1
      (by simpa only [sub_add_cancel] using g.add_right (3^r.toNat*(t.y:ℤ)))
    exact label_eq ((hr _ hs).trans (hr _ ht).symm) hx h ((hd _ hs).trans (hd _ ht).symm)
  · apply card_le_card_of_injOn Label.x (fun z hz => (hb _ hz).1.1)
    intro s hs t ht h
    change s.x=t.x at h
    have g := eq hs ht
    rw [h,show r.toNat=0 by omega,pow_zero,one_mul,one_mul] at g
    have hy := small_eq (rotY (ok _ hs)).1 (rotY (ok _ ht)).1
      (by simpa only [sub_sub_cancel] using g.sub_left (3^(-r).toNat*(t.x:ℤ)))
    exact label_eq ((hr _ hs).trans (hr _ ht).symm) h hy ((hd _ hs).trans (hd _ ht).symm)

theorem edges (ok : ∀ l ∈ T, l.ok m (range (3^m))) (hb : ∀ l ∈ T, Both m B l) (v : ℕ) :
    (∑ l ∈ T, tax m v l) ≤ 11*2920*(B.card:ℚ)*(20/(24576*3^m):ℚ) := by
  let E := extra (24576*(3:ℤ)^m) ((v:ℤ)*3^m)
  let U := T.filter fun l => l.d ∈ E
  have hc : U.card ≤ 11*2920*B.card := by
    let tag := fun (s : Label) => (s.r,s.d)
    have sub : ∀ z ∈ U, tag z ∈ lagSet ×ˢ E := by
      intro l hl
      obtain ⟨ht,he⟩ := mem_filter.mp hl
      exact mem_product.mpr ⟨(ok l ht).1,he⟩
    have hpre : ∀ z ∈ lagSet ×ˢ E, (U.filter (fun t => tag t=z)).card ≤ B.card := by
      intro z _
      refine edge_count (m:=m) (r:=z.1) (d:=z.2)
        (fun l hl => ok l (mem_filter.mp (mem_filter.mp hl).1).1)
        (fun l hl => hb l (mem_filter.mp (mem_filter.mp hl).1).1) ?_ ?_
      · exact fun _ h => congrArg Prod.fst (mem_filter.mp h).2
      · exact fun _ h => congrArg Prod.snd (mem_filter.mp h).2
    have hsum := card_le_mul_card_image_of_maps_to sub B.card hpre
    rw [card_product, mul_comm B.card] at hsum
    exact hsum.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul lag_card (extra_card ..)))
  unfold tax
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (show (U.card:ℚ) ≤ 11*2920*B.card by exact_mod_cast hc)
    (by positivity)


theorem tagged (r : ℕ) (f : Label → ℕ) (w : Label → ℚ)
    (c : ℚ) (_hc : 0 ≤ c)
    (keep : ∀ l ∈ T, f l ∈ cut m B r)
    (test : ∀ z, z%27=r → ∀ S : Finset Label, S ⊆ T →
        (∀ l ∈ S, f l=z) → (∑ l ∈ S, w l) ≤ c) :
    (∑ l ∈ T, w l) ≤ kept m B r * c := by
  refine (fiber T (cut m B r) f w (fun _ => c) keep
    (fun z hz => test z (mem_filter.mp hz).2.2.1)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact le_rfl

theorem main_cost (ok : ∀ l ∈ T, l.ok m (range (3^m))) (hb : ∀ l ∈ T, Both m B l)
    (pr : Rate Q 24576 v p) (hp : 0 ≤ p) (hq : Nat.Coprime Q 3)
    (size : period u = Q) :
    (∑ l ∈ T, core P m v u l) ≤ price P m B u p := by
  let F (r : ℤ) (x y : ℕ) := p/(3:ℚ)^m *
    ∑ e ∈ range (period u).toNat, P.turn u ⟨r,e,x,y⟩
  have pos (r x y) : 0 ≤ F r x y :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => P.turn_nonneg _ _)
  unfold price
  refine fiber T lagSet Label.r _ _ (fun _ h => (ok _ h).1) ?_
  intro r _ X hX hr
  refine fiber X tritSet (fun l => l.x%27) _ _
    (fun _ h => as_trit (rotX (ok _ (hX h))).2.1) ?_
  intro x _ Y hY hx
  refine fiber Y tritSet (fun l => l.y%27) _ _
    (fun _ h => as_trit (rotY (ok _ (hX (hY h)))).2.1) ?_
  intro y _ Z hZ hy
  have back : Z ⊆ T := fun _ h => hX (hY (hZ h))
  have keep : ∀ l ∈ Z, l.ok m (range (3^m)) := fun _ h => ok _ (back h)
  refine tagged x Label.x _ _ (mul_nonneg (positive m B y) (pos r x y)) ?_ ?_
  · intro l h
    exact mem_filter.mpr ⟨(hb l (back h)).1.1,(rotX (keep l h)).1,hx l (hZ h),(hb l (back h)).1.2⟩
  intro w hw U hU h₁
  refine tagged y Label.y _ _ (pos r x y) ?_ ?_
  · intro l h
    exact mem_filter.mpr ⟨(hb l (back (hU h))).2.1,(rotY (keep l (hU h))).1,hy l (hU h),(hb l (back (hU h))).2.2⟩
  intro z hz V hV h₂
  have e := exact_pair (P:=P) (fun _ h => keep _ (hU (hV h))) pr hq size
    (fun _ h => hr _ (hY (hZ (hU (hV h))))) (fun _ h => h₁ _ (hV h)) h₂
  rw [hw,hz] at e
  exact e

private theorem scalar (M X : ℚ) (hm : 0 < M) (hx : 0 ≤ X) :
    9/(88*M) *
      (((X/18)^2*((9631/6930/4096)/M)*(11*18^2*4096*mean00) +
          11*2920*X*(20/(24576*M))) +
       ((X/18)^2*((7/12/8192)/M)*(11*18^2*8192*mean010) +
          11*2920*X*(20/(24576*M)))) ≤
    525333/1000000*(max (3*X/(2*M)) (2^24/M))^2 := by
  let F := max (3*X/(2*M)) (2^24/M)
  have h : 3*X ≤ F*(2*M) :=
    (div_le_iff₀ (by positivity : 0<2*M)).mp (le_max_left ..)
  have k : 2^24 ≤ F*M := (div_le_iff₀ hm).mp (le_max_right ..)
  have hf : 0 ≤ F := le_trans (by positivity : 0≤2^24/M) (le_max_right ..)
  have hh := mul_le_mul h h (by positivity) (by positivity)
  have hk := mul_le_mul h k (by positivity) (by positivity)
  change _ ≤ 525333/1000000 * F^2
  unfold mean00 mean010
  field_simp
  linarith only [hh,hk,sq_nonneg (F*M)]


theorem endpoint_two (hm : 3 ≤ m) (B : Finset ℕ) : PairBound paired m B := by
  intro S ht
  have ho : ∀ l ∈ S, l.ok m (range (3^m)) := fun l h => (ht l h).1
  have hb : ∀ l ∈ S, Both m B l := fun l h => (ht l h).2
  have e₁ := main_cost (P:=paired) (u:=[0,0]) ho hb price00
    (by norm_num) (by decide) (by decide)
  have e₂ := main_cost (P:=paired) (u:=[0,1,0]) ho hb price010
    (by norm_num) (by decide) (by decide)
  have b₁ := e₁.trans (pair hm B (by norm_num))
  have b₂ := e₂.trans (triple hm B (by norm_num))
  have c := add_le_add (add_le_add b₁ (edges ho hb 49152)) (add_le_add b₂ (edges ho hb 32768))
  have e := sum_le_sum (s:=S) (fun l h => point paired_turns (ho l h))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib] at e
  exact le_trans (mul_le_mul_of_nonneg_left (e.trans c) (by positivity))
    (scalar ((3:ℚ)^m) (B.card:ℚ) (by positivity) (Nat.cast_nonneg _))

#print axioms main_cost
#print axioms endpoint_two
end CollatzLocal.Narrow.DensityRoute.Port.Decode.Cycle
end
