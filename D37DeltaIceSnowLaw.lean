module
public import D37DeltaIceFrostJoin
public import D37DeltaIceSnowSetup

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Snow
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000


open _root_.CollatzLocal.Five _root_.CollatzLocal.Fold _root_.CollatzLocal.Fold.Header
open CollatzPosDens.Level.FixedTime Finset Opening
open Lite (Valid Coarse mem_coarse Advance)
open Summit (Cell SourceCell advance stairs)
open Ladder (shares)
variable {i d j T : ℕ} {w : ℕ → ℕ} {G : Finset ℕ}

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



private theorem first (seed : Ladder.Entry w shares 18 G) (hi : i < 18) :
    Valid (SourceCell w G i) (Slim.ledger.coarse i 0) := by
  have h : Ladder.initial shares Slim.ledger i = true :=
    Prior.scan_at Slim.ready.first (Nat.zero_le i) (by omega)
  simp only [Ladder.initial,Bool.and_eq_true,decide_eq_true_eq] at h
  unfold Valid SourceCell
  rw [h.1.1.1,h.1.1.2]
  intro a ha
  obtain ⟨A,hA,hx⟩ := seed i hi a ha
  have hmem (x : ℕ) (hz : x ∈ A) :
      x < 3^(340+50) ∧ x%3=a ∧ x ∈ Coarse G 340 (w i) := by
    obtain ⟨hl,hd,hg⟩ := hx x hz
    exact ⟨hl,hd,mem_coarse.mpr ⟨hl,hg⟩⟩
  exact initial_price h.2 hA (init_card (by decide) hmem)



theorem known {f : Family} (geo : Slim.Geometry) (seed : Ladder.Entry w shares 18 G)
    (low : ∀ i < 18, Frost.layer f i) (hi : i < 18) (hj : j ≤ (stack f.short i).initial+(stack f.short i).size-1) :
    Valid (SourceCell w G i) ((stack f.short i).f j) := by
  have hc : Advance (SourceCell w G i) := advance (Coarse G 340 (w i)) 340
  have hh (j : ℕ) (hj : j ≤ Slim.ledger.top i) :
      Valid (SourceCell w G i) (Slim.ledger.coarse i j) :=
    Slim.sheet_sound Slim.ready rfl hi hc (Slim.laws geo _ 340) (first seed hi) hj
  have start (j : ℕ) (hj : j ≤ (series.short i).initial+(series.short i).size-1) :
      Valid (SourceCell w G i) ((series.short i).f j) := by
    have h := rootsReady i hi
    have hpos := h.pos
    exact Sprout.Book.run h hc (Bud.law _) hh (by omega)
  have ht := low i hi
  unfold Frost.layer at ht
  simp only [stack,combine] at hj ⊢
  split
  · exact IceBud.derive ht hc (IceBud.route _) start (by assumption)
  · exact start _ (by omega)

def Pick (w : ℕ → ℕ) := w=w0 ∨ w=w1 ∨ w=w2 ∨ w=w3
theorem endpoint (h : Pick w) : w 18 = 8192 := by
  rcases h with rfl|rfl|rfl|rfl <;> decide +kernel

theorem reach {f a : Family} (geo : Slim.Geometry)
    (hw : Pick w) (seed : Ladder.Entry w shares 18 G)
    (low : ∀ i < 18, Frost.layer f i) (same : a.short = stack f.short)
    (bill : Lite.pack (test a) 0 a.long.initial = true)
    (shape : Lite.pack a.long.wire 0 a.long.nt = true)
    (rows : Lite.pack (IceFlower.runTest a.long) a.long.initial a.size = true)
    (hj : j < a.long.initial+a.size) : Valid (Summit.Cell G 1560) (a.long.f j) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases h : j < a.long.initial
    · have e := Lite.in_pack bill (Nat.zero_le j) (by omega)
      simp only [test,Bool.and_eq_true,decide_eq_true_eq] at e
      obtain ⟨⟨⟨hk,hb,hd⟩,hv⟩,⟨⟨h0,h1⟩,h2⟩,h3⟩ := e
      have hi : Ladder.invoice w 18 (a.point j) = true := by
        rcases hw with rfl|rfl|rfl|rfl
        · exact h0
        · exact h1
        · exact h2
        · exact h3
      unfold Valid
      rw [hk,hb,hd]
      refine stairs (endpoint hw) G _ hi ?_
      intro i hi
      have hm := Prior.scan_at hv (Nat.zero_le i) (by omega)
      simp only [Premium.need,Bool.and_eq_true,decide_eq_true_eq,Family.inputs,same] at hm
      have hc : Advance (SourceCell w G i) := advance (Coarse G 340 (w i)) 340
      exact hc (known geo seed low hi hm.1.1.1) hm.1.1.2 hm.1.2 hm.2
    · have e := Lite.in_pack rows (Nat.le_of_not_gt h) hj
      simp only [IceFlower.runTest,Bool.and_eq_true,decide_eq_true_eq] at e
      exact IceFlower.apply51 (advance G 1560) (IceFlower.route G) (fun i hi => ih i hi (by omega))
        (Lite.in_pack shape (Nat.zero_le _) (by rw [Nat.zero_add];exact e.1)) e.2

#print axioms known
#print axioms reach
end CollatzLocal.Narrow.DensityRoute.Port.Snow
end
