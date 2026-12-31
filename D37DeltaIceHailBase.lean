module
public import D37DeltaIceSnowResult
public import D37DeltaIceHailGates
public import D37DeltaIceHailHot

/-! Separate certificates for the ordinary thresholds and for a band
in which seven tenths of the initial classes meet one tolerance. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Hail
open Orchard
open _root_.CollatzLocal.Fold.Header
open Summit (Cell SourceCell advance stairs)
open Lite (Valid Coarse Advance mem_coarse)
open Ladder (shares)
set_option maxRecDepth 17200
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 800000

variable {T i j : ℕ} {w : ℕ → ℕ} {G : Finset ℕ} {a : Family} {ws : List (ℕ → ℕ)}

def supply (a : Family) (ws : List (ℕ → ℕ)) (G : Finset ℕ) : Prop :=
  ∃ w ∈ ws, w 18 = 8192 ∧ ∀ i < 18, ∀ j ≤ (a.short i).initial+(a.short i).size-1,
    Valid (SourceCell w G i) ((a.short i).f j)

theorem starter (hf : Full T 50 87) (h : Snow.Count w) :
    Ladder.Entry w shares 18 (Long.native T (Calendar.Raised.Pass 0)) := by
  intro i hi d hd
  obtain ⟨A,hr,hu⟩ := h i hi
  exact Long.transfer_rate (q:=340) (w:=w i) hf (by decide) (by decide) d hd hr hu

open _root_.CollatzLocal.Five _root_.CollatzLocal.Fold
open CollatzPosDens.Level.FixedTime Finset Opening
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

private theorem initial_price {d N p a u : ℕ}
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




theorem base {z : ℕ} (hf : Full T 50 87)
    (he : (1000000-700000:ℕ)^65536 * 2^z ≤ 1000000^65536)
    (extra : IceSplit.CoarseResult (w 17) 700000) :
    SourceCell w (Long.native T (Calendar.Raised.Pass 0)) 17 0 0 z := by
  let G := Long.native T (Calendar.Raised.Pass 0)
  unfold SourceCell
  intro d hd
  obtain ⟨B,hb,hy⟩ := extra
  obtain ⟨A,ha,hx⟩ := Long.transfer_rate (q:=340) (w:=w 17) hf
    (by decide) (by decide) d hd hb hy
  have hmem (x : ℕ) (hz : x ∈ A) :
      x < 3^(340+50) ∧ x%3=d ∧ x ∈ Coarse G 340 (w 17) := by
    obtain ⟨hl,he,hg⟩ := hx x hz
    exact ⟨hl,he,mem_coarse.mpr ⟨hl,hg⟩⟩
  exact initial_price (p:=700000) he ha (init_card (by decide) hmem)


#print axioms starter
#print axioms base
end CollatzLocal.Narrow.DensityRoute.Port.Hail
end
