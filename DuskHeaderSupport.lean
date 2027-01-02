module
public import DuskHeader
public import DuskHist
import Mathlib.Tactic.Positivity

/-!
# Cutting the total duration

A member with enough unused positions fits the common shorter clock.
Multiplication by the deleted power of two recovers the old address, so
the selected members stay distinct after the cut.
-/
@[expose] public section
namespace CollatzLocal.Fold.Header.Dusk
open Finset CollatzPosDens.Level.FixedTime
open _root_.CollatzLocal.Narrow.DensityRoute.Port.Header (Support Sized)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {α : Type} {D R p P m H k t K bad : ℕ}

private theorem survives {w : BWord} (hl : w.length+t ≤ D) :
    scaled D w = 2^t*scaled (D-t) w := by
  rw [scaled,scaled,← mul_assoc,← pow_add]
  rw [show D-w.length = t+(D-t-w.length) by omega]

private theorem ready {w : BWord} (ho : ones w=R) (hl : w.length ≤ t) :
    Realizes t R p (scaled t w % 3^p) := by
  have hw : Realizes w.length R p (numerator w) := ⟨w,rfl,ho,Nat.ModEq.refl _⟩
  have hs := hw.shift (t-w.length)
  rw [Nat.add_sub_of_le hl,mul_comm] at hs
  exact hs.congr (Nat.mod_modEq _ _).symm

private theorem digit (i j : ℕ) (hi : i=1 ∨ i=2) :
    2^j*i%3 = 1 ∨ 2^j*i%3 = 2 := by
  have hu : ¬3 ∣ 2^j*i := fun h => (Nat.prime_three.dvd_mul.mp h).elim
    (fun he => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow he))
    (fun he => by omega)
  omega

theorem Basket.support (b : Basket α D R (R+k) P m H)
    (hp : 0 < R+k) (time : 4*K ≤ D) (size : m < 2^112-1)
    (test : below K H ≤ bad) :
    _root_.CollatzLocal.Narrow.DensityRoute.Port.Header.Support
      R k (P*(m-bad)) (Sized (D-4*K) R) := by
  classical
  intro i hi
  obtain ⟨s,c,W,hcard,hcode,hw,hinj⟩ := b _ (digit i (4*K) hi)
  let G := s.filter (fun a => ¬ c a < K)
  have hg : m-bad ≤ G.card := by
    have h1 := cut s c hcard hcode size test
    have h2 := card_filter_add_card_filter_not (s:=s) (fun a => c a < K)
    unfold G
    omega
  let B := range P ×ˢ G
  let f (a : ℕ × α) := scaled (D-4*K) (W a.1 a.2) % 3^(R+k)
  have good {a : ℕ × α} (ha : a ∈ B) :
      a.1 < P ∧ a.2 ∈ s ∧ (W a.1 a.2).length+4*K ≤ D := by
    obtain ⟨ha₁,ha₂⟩ := mem_product.mp ha
    obtain ⟨hb,hc⟩ := mem_filter.mp ha₂
    have hd := mem_range.mp ha₁
    refine ⟨hd,hb,?_⟩
    have hl := (hw a.1 hd a.2 hb).2.1
    omega
  have recover {a : ℕ × α} (ha : a ∈ B) :
      scaled D (W a.1 a.2) ≡ 2^(4*K)*f a [MOD 3^(R+k)] := by
    rw [survives (good ha).2.2]
    exact (Nat.mod_modEq _ _).symm.mul_left _
  refine ⟨B.image f,?_,?_⟩
  · rw [card_image_of_injOn]
    · rw [show B = range P ×ˢ G from rfl,card_product,card_range]
      exact Nat.mul_le_mul_left _ hg
    intro a ha y hy eq
    obtain ⟨ha₁,ha₂,_⟩ := good ha
    obtain ⟨hy₁,hy₂,_⟩ := good hy
    have e := recover ha
    rw [eq] at e
    have v := hinj a.1 ha₁ a.2 ha₂ y.1 hy₁ y.2 hy₂ (e.trans (recover hy).symm)
    exact Prod.ext v.1 v.2
  intro x hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨ha₁,ha₂,hl⟩ := good ha
  obtain ⟨ho,_,he⟩ := hw a.1 ha₁ a.2 ha₂
  have hmod := (recover ha).symm.of_dvd (dvd_pow_self _ hp.ne')
  have hx' : f a ≡ i [MOD 3] :=
    Nat.ModEq.cancel_left_of_coprime ((show Nat.Coprime 3 2 by decide).pow_right _)
      (hmod.trans (he.trans (Nat.mod_modEq _ _)))
  have ht : (W a.1 a.2).length ≤ D-4*K := by
    apply Nat.le_of_add_le_add_right (b:=4*K)
    rwa [Nat.sub_add_cancel time]
  obtain ⟨w,hw,ho',hm⟩ := ready (p:=R+k) ho ht
  exact ⟨Nat.mod_lt _ (by positivity),
    (show f a % 3 = i%3 from hx').trans (Nat.mod_eq_of_lt (by omega)),
    w,⟨hw,ho'⟩,ho',hm⟩

#print axioms Basket.support
end CollatzLocal.Fold.Header.Dusk
end
