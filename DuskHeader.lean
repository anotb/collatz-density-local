module
public import DuskHeaderBase
public import D37HeaderBase
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity

/-!
# Product count for inverse-header replacements

The first mask supplies P choices at each first trit. Every later mask
supplies an independent finite set of labels. The hash records the number of
labels at each total saving, grouped into sets of four unused positions.
-/
@[expose] public section
namespace CollatzLocal.Fold.Header.Dusk
open Finset CollatzPosDens.Level.FixedTime
open _root_.CollatzLocal.Narrow.DensityRoute.Port.Header (Support Sized)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

variable {α : Type} {D R p P m H d g k h t K A : ℕ}

def Basket (α : Type) (D R p P m H : ℕ) : Prop :=
  ∀ i, i=1 ∨ i=2 → ∃ (s : Finset α) (c : α → ℕ) (W : ℕ → α → BWord),
    s.card=m ∧ (∑ a ∈ s, (2:ℕ)^(112*c a)) = H ∧
    (∀ j < P, ∀ a ∈ s, ones (W j a) = R ∧ (W j a).length + 4*c a ≤ D ∧
      scaled D (W j a) ≡ i [MOD 3]) ∧
    ∀ j < P, ∀ a ∈ s, ∀ l < P, ∀ b ∈ s,
      scaled D (W j a) ≡ scaled D (W l b) [MOD 3^p] → j=l ∧ a=b

theorem seed (hFull : Full D R (p+1)) :
    Basket ℕ D R (p+1) (3^p) 1 1 := by
  intro i hi
  have data (j : ℕ) := hFull (i+3*j) (by omega)
  unfold Realizes at data
  choose W hlen hone hval using data
  refine ⟨{0},fun _ => 0,fun j _ => W j,by simp,by simp,?_,?_⟩
  · intro j hj a ha
    refine ⟨hone j,by simp [hlen],?_⟩
    have he := (hval j).of_dvd (dvd_pow_self 3 (Nat.succ_ne_zero p))
    simpa only [scaled,hlen,Nat.sub_self,pow_zero,one_mul,Nat.ModEq,
      Nat.add_mul_mod_self_left] using he
  · intro j hj a ha l hl b hb he
    change scaled D (W j) ≡ scaled D (W l) [MOD 3^(p+1)] at he
    simp only [scaled,hlen,Nat.sub_self,pow_zero,one_mul] at he
    have hv := (hval j).symm.trans (he.trans (hval l))
    rw [show 3^(p+1)=3*3^p by rw [pow_succ,mul_comm]] at hv
    exact ⟨(Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0)
      (hv.add_left_cancel' _)).eq_of_lt_of_lt hj hl,
      (mem_singleton.mp ha).trans (mem_singleton.mp hb).symm⟩

private theorem inverse_digit (d i : ℕ) (hi : i=1 ∨ i=2) :
    ∃ j : ℕ, (j=1 ∨ j=2) ∧ 2^d*j ≡ i [MOD 3] := by
  obtain ⟨e,he,hv⟩ := cycle (x:=i) 0 d (by omega)
  refine ⟨2^e,?_,by simpa using hv⟩
  have ht : e < 2 := by simpa using he
  rcases (by omega : e=0 ∨ e=1) with rfl | rfl <;> decide

private theorem leading {a b i j x : ℕ} (hp : 0 < p)
    (hi : 2^d*j ≡ i [MOD 3]) (ha : a ≡ j [MOD 3])
    (he : b ≡ 2^d*a + 3^p*x [MOD 3^(p+h)]) :
    b ≡ i [MOD 3] := by
  have hl := he.of_dvd (pow_dvd_pow 3 (Nat.le_add_right p h))
  have hb : b ≡ 2^d*a [MOD 3^p] := by
    simpa only [Nat.ModEq,Nat.add_mul_mod_self_left] using hl
  exact (hb.of_dvd (dvd_pow_self _ hp.ne')).trans ((ha.mul_left _).trans hi)

/-- One independent label per new block. Its saving is additive and its
contribution to the packed count is multiplicative. -/
theorem Basket.extend (b : Basket α D R (R+k) P m H) (hr : 0 < R)
    (cert : Certified (d+1) (g+1) (k+1) h (2^d) A) :
    Basket (α × ℕ) (D+d) (R+g) (R+k+h) P (m*3^h) (H*A) := by
  classical
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  intro i hi
  obtain ⟨i₀,hi₀,hii⟩ := inverse_digit d i hi
  obtain ⟨s,c,W,hcard,hcode,hw,hinj⟩ := b i₀ hi₀
  obtain ⟨q,hq,hA⟩ := cert
  choose! V hv hv' hv'' using hq
  have ex (j : ℕ) (hj : j < P) (a : α) (ha : a ∈ s) :=
    replace_mark (hw j hj a ha).1 (hw j hj a ha).2.1
  choose! U hu using ex
  have step (j : ℕ) (hj : j < P) (a : α × ℕ) (ha : a ∈ s ×ˢ range (3^h)) :=
    have ht := mem_range.mp (mem_product.mp ha).2
    hu j hj a.1 (mem_product.mp ha).1 (V a.2) d g k h (q a.2) a.2
      (hv a.2 ht) (hv' a.2 ht) (hv'' a.2 ht)
  refine ⟨s ×ˢ range (3^h),fun a => c a.1+q a.2/4,fun j a => U j a.1 ++ V a.2,
    by rw [card_product,hcard,card_range],?_,?_,?_⟩
  · rw [sum_product,← hcode,← hA,sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by rw [mul_add,pow_add]
  · intro j hj a ha
    have hn := step j hj a ha
    exact ⟨hn.1,hn.2.1,leading (by omega : 0 < r.succ+k) hii
      (hw j hj a.1 (mem_product.mp ha).1).2.2 hn.2.2⟩
  · intro j hj a ha l hl z hz he
    have h₁ := step j hj a ha
    have h₂ := step l hl z hz
    have eq := h₁.2.2.symm.trans (he.trans h₂.2.2)
    have left := hinj j hj a.1 (mem_product.mp ha).1 l hl z.1 (mem_product.mp hz).1
    obtain ⟨ht,hright⟩ := split_code (mem_range.mp (mem_product.mp ha).2)
      (mem_range.mp (mem_product.mp hz).2) eq (fun e => by rw [(left e).1,(left e).2]; simp)
    exact ⟨(left ht).1,Prod.ext (left ht).2 hright⟩

#print axioms seed
#print axioms Basket.extend
end CollatzLocal.Fold.Header.Dusk
end
