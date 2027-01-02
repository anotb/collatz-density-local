module
public import FanCover

/-! Use one canonical trit phase before the common forecast. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.TideTurn
open Finset
open scoped Classical
set_option maxHeartbeats 3300000
set_option maxRecDepth 12000
set_option exponentiation.threshold 800000

def turn (x : ℕ) := (0x3a3900382300963700226300329500361900402100629b000c3100941500263500187f007c3f002005005a61009a9f00500b003079004c93001447003c2500341b000e17007e0700527b003e1d00541f00046f00025900606d008e99009e2900004f000a57002c2f007867005e4b00926b008413004675008c3b002497006433001a41009c0d00162700807d00065b00a051007a4d00483d001c0f000853001e55007003006e8f002a0100582d00685f006c8500768d00986500429d002881005ca1004e4900100900567100902b002e6900867700664300825d004a11007291006a87004483001273008845007489008a8b00 >>> (8*x)) % 256

theorem turn_works : ∀ x : Fin 243, x.val%3≠0 →
    turn x.val ≤ 161 ∧ (2^turn x.val*x.val)%243=146 := by
  decide +kernel

theorem turn_unit {x : ℕ} (hu : x%3≠0) :
    ∃ i ≤ 161, (2^i*x)%243=146 := by
  obtain ⟨hi,he⟩ := turn_works ⟨x%243,Nat.mod_lt _ (by decide)⟩ (by
    change (x%243)%3 ≠ 0
    omega)
  refine ⟨turn (x%243),hi,?_⟩
  change (2^turn (x%243)*(x%243))%243=146 at he
  rwa [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod] at he

variable {m l t k F dA : ℕ} {B : Finset ℕ}

def bad (l t m k F : ℕ) (B : Finset ℕ) :=
  (range (3^l)).filter (fun z => ∃ y : ℕ, y%243=146 ∧ y%3^l = z ∧ gain y t m k B ≤ 1/2^F)

def turns (l : ℕ) (E : Finset ℕ) :=
  (range (3^l)).filter (fun z => ∃ i ∈ range 162, (2^i*z)%3^l ∈ E)

theorem lift_bad (l t m k F : ℕ) (B : Finset ℕ) :
    ∃ A : Finset ℕ, A.card = (bad l t m k F B).card ∧
      (∀ x ∈ A, x%243=146 ∧ gain x t m k B ≤ 1/2^F) ∧
      ∀ x ∈ A, ∀ y ∈ A, code l t x = code l t y → x=y := by
  let E := bad l t m k F B
  have h (z : ↥E) : ∃ x : ℕ, x%243=146 ∧ x%3^l = z.val ∧ gain x t m k B ≤ 1/2^F :=
    (mem_filter.mp z.property).2
  let f : ↥E → ℕ := fun z => Classical.choose (h z)
  have hf (z : ↥E) : f z%243=146 ∧ f z%3^l = z.val ∧ gain (f z) t m k B ≤ 1/2^F :=
    Classical.choose_spec (h z)
  have hu (z z' : ↥E) (hz : f z%3^l = f z'%3^l) : z = z' :=
    Subtype.ext ((hf z).2.1.symm.trans (hz.trans (hf z').2.1))
  refine ⟨E.attach.image f,?_,?_,?_⟩
  · rw [card_image_of_injective _ (fun a b he => hu a b (congrArg (fun x => x%3^l) he)),
      card_attach]
  · intro x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    exact ⟨(hf z).1,(hf z).2.2⟩
  · intro x hx y hy he
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    obtain ⟨w,_,rfl⟩ := mem_image.mp hy
    exact congrArg f (hu z w (Nat.ModEq.cancel_left_of_coprime
      (((show Nat.Coprime 3 2 by decide).pow_left l).pow_right t)
      (show 2^t*f z ≡ 2^t*f w [MOD 3^l] from he)))


theorem turns_card (l : ℕ) (E : Finset ℕ) :
    (turns l E).card ≤ 162*E.card := by
  have h : ∀ x ∈ turns l E, ∃ i ∈ range 162, (2^i*x)%3^l ∈ E :=
    fun _ hx => (mem_filter.mp hx).2
  choose! j hj hj' using h
  let f := fun x => (j x, (2^j x*x)%3^l)
  have hm (x : ℕ) (hx : x ∈ turns l E) : f x ∈ range 162 ×ˢ E :=
    mem_product.mpr ⟨hj x hx,hj' x hx⟩
  have hf : Set.InjOn f (turns l E : Set ℕ) := by
    intro x hx y hy he
    have a : j x = j y := congrArg Prod.fst he
    have b : (2^j x*x)%3^l = (2^j y*y)%3^l := congrArg Prod.snd he
    rw [a] at b
    have c := Nat.ModEq.cancel_left_of_coprime
      (((show Nat.Coprime 3 2 by decide).pow_left l).pow_right (j y))
      (show 2^j y*x ≡ 2^j y*y [MOD 3^l] from b)
    change x%3^l = y%3^l at c
    rwa [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hx).1),
      Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hy).1)] at c
  have hh := card_le_card_of_injOn f hm hf
  rwa [card_product,card_range] at hh

theorem turns_density (l : ℕ) (E : Finset ℕ) :
    density l (turns l E) ≤ 162*density l E := by
  have hh : ((turns l E).card:ℝ) ≤ 162*E.card := by exact_mod_cast turns_card l E
  rw [density,density,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [hh]

theorem cover (win : ∀ A : Finset ℕ, A.Nonempty → (∀ x ∈ A, x%243 = 146) →
      (∀ x ∈ A, ∀ y ∈ A, code l t x = code l t y → x=y) →
      1/2^dA < 162*density l A → ∃ x ∈ A, 1/2^F < gain x t m k B) :
    density l (turns l (bad l t m k F B)) ≤ 1/2^dA := by
  refine (turns_density _ _).trans ?_
  by_contra! he
  obtain ⟨A,hc,hs,hi⟩ := lift_bad l t m k F B
  have hh : 1/2^dA < 162*density l A := by rw [density,hc]; exact he
  have hn : A.Nonempty := by
    by_contra h₀
    rw [not_nonempty_iff_eq_empty.mp h₀] at hh
    simp [density] at hh
    exact (not_lt_of_ge (by positivity)) hh
  obtain ⟨x,hx,hg⟩ := win A hn (fun _ hy => (hs _ hy).1) hi hh
  exact (not_lt_of_ge (hs _ hx).2) hg

theorem safe {x : ℕ} (hu : x%3≠0)
    (he : x%3^l ∉ turns l (bad l t m k F B)) :
    ∃ i ≤ 161, (2^i*x)%3≠0 ∧ 1/2^F < gain (2^i*x) t m k B := by
  obtain ⟨i,hi,h⟩ := turn_unit hu
  refine ⟨i,hi,by omega,?_⟩
  by_contra! hn
  apply he
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),i,
    mem_range.mpr (by omega),?_⟩
  rw [Nat.mul_mod,Nat.mod_mod,← Nat.mul_mod]
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),2^i*x,h,rfl,hn⟩

#print axioms cover
#print axioms safe
end CollatzLocal.TritCube.Path.Fan.TideTurn
end
end
