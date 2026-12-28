module

public import D37HeaderShape
public import Level.Five.GateNarrowHeaderBase

/-! The native entrance uses one rank-ten mask and three extensions.
The last extension retains the individual positions of its four blocks. -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Header

open Finset CollatzPosDens.Level.FixedTime _root_.CollatzLocal.Fold
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option exponentiation.threshold 3000

def Support (r k n : ℕ) (F : BWord → Prop) : Prop :=
  ∀ i, i = 1 ∨ i = 2 → ∃ A : Finset ℕ, n ≤ A.card ∧
    ∀ x ∈ A, x < 3^(r+k) ∧ x % 3 = i ∧
      ∃ w, F w ∧ ones w = r ∧ numerator w ≡ x [MOD 3^(r+k)]

def Writes (k h C n D : ℕ) (G : BWord → Prop) : Prop :=
  ∃ B : Finset ℕ, n ≤ B.card ∧
    ∀ j ∈ B, j < 3^h ∧ ∃ v, G v ∧ v.length = D ∧
      numerator v ≡ C + 3^k*j [MOD 3^(k+h)]

/-- The four arithmetic coverage conditions in the 37-trit entrance. -/
structure Tables : Prop where
  base : _root_.CollatzLocal.Fold.Header.Full 191 10 27
  first : Writes 17 20 (1+3^7) 3482156696 302 (Sized 302 12)
  second : Writes 25 20 (1+3^7) 3480007210 471 (Sized 471 13)
  third : Writes 32 20 (1+3^8) 3481602672 743 Tail

variable {r k h C D s n m : ℕ} {F G : BWord → Prop}

private def code (r k h C D : ℕ) (W : ℕ → BWord) (p : ℕ × ℕ) : ℕ :=
  (2^D*numerator (W p.1) + 3^r*C + 3^(r+k)*p.2) % 3^(r+k+h)

private theorem code_inj {W : ℕ → BWord} {x y i j : ℕ}
    (hx : x < 3^(r+k)) (hy : y < 3^(r+k))
    (ex : numerator (W x) ≡ x [MOD 3^(r+k)]) (ey : numerator (W y) ≡ y [MOD 3^(r+k)])
    (hi : i < 3^h) (hj : j < 3^h)
    (he : code r k h C D W (x,i) = code r k h C D W (y,j)) : (x,i) = (y,j) := by
  have e : 2^D*numerator (W x) + 3^r*C + 3^(r+k)*i ≡
      2^D*numerator (W y) + 3^r*C + 3^(r+k)*j [MOD 3^(r+k+h)] := he
  rw [pow_add 3 (r+k)] at e
  have e' := e.of_mul_right _
  have ei : 3^(r+k)*i ≡ 3^(r+k)*j [MOD 3^(r+k)] := by
    simp only [Nat.ModEq, Nat.mul_mod_right]
  have hxy := (ei.add_right_cancel e').add_right_cancel' (3^r*C)
  have hc : Nat.Coprime (3^(r+k)) (2^D) :=
    ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
  have hh := (ex.symm.trans ((Nat.ModEq.cancel_left_of_coprime hc hxy).trans ey)).eq_of_lt_of_lt hx hy
  subst y
  have eij := Nat.ModEq.mul_left_cancel' (by positivity : 3^(r+k) ≠ 0)
    (e.add_left_cancel' _)
  exact Prod.ext rfl (eij.eq_of_lt_of_lt hi hj)

private theorem step_digit {i : ℕ} (hi : i = 1 ∨ i = 2) (D : ℕ) :
    ∃ d, (d = 1 ∨ d = 2) ∧ 2^D * d ≡ i [MOD 3] := by
  have h : 2^D % 3 ≠ 0 := fun e =>
    (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero e))
  have h' := Nat.mod_lt (2^D) (by decide : 0 < 3)
  rcases (show 2^D%3 = 1 ∨ 2^D%3 = 2 by omega) with a | a
  · refine ⟨i,hi,?_⟩
    unfold Nat.ModEq
    rw [Nat.mul_mod, a, one_mul, Nat.mod_mod]
  · rcases hi with rfl | rfl
    · refine ⟨2,Or.inr rfl,?_⟩
      unfold Nat.ModEq
      rw [Nat.mul_mod,a]
    · refine ⟨1,Or.inl rfl,?_⟩
      unfold Nat.ModEq
      rw [Nat.mul_mod,a]

theorem Support.extend (ha : Support r k n F) (hb : Writes k h C m D G)
    (hr : 0 < r) (hs : s ≤ k+h) (hc : ∀ v, G v → ones v = s) :
    Support (r+s) (k+h-s) (n*m) (Pair F G) := by
  intro i hi
  obtain ⟨d,hd,he⟩ := step_digit hi D
  obtain ⟨A,hA,xa⟩ := ha d hd
  obtain ⟨B,hB,xb⟩ := hb
  choose! W hw wo wn using fun x hx => (xa x hx).2.2
  refine ⟨(A ×ˢ B).image (code r k h C D W),?_,?_⟩
  · rw [card_image_of_injOn,card_product]
    · exact Nat.mul_le_mul hA hB
    · rintro ⟨x,p⟩ hxp ⟨y,q⟩ hyq hh
      obtain ⟨hx,hp⟩ := mem_product.mp hxp
      obtain ⟨hy,hq⟩ := mem_product.mp hyq
      exact code_inj (xa _ hx).1 (xa _ hy).1 (wn _ hx) (wn _ hy)
        (xb _ hp).1 (xb _ hq).1 hh
  intro z hz
  obtain ⟨⟨x,j⟩,hpair,rfl⟩ := mem_image.mp hz
  obtain ⟨hx,hj⟩ := mem_product.mp hpair
  obtain ⟨_,xd,_⟩ := xa x hx
  obtain ⟨_,v,hv,vl,vn⟩ := xb j hj
  rw [show r+s+(k+h-s)=r+k+h by omega]
  refine ⟨Nat.mod_lt _ (by positivity),?_,W x ++ v,⟨W x,v,rfl,hw x hx,hv⟩,
    by rw [ones_append, wo x hx, hc v hv],?_⟩
  · have xeq : x ≡ d [MOD 3] :=
      xd.trans (Nat.mod_eq_of_lt (show d < 3 by omega)).symm
    have e := ((((wn x hx).of_dvd (dvd_pow_self _ (by omega))).trans xeq).mul_left (2^D)).trans he
    have et : 2^D*numerator (W x) + 3^r*C + 3^(r+k)*j ≡ i [MOD 3] :=
      (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)).trans
        ((Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_pow_self _ hr.ne') _)).trans e)
    have ef := ((Nat.mod_modEq _ _).of_dvd
        (dvd_pow_self 3 (by omega : r+k+h ≠ 0))).trans et
    exact Eq.trans ef (Nat.mod_eq_of_lt (by omega : i < 3))
  rw [Joined.append_value, vl, wo x hx]
  unfold code
  dsimp only
  refine Nat.ModEq.trans ?_ (Nat.mod_modEq _ _).symm
  rw [show 2^D*numerator (W x) + 3^r*C + 3^(r+k)*j = 2^D*numerator (W x) + 3^r*(C+3^k*j) by
    rw [pow_add]; ring]
  rw [Nat.add_assoc, pow_add 3 r (k+h)]
  exact (vn.mul_left' _).add_left _



#print axioms Support.extend

end CollatzLocal.Narrow.DensityRoute.Port.Header
end

