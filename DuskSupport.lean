module

public import D37LongOpen
import all D37LongEntrance

/-!
# Carrying a measured set through the last fifty marks

Each address is fixed through 37 trits. Recovering the numerator at 87
trits separates the chosen masks even in an incomplete family. The only
cost is the lost fraction in the prescribed unit digit.
-/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.DuskSupport
open Finset _root_.CollatzLocal.Five _root_.CollatzLocal.Fold CollatzPosDens.Level.FixedTime
open Opening (address toll)
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

variable {T n : ℕ}

theorem transfer (data : Header.Support 50 37 n (Header.Sized T 50)) {q a : ℕ} {G : Finset ℕ}
    (hq : 37 ≤ q) (hG : ∀ z ∈ G, z < 3^q ∧ z % 3^37 = a)
    (d : ℕ) (hd : d=1 ∨ d=2) :
    ∃ A : Finset ℕ, n*G.card ≤ A.card ∧
      ∀ x ∈ A, x < 3^(q+50) ∧ x % 3 = d ∧
        ∃ w : BWord, Header.Sized T 50 w ∧ ∃ z ∈ G,
          numerator w + 3^50*z ≡ 2^T*x [MOD 3^(q+50)] := by
  obtain ⟨A,hA,hmem⟩ := data _ (Long.scaled_digit d T hd)
  choose! W hw wo wn using fun x hx => (hmem x hx).2.2
  have key (p : ℕ × ℕ) (hp : p ∈ A ×ˢ G) :
      ∃ x < 3^(q+50), x%3=d ∧
        numerator (W p.1) + 3^50*p.2 ≡ 2^T*x [MOD 3^(q+50)] := by
    apply Long.inverse_key (by omega) hd
    have h₁ := (mem_product.mp hp).1
    have e : p.1 ≡ 2^T*d [MOD 3] := (hmem _ h₁).2.1
    exact (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _)).trans
      (((wn _ h₁).of_dvd (dvd_pow_self _ (by decide))).trans e)
  choose! X hx xd xe using key
  refine ⟨(A ×ˢ G).image X, ?_, ?_⟩
  · rw [card_image_of_injOn,card_product]
    · exact Nat.mul_le_mul_right _ hA
    intro p hp j hj h
    obtain ⟨pu,pz⟩ := mem_product.mp hp
    obtain ⟨ju,jz⟩ := mem_product.mp hj
    have e := xe _ hp
    rw [h] at e
    have he := e.trans (xe _ hj).symm
    have hu := Long.recover (hmem _ pu).1 (hmem _ ju).1 hq
      ((hG _ pz).2.trans (hG _ jz).2.symm) (wn _ pu) (wn _ ju) he
    rw [hu,Nat.add_comm q,pow_add] at he
    have hh := Nat.ModEq.mul_left_cancel' (by positivity : 3^50 ≠ 0) (he.add_left_cancel' _)
    exact Prod.ext hu (hh.eq_of_lt_of_lt (hG _ pz).1 (hG _ jz).1)
  intro x hx'
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx'
  obtain ⟨pu,pz⟩ := mem_product.mp hp
  exact ⟨hx _ hp,xd _ hp,W p.1,hw _ pu,p.2,pz,xe p hp⟩


def quote (p : ℕ) : ℕ := (p*1000000+999982)/999983

theorem quote_ok (p : ℕ) : p*1000000 ≤ 999983*quote p := by
  unfold quote
  omega

private theorem discount {p x y u : ℕ}
    (hn : 999983*3^86 ≤ 1000000*n) (rate : u * quote p ≤ 1000000*x)
    (ha : n*x ≤ y) : 3^86*(u*p) ≤ 1000000*y := by
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 1000000)
  calc
    _ = 3^86*(u*(p*1000000)) := by rw [mul_assoc, mul_assoc]
    _ ≤ 3^86*(u*(999983*quote p)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (quote_ok p))
    _ = (999983*3^86)*(u*quote p) := by ac_rfl
    _ ≤ (1000000*n)*(1000000*x) := Nat.mul_le_mul hn rate
    _ = 1000000*(n*x)*1000000 := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ha)

variable {q w : ℕ} {good : ℕ → Prop}

theorem transfer_rate {G : Finset ℕ} {ppm : ℕ} (data : Header.Support 50 37 n (Header.Sized T 50))
    (hn : 999983*3^86 ≤ 1000000*n)
    (hq : 37 ≤ q) (hq' : q ≤ 1560) (d : ℕ) (hd : d=1 ∨ d=2)
    (rate : 3^(q-37) * quote ppm ≤ 1000000 * G.card)
    (hg : ∀ z ∈ G, z < 3^q ∧ z % 3^37 = address ∧ toll good q w z) :
    ∃ A : Finset ℕ, 3^(q+49)*ppm ≤ 1000000*A.card ∧
      ∀ x ∈ A, x < 3^(q+50) ∧ x%3=d ∧
        8192 * #{j ∈ range (3^(1560-q)) | x + 3^(q+50)*j ∉ Long.native T good} ≤
          w*3^(1560-q) := by
  obtain ⟨A,hA,ha⟩ := transfer (a:=address) (G:=G) data hq
    (fun z hz => ⟨(hg z hz).1,(hg z hz).2.1⟩) d hd
  refine ⟨A,?_,?_⟩
  · rw [show q+49 = 86+(q-37) by omega,pow_add,mul_assoc]
    exact discount hn rate hA
  intro x hx
  obtain ⟨hl,he,v,hv,z,hz,hm⟩ := ha x hx
  obtain ⟨hz',hz0,ht⟩ := hg _ hz
  exact ⟨hl,he,Long.pre_lift hq hq' (Long.mem_preface.mpr ⟨hl,v,hv,z,hz',hz0,ht,hm⟩)⟩


#print axioms transfer
#print axioms transfer_rate
end CollatzLocal.Narrow.DensityRoute.Port.DuskSupport
end
