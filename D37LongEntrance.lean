module
public import D37OpenCore
public import D37HeaderBase

/-! A full header carries the undiscounted density of a fiber of addresses
to each unit digit. The number of free doublings is independent of the time
used by the rank-13 steps that precede it. -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Long
open Finset _root_.CollatzLocal.Five _root_.CollatzLocal.Fold CollatzPosDens.Level.FixedTime
open _root_.CollatzLocal.Fold.Header (Full)
open Opening (address toll)

set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

variable {T : ℕ}

theorem full_support (data : Full T 50 87) : Header.Support 50 37 (3^86) (Header.Sized T 50) := by
  intro i hi
  let f := fun x : ℕ => i + 3*x
  refine ⟨(range (3^86)).image f, ?_, ?_⟩
  · have hf : Function.Injective f := by
      intro x y h
      unfold f at h
      omega
    rw [card_image_of_injective _ hf,card_range]
  intro x hx
  obtain ⟨a,h,rfl⟩ := mem_image.mp hx
  have ha := mem_range.mp h
  have hu : ¬3 ∣ f a := by unfold f; omega
  obtain ⟨w,wl,wo,wh⟩ := data _ hu
  exact ⟨by unfold f; omega,by unfold f; omega,w,⟨wl,wo⟩,wo,wh⟩

private theorem inverse_key {D n d z : ℕ} (hn : 0 < n) (hd : d=1 ∨ d=2)
    (hz : z ≡ 2^D*d [MOD 3]) :
    ∃ x < 3^n, x%3=d ∧ z ≡ 2^D*x [MOD 3^n] := by
  have hu : ¬3 ∣ z := by
    rw [hz.dvd_iff (dvd_refl 3)]
    exact fun h => (Nat.prime_three.dvd_mul.mp h).elim
      (fun he => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow he))
      (fun he => by omega)
  obtain ⟨u,_,hm⟩ := _root_.CollatzLocal.Fold.Header.cycle (n-1) D hu
  rw [Nat.sub_add_cancel hn] at hm
  let x := 2^u % 3^n
  have h : 2^D*x ≡ z [MOD 3^n] := ((Nat.mod_modEq _ _).mul_left _).trans hm
  have hc : x ≡ d [MOD 3] := Nat.ModEq.cancel_left_of_coprime
    ((show Nat.Coprime 3 2 by decide).pow_right D) ((h.of_dvd (dvd_pow_self _ hn.ne')).trans hz)
  exact ⟨x,Nat.mod_lt _ (by positivity),
    (show x%3 = d%3 from hc).trans (Nat.mod_eq_of_lt (by omega)),h.symm⟩

private theorem scaled_digit (d D : ℕ) (hd : d=1 ∨ d=2) :
    2^D*d%3=1 ∨ 2^D*d%3=2 := by
  have hu : ¬3 ∣ 2^D*d := fun h => (Nat.prime_three.dvd_mul.mp h).elim
    (fun he => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow he))
    (fun he => by omega)
  omega

private theorem recover {u v z y q : ℕ}
    (hu : u < 3^87) (hv : v < 3^87)
    (hq : 37 ≤ q) (hc : z ≡ y [MOD 3^37]) {A B : ℕ}
    (ea : A ≡ u [MOD 3^87]) (eb : B ≡ v [MOD 3^87])
    (he : A + 3^50*z ≡ B + 3^50*y [MOD 3^(q+50)]) : u=v := by
  have e : 3^50*z ≡ 3^50*y [MOD 3^87] := hc.mul_left' _
  have h := he.of_dvd (pow_dvd_pow _ (by omega : 87 ≤ q+50))
  exact (ea.symm.trans ((e.add_right_cancel h).trans eb)).eq_of_lt_of_lt hu hv

theorem transfer (data : Full T 50 87) {q a : ℕ} {G : Finset ℕ}
    (hq : 37 ≤ q) (hG : ∀ z ∈ G, z < 3^q ∧ z % 3^37 = a)
    (d : ℕ) (hd : d=1 ∨ d=2) :
    ∃ A : Finset ℕ, 3^86*G.card ≤ A.card ∧
      ∀ x ∈ A, x < 3^(q+50) ∧ x % 3 = d ∧
        ∃ w : BWord, Header.Sized T 50 w ∧ ∃ z ∈ G,
          numerator w + 3^50*z ≡ 2^T*x [MOD 3^(q+50)] := by
  obtain ⟨A,hA,hmem⟩ := full_support data _ (scaled_digit d T hd)
  choose! W hw wo wn using fun x hx => (hmem x hx).2.2
  have key (p : ℕ × ℕ) (hp : p ∈ A ×ˢ G) :
      ∃ x < 3^(q+50), x%3=d ∧
        numerator (W p.1) + 3^50*p.2 ≡ 2^T*x [MOD 3^(q+50)] := by
    apply inverse_key (by omega) hd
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
    have hu := recover (hmem _ pu).1 (hmem _ ju).1 hq
      ((hG _ pz).2.trans (hG _ jz).2.symm) (wn _ pu) (wn _ ju) he
    rw [hu,Nat.add_comm q,pow_add] at he
    have hh := Nat.ModEq.mul_left_cancel' (by positivity : 3^50 ≠ 0) (he.add_left_cancel' _)
    exact Prod.ext hu (hh.eq_of_lt_of_lt (hG _ pz).1 (hG _ jz).1)
  intro x hx'
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx'
  obtain ⟨pu,pz⟩ := mem_product.mp hp
  exact ⟨hx _ hp,xd _ hp,W p.1,hw _ pu,p.2,pz,xe p hp⟩

def Ends (T q : ℕ) (good : ℕ → Prop) (x : ℕ) : Prop :=
  ∃ v : BWord, Header.Sized T 50 v ∧ ∃ z : ℕ, z < 3^q ∧ z % 3^37 = address ∧
    good z ∧ numerator v + 3^50 * z ≡ 2^T * x [MOD 3^(q+50)]

noncomputable def preface (T q : ℕ) (good : ℕ → Prop) : Finset ℕ := by
  classical
  exact (range (3^(q+50))).filter (Ends T q good)

noncomputable def native (T : ℕ) (good : ℕ → Prop) := preface T 1560 good

theorem mem_preface {x q : ℕ} {good : ℕ → Prop} :
    x ∈ preface T q good ↔ x < 3^(q+50) ∧ Ends T q good x := by
  classical
  simp only [preface,mem_filter,mem_range]

variable {q w x : ℕ} {good : ℕ → Prop}

theorem pre_lift (hq : 37 ≤ q) (hq' : q ≤ 1560)
    (hx : x ∈ preface T q (toll good q w)) :
    8192 * #{v ∈ range (3^(1560-q)) | x + 3^(q+50)*v ∉ native T good} ≤ w * 3^(1560-q) := by
  classical
  obtain ⟨hu,p,hp,z,hz,hn,ht,he⟩ := mem_preface.mp hx
  obtain ⟨t,ht'⟩ := lift_congruence (1560-q) he
  unfold toll at ht
  refine le_trans (Nat.mul_le_mul_left _ ?_) ht
  apply card_le_card_of_injOn fun v => (t + 2^T*v)%3^(1560-q)
  · intro v hv
    have hl := Nat.mod_lt (t + 2^T*v) (by positivity : 0 < 3^(1560-q))
    refine mem_filter.mpr ⟨mem_range.mpr hl,fun hg => (mem_filter.mp hv).2 ?_⟩
    have hv' := lift_lt hu (mem_range.mp (mem_filter.mp hv).1)
    have hz' := lift_lt hz hl
    have hm := ht' v
    rw [← pow_add,show q+50+(1560-q) = 1560+50 by omega] at hv'
    rw [← pow_add,Nat.add_sub_of_le hq'] at hz'
    rw [Nat.add_sub_of_le hq'] at hm
    refine mem_preface.mpr ⟨hv',p,hp,_,hz',?_,hg,hm⟩
    rw [← Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 hq),Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hz,hn]
  · intro a ha b hb e
    exact high_injective T (1560-q) t (mem_filter.mp ha).1 (mem_filter.mp hb).1 e

theorem transfer_rate {G : Finset ℕ} {ppm : ℕ} (full : Full T 50 87)
    (hq : 37 ≤ q) (hq' : q ≤ 1560) (d : ℕ) (hd : d=1 ∨ d=2)
    (rate : 3^(q-37) * ppm ≤ 1000000 * G.card)
    (hg : ∀ z ∈ G, z < 3^q ∧ z % 3^37 = address ∧ toll good q w z) :
    ∃ A : Finset ℕ, 3^(q+49)*ppm ≤ 1000000*A.card ∧
      ∀ x ∈ A, x < 3^(q+50) ∧ x%3=d ∧
        8192 * #{j ∈ range (3^(1560-q)) | x + 3^(q+50)*j ∉ native T good} ≤
          w*3^(1560-q) := by
  obtain ⟨A,hA,ha⟩ := transfer (a:=address) (G:=G) full hq
    (fun z hz => ⟨(hg z hz).1,(hg z hz).2.1⟩) d hd
  refine ⟨A,?_,?_⟩
  · rw [show q+49 = 86+(q-37) by omega,pow_add,mul_assoc]
    refine (Nat.mul_le_mul_left _ rate).trans ?_
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ hA
  intro x hx
  obtain ⟨hl,he,v,hv,z,hz,hm⟩ := ha x hx
  obtain ⟨hz',hz0,ht⟩ := hg _ hz
  exact ⟨hl,he,pre_lift hq hq' (mem_preface.mpr ⟨hl,v,hv,z,hz',hz0,ht,hm⟩)⟩

#print axioms full_support
#print axioms transfer
#print axioms pre_lift
#print axioms transfer_rate

end CollatzLocal.Narrow.DensityRoute.Port.Long
end
