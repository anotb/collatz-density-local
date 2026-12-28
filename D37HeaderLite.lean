module

public import D37HeaderSmall
public import Level.Five.GateNarrowLiftShort

/-! Single rows and terminal correction for rank thirteen. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Header
open CollatzPosDens.Level.FixedTime _root_.CollatzLocal.Fold
open _root_.CollatzLocal.Narrow.LiftReplay (Slot)
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

/-- The other two expirations use close13_low and close13_early. -/
theorem close13_mid {x b t k D L : ℕ} {w : BWord}
    (hx : ¬3 ∣ x) (hw : w.length + b = t) (hk : ones w = k)
    (hbudget : k ≤ 9) (hd : t+185 ≤ D) (hl : D ≤ L+b) (y : ℕ) :
    ∃ H : ℕ, Slot 13 x y D L H ∧
      H ≡ 2 ^ b * (3 ^ (13-k) * numerator w) [MOD 2 ^ t] ∧
      H ≤ 2 ^ (t+164) * 3 ^ 14 * 186 := by
  by_cases h8 : k ≤ 8
  · obtain ⟨H,hs,he,hb⟩ := LiftReplay.close13_low hx hw hk h8 (by omega) hl y
    exact ⟨H,hs,he,hb.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (by omega))))⟩
  have heq : 13-k = 4 := by omega
  have hh : LiftReplay.HeaderBound 13 (13-k) 185 (65*2^181) := by
    rw [heq]
    intro z hz
    obtain ⟨u,hu,ho,he⟩ := Compact.full185 z hz
    have h := numerator_bound u
    rw [hu,ho] at h
    exact ⟨u,hu.le,ho,he,by omega⟩
  obtain ⟨H,hs,he,hb⟩ := LiftReplay.close_row (r:=13) hx hw hk (by omega) hd hl hh y
  refine ⟨H,hs,he,hb.trans ?_⟩
  rw [pow_add (2:ℕ) t 164,mul_assoc (2^t),mul_assoc (2^t)]
  exact Nat.mul_le_mul_left _ (by decide +kernel)

def Terminal : Prop :=
  ∀ x m : ℕ, ¬3 ∣ x → 64 ≤ m →
    ∃ e y C U : ℕ, 38 ≤ e ∧ e ≤ 57 ∧ 186 ≤ U ∧ (y=1 ∨ y=2) ∧
      (∀ b L : ℕ, ∀ w : BWord, w.length+b=m → ones w ≤ 5 → m+e ≤ L+b →
        ∃ H, Slot 13 x y (m+e) L H ∧
          H ≡ 2^b*(3^(13-ones w)*numerator w) [MOD 2^m] ∧ H ≤ (2^m*3^14)*U) ∧
      ∀ t : ℕ, t ≤ 6*U+26 →
        ∃ H K, Slot 13 x y (m+e) 78 H ∧ Slot 13 x y (m+e) 78 K ∧
          H+K = C + (2^m*3^14)*t

/-- A pair may be completed by any two words at this common precision. -/
def Pairs (x e b ζ C U : ℕ) : Prop :=
  ∀ t : ℕ, t ≤ 6*U+26 →
    ∃ f g : BWord, f.length = e+b ∧ g.length = e+b ∧ ones f = 13 ∧ ones g = 13 ∧
      numerator f + 3^13*ζ ≡ 2^(e+b)*x [MOD 3^14] ∧
      numerator g + 3^13*ζ ≡ 2^(e+b)*x [MOD 3^14] ∧
      numerator f + numerator g = C + (2^b*3^14)*t

def Dictionary : Prop :=
  ∀ x : ℕ, ¬3 ∣ x → ∃ e b ζ C U : ℕ, 38 ≤ e ∧ e ≤ 57 ∧ e+b ≤ 78 ∧
    (ζ = 1 ∨ ζ = 2) ∧ 186 ≤ U ∧ U ≤ 57000 ∧ Upper (2^e*x) U ∧ Pairs x e b ζ C U

theorem upperSlot {x e U m : ℕ} (hx : ¬3 ∣ x) (he : 38 ≤ e) (hc : 1 ≤ U)
    (hc' : U ≤ 57000) (hu : Upper (2^e*x) U) (y b L : ℕ) (w : BWord)
    (hw : w.length+b=m) (ho : ones w ≤ 5) (hl : m+e ≤ L+b) :
    ∃ H, Slot 13 x y (m+e) L H ∧
      H ≡ 2^b*(3^(13-ones w)*numerator w) [MOD 2^m] ∧ H ≤ (2^m*3^14)*U := by
  have hd : 3^8 ∣ 3^13*y := dvd_mul_of_dvd_left (by decide) _
  obtain ⟨r,hr,ht⟩ := LiftReplay.residue hx ((show 3 ∣ 3^8 by decide).trans hd) 13 (m+e) m
  have hr' : 2^m*r ≡ 2^m*(2^e*x) [MOD 3^8] := by
    rw [← mul_assoc,← pow_add]
    exact (Nat.add_modEq_left_iff.mpr hd).symm.trans (ht.of_dvd (by decide : 3^8 ∣ 3^14))
  have h₁ : r ≡ 2^e*x [MOD 3^8] := Nat.ModEq.cancel_left_of_coprime
    (((show Nat.Coprime 3 2 by decide).pow_left 8).pow_right m) hr'
  have hu' : Upper r U := fun k hk hk' z hz h => hu k hk hk' z hz (h.trans h₁)
  obtain ⟨p,pl,po,pn,pm,pb⟩ := upper he hr hc hc' hu' (Eq.refl w.length) ho
  have hm : 2^b*2^w.length = 2^m := by rw [← pow_add,Nat.add_comm b,hw]
  refine ⟨2^b*numerator p,⟨?_,b,p,by omega,by omega,po,rfl⟩,?_,?_⟩
  · have ha := pn.mul_left (2^b)
    rw [← mul_assoc,hm] at ha
    exact (ha.add_right _).trans ht
  · have ha := pm.mul_left' (2^b)
    rw [hm] at ha
    exact ha
  · have ha := Nat.mul_le_mul_left (2^b) pb.le
    rw [← mul_assoc,hm,← mul_assoc] at ha
    exact ha

theorem terminal_of_dictionary (data : Dictionary) : Terminal := by
  intro x m hx hm
  obtain ⟨e,b,ζ,C,U,he,he',hb,hζ,hU,hU',hu,hp⟩ := data x hx
  let n := m-b
  have hn : n+b = m := by unfold n;omega
  let y := (2^n*ζ)%3
  have hy : y=1 ∨ y=2 := by
    have h : ¬3 ∣ 2^n*ζ := fun h => (Nat.prime_three.dvd_mul.mp h).elim
      (fun r => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow r))
      (by rcases hζ with rfl|rfl <;> decide)
    unfold y
    omega
  refine ⟨e,y,2^n*C,U,he,he',hU,hy,upperSlot hx he (by omega) hU' hu y,?_⟩
  have make : ∀ w : BWord, w.length = e+b → ones w = 13 →
      numerator w + 3^13*ζ ≡ 2^(e+b)*x [MOD 3^14] →
      Slot 13 x y (m+e) 78 (2^n*numerator w) := by
    intro w hw ho ha
    refine ⟨?_,n,w,by omega,by omega,ho,rfl⟩
    have h : 3^13*y ≡ 3^13*(2^n*ζ) [MOD 3^14] :=
      (Nat.mod_modEq (2^n*ζ) 3).mul_left' (3^13)
    rw [Nat.mul_left_comm] at h
    have h' := ha.mul_left (2^n)
    rw [mul_add,← mul_assoc (2^n) (2^(e+b)),← pow_add,show n+(e+b)=m+e by omega] at h'
    exact (h.add_left _).trans h'
  intro t ht
  obtain ⟨f,g,fl,gl,fo,go,fe,ge,s⟩ := hp t ht
  refine ⟨_,_,make f fl fo fe,make g gl go ge,?_⟩
  rw [← mul_add,s,mul_add,← mul_assoc (2^n) (2^b*3^14),← mul_assoc (2^n) (2^b),
    ← pow_add,hn]

#print axioms close13_mid
#print axioms upperSlot
#print axioms terminal_of_dictionary

namespace Five
open _root_.CollatzLocal.Fold.Header (valid value realize_list)

/-- A descending list of marked positions, width at most forty. -/
def Marks (d r x : ℕ) : Prop :=
  ∃ l : List ℕ, valid d l = true ∧ l.length = r ∧ value l = x

theorem Marks.read {d r x : ℕ} (h : Marks d r x) (hd : d ≤ 40) (hr : r ≤ 13) :
    ∃ w : BWord, w.length = d ∧ ones w = r ∧ numerator w = x := by
  obtain ⟨l,hl,hs,hv⟩ := h
  have hw : ∃ w : BWord, w.length = d ∧ ones w = r ∧ numerator w ≡ x [MOD 3^100] := by
    rw [← hv, ← hs]
    exact realize_list l hl 100
  obtain ⟨w,wl,wo,wn⟩ := hw
  have hw' := numerator_bound w
  rw [wl,wo] at hw'
  have hm : 3^r*2^d ≤ 3^13*2^40 := Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) hr) (Nat.pow_le_pow_right (by decide) hd)
  have hw₁ : numerator w < 3^100 := by
    have he := hw'.trans hm
    exact ((Nat.le_add_right _ _).trans ((Nat.le_mul_of_pos_left _
      (by positivity : 0 < 2^r)).trans he)).trans_lt (by decide)
  have hv₁ : ∀ (s : List ℕ) (D : ℕ), valid D s = true → value s ≤ 3^s.length*2^D := by
    intro s
    induction s with
    | nil => intro D _; simp [value]
    | cons a s ih =>
      intro D h
      simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
      rw [value,List.length_cons,pow_succ']
      have hm' : 2^a ≤ 3*3^s.length*2^a := Nat.le_mul_of_pos_left _ (by positivity)
      have hi := Nat.mul_le_mul_left 3 (ih a h.2)
      have he : 2^(a+1) ≤ 2^D := Nat.pow_le_pow_right (by decide) h.1
      refine (Nat.add_le_add hm' hi).trans (le_trans ?_ (Nat.mul_le_mul_left _ he))
      rw [pow_succ]
      exact le_of_eq (by ring)
  have hx := hv₁ l d hl
  rw [hs,hv] at hx
  exact ⟨w,wl,wo,wn.eq_of_lt_of_lt hw₁ ((hx.trans hm).trans_lt (by decide))⟩

def Prices (h U : ℕ) : Prop :=
  ∀ k, 8 ≤ k → k ≤ 13 → ∀ x : ℕ, x < 3^14 → x%3^8 = h →
    ∃ u : ℕ, u ≤ 3^14*(U-1) ∧ u%3^14 = x ∧ Marks 38 k u

def Row (w c o b l : ℕ) : Prop :=
  ∀ t < l, ∃ u v : ℕ, u+v=o+2^b*t ∧
    Marks w 11 (c+3^12*u) ∧ Marks w 11 (c+3^12*v)

/-- A finite check on labels, position lists, sum intervals and upper prices. -/
def Table : Prop :=
  ∀ z < 3^14, ¬3 ∣ z →
    ∃ w c o b l e ζ U i j : ℕ, w ≤ 40 ∧ w ≤ j ∧ j < i ∧ i < e+b ∧
      38 ≤ e ∧ e ≤ 57 ∧ e+b ≤ 78 ∧ (ζ=1 ∨ ζ=2) ∧ 186 ≤ U ∧ U ≤ 57000 ∧
      6*U+26 < l ∧
      (2^i+3*2^j+9*c+3^13*ζ)%3^14 = (2^(e+b)*z)%3^14 ∧
      Prices ((2^e*z)%3^8) U ∧ Row w c o b l

theorem dictionary (data : Table) : Dictionary := by
  intro x hx
  have hz : ¬3 ∣ x%3^14 := fun h => hx (((Nat.mod_modEq x (3^14)).dvd_iff
    (by decide : 3 ∣ 3^14)).mp h)
  obtain ⟨w,c,o,b,l,e,ζ,U,i,j,hw,hwj,hji,hi,he,he',hb,hζ,hU,hU',hl,ha,hp,hr⟩ :=
    data _ (Nat.mod_lt _ (by positivity)) hz
  let a := 2^i+3*2^j+9*c
  have hm := Nat.mod_modEq x (3^14)
  have ha' : a+3^13*ζ ≡ 2^(e+b)*x [MOD 3^14] :=
    (show a+3^13*ζ ≡ 2^(e+b)*(x%3^14) [MOD 3^14] from ha).trans (hm.mul_left _)
  refine ⟨e,b,ζ,2*a+3^14*o,U,he,he',hb,hζ,hU,hU',?_,?_⟩
  · intro k hk hk' z hz' heq
    have heq' := heq.trans ((hm.of_dvd (by decide : 3^8 ∣ 3^14)).mul_left (2^e)).symm
    obtain ⟨u,hu,hu',hu''⟩ := hp k hk hk' z hz' heq'
    obtain ⟨v,_,vo,ve⟩ := hu''.read (by decide) hk'
    exact ⟨v,vo,by rw [ve,Nat.ModEq,hu',Nat.mod_eq_of_lt hz'],by rw [ve];exact hu⟩
  intro t ht
  obtain ⟨u,v,huv,hu,hv⟩ := hr t (ht.trans_lt hl)
  obtain ⟨f,fl,fo,fe⟩ := correction hwj hji hi (hu.read hw (by decide))
  obtain ⟨g,gl,go,ge⟩ := correction hwj hji hi (hv.read hw (by decide))
  have target (r : ℕ) : a+3^14*r+3^13*ζ ≡ 2^(e+b)*x [MOD 3^14] := by
    rw [add_right_comm a]
    exact (Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)).trans ha'
  refine ⟨f,g,fl,gl,fo,go,by rw [fe];exact target u,by rw [ge];exact target v,?_⟩
  rw [fe,ge]
  change a+3^14*u+(a+3^14*v) = _
  calc
    _ = 2*a+3^14*(u+v) := by ring
    _ = _ := by rw [huv];ring

theorem terminal (data : Table) : Terminal := terminal_of_dictionary (dictionary data)
#print axioms dictionary
#print axioms terminal

end Five


end CollatzLocal.Narrow.DensityRoute.Port.Header
end
