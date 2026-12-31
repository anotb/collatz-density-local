module
public import D37DeltaSlice

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Opening
open Finset _root_.CollatzLocal.Five _root_.CollatzLocal.Fold CollatzPosDens.Level.FixedTime

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

variable {G U : Finset ℕ} {q R C d z m e D a r y R' C' d' t x : ℕ}
  {L E : Finset ℤ} {H : ℕ → ℤ}

theorem finish_link (hq : 0 < q) {w : BWord}
    (h : numerator w + 3^r*y ≡ 2^D*x [MOD 3^(r+1)]) :
    ∃ j < period q R',
      numerator w + 3^r*(y+3*j) ≡ 2^D*x [MOD 3^(q+R'+r)] := by
  have hu : 0 < period q R' := by unfold period; positivity
  obtain ⟨t,ht⟩ := carry_exists (by positivity) hu h
  refine ⟨t % period q R',Nat.mod_lt _ hu,?_⟩
  rw [show 3^(q+R'+r) = 3^(r+1) * period q R' by
    unfold period; rw [← pow_add,show r+1+(q+R'-1) = q+R'+r by omega]]
  rw [mul_add,← add_assoc,← mul_assoc,← pow_succ]
  exact (((Nat.mod_modEq _ _).mul_left' _).add_left _).trans ht

/-- One or several packets in shortened form. H depends only on the final
ternary label. The aligned numerator equals the shortened numerator times 2^a. -/
def Shifted (L : Finset ℤ) (z r a D y : ℕ) (H : ℕ → ℤ) (u : ℤ) : Prop :=
  ∃ v ∈ L, ∃ w : BWord, w.length = D ∧ ones w = r ∧
    3^14 * u + 2^a * (numerator w:ℤ) =
      3^14 * v + H (Pass.residue (3^(r-13)) u) ∧
    2^a * ((numerator w:ℤ) + 3^r*(y:ℤ)) ≡
      (2:ℤ)^(a+D)*z + 3^14*v [ZMOD (3:ℤ)^(r+1)]

def Destination (q R m e r z a y : ℕ) (H : ℕ → ℤ) (u : ℤ) (j : ℕ) : Prop :=
  (2:ℤ)^(m+e)*z + 3^14*u ≡ H (Pass.residue (3^(r-13)) u) +
    2^a * 3^r * ((y:ℤ)+3*j) [ZMOD (3:ℤ)^(q+R+13)]

theorem origin {v : ℤ} {X : ℕ} (hq : 0 < q)
    (hv : v ≡ (2:ℤ)^(m+e)*X [ZMOD period q R]) :
    (2:ℤ)^(m+e)*z + 3^14*v ≡
      2^(m+e)*((z:ℤ)+3^14*X) [ZMOD (3:ℤ)^(q+R+13)] := by
  have hm := (hv.mul_left' (c:=(3:ℤ)^14)).add_left ((2:ℤ)^(m+e)*z)
  unfold period at hm
  rw [Int.natCast_pow,Nat.cast_ofNat,← pow_add,
      show 14+(q+R-1)=q+R+13 by omega] at hm
  rw [mul_add (2^(m+e):ℤ) (z:ℤ),mul_left_comm (2^(m+e):ℤ) (3^14:ℤ)]
  exact hm

theorem Slice.output (h : Slice G q R C d z U)
    (ha : Aligned U (period q R) d m e L)
    (hq : 0 < q) (hr : R'+r=R+13) (ht : a+D=m+e) (hc : D ≤ C)
    {u : ℤ} (hu : Shifted L z r a D y H u) :
    ∃ j ∈ LiftReplay.failures G q R' (C-D) y, Destination q R m e r z a y H u j := by
  classical
  obtain ⟨v,hv,w,hl,ho,he,hm⟩ := hu
  obtain ⟨_,_,X,hX,hv'⟩ := ha.projection (by unfold period; positivity) hv
  have hx := origin (z:=z) hq hv'
  rw [ht] at hm
  have hn : numerator w + 3^r*y ≡ 2^D*(z+3^14*X) [MOD 3^(r+1)] := by
    have h₁ := hm.trans (hx.of_dvd (pow_dvd_pow 3 (show r+1 ≤ q+R+13 by omega)))
    rw [← ht,pow_add (2:ℤ) a D,mul_assoc ((2:ℤ)^a) (2^D)] at h₁
    have h₂ : 2^a*(numerator w + 3^r*y) ≡
        2^a*(2^D*(z+3^14*X)) [MOD 3^(r+1)] := by
      apply Int.natCast_modEq_iff.mp
      push_cast
      exact h₁
    exact Nat.ModEq.cancel_left_of_coprime
      (((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _) h₂
  obtain ⟨j,hj,hj'⟩ := finish_link (R':=R') hq hn
  refine ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,?_⟩,?_⟩
  · intro hs
    have link : LiftReplay.Link (q+R') r D (z+3^14*X) (y+3*j) := ⟨w,hl,ho,hj'⟩
    have h₀ := link.attach hs
    rw [hr,Nat.sub_add_cancel hc] at h₀
    exact h.failed X hX h₀
  · have h₁ := Int.natCast_modEq_iff.mpr hj'
    push_cast at h₁
    rw [show q+R'+r=q+R+13 by omega] at h₁
    have h₂ := h₁.mul_left ((2:ℤ)^a)
    rw [← mul_assoc,← pow_add,ht] at h₂
    have h₃ := hx.trans h₂.symm
    rw [mul_add (2^a:ℤ),← mul_assoc] at h₃
    have h₄ := h₃.add_left ((3:ℤ)^14*u)
    rw [← add_assoc ((3:ℤ)^14*u) ((2:ℤ)^a*_),he] at h₄
    unfold Destination
    apply Int.ModEq.add_left_cancel' ((3:ℤ)^14*v)
    rw [show (3:ℤ)^14*v+((2:ℤ)^(m+e)*z+3^14*u)=3^14*u+((2:ℤ)^(m+e)*z+3^14*v) by ring,
      ← add_assoc ((3:ℤ)^14*v)]
    exact h₄

theorem Destination.same {u v : ℤ}
    (h₁ : Destination q R m e r z a y H u t)
    (h₂ : Destination q R m e r z a y H v t)
    (hq : 0 < q)
    (hr : Pass.residue (3^(r-13)) u = Pass.residue (3^(r-13)) v) :
    Pass.residue (period q R) u = Pass.residue (period q R) v := by
  unfold Destination at h₁ h₂
  rw [hr] at h₁
  have h := Int.ModEq.add_left_cancel' _ (h₁.trans h₂.symm)
  rw [show (3:ℤ)^(q+R+13) = 3^14*(period q R:ℤ) by
    unfold period
    rw [Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_add,show 14+(q+R-1)=q+R+13 by omega]] at h
  have he := Int.ModEq.mul_left_cancel' (by positivity : (3:ℤ)^14 ≠ 0) h
  exact congrArg Int.toNat (show u % (period q R:ℤ) = v % (period q R:ℤ) from he)

theorem Destination.labelled {c : ℤ} {W : ℕ} {T : Finset ℕ}
    (hq : 0 < q) (hw : ∀ u ∈ E, c ≤ u ∧ u < c + W)
    (he : ∀ u ∈ E, ∃ j ∈ T, Destination q R m e r z a y H u j) :
    E.card * period q R ≤ 3^(r-13) * T.card * (W + period q R) := by
  classical
  choose! j hj ho using he
  let label := Pass.residue (3^(r-13))
  rw [← card_range (3^(r-13))]
  apply Pass.label_price (P:=period q R) label j (by unfold period; positivity) hw
  · intro u hu
    have hp : 0 < (3:ℕ)^(r-13) := by positivity
    have hl := Int.emod_lt_of_pos u (by positivity : (0:ℤ) < ((3^(r-13):ℕ):ℤ))
    exact ⟨mem_range.mpr (by unfold label Pass.residue; omega),hj u hu⟩
  · intro u hu v hv hl hi
    have hu' := ho u hu
    rw [hi] at hu'
    exact hu'.same (ho v hv) hq hl

theorem Slice.packet_count {c : ℤ} {W : ℕ}
    (h : Slice G q R C d z U)
    (ha : Aligned U (period q R) d m e L)
    (hq : 0 < q) (hr : R'+r=R+13) (hr' : 13 ≤ r)
    (ht : a+D=m+e) (hc : C'+D ≤ C)
    (hy : y=1 ∨ y=2)
    (hp : Deficit G q R' C' d')
    (hw : ∀ u ∈ E, c ≤ u ∧ u < c + W)
    (he : ∀ u ∈ E, Shifted L z r a D y H u) :
    (E.card : ℝ) ≤ ((W:ℝ) + period q R) * 2^(-(d':ℝ)/65536) := by
  have h₁ := Destination.labelled hq hw (fun u hu => h.output ha hq hr ht (by omega) (he u hu))
  let t := bad G q R' (C-D) y
  have h₂ : (E.card:ℝ) * period q R ≤
      (3^(r-13):ℕ) * (t:ℝ) * ((W:ℝ) + period q R) := by
    exact_mod_cast h₁
  have h₃ : (t:ℝ) ≤ (period q R':ℝ)*2^(-(d':ℝ)/65536) :=
    scaled_real.mp (Deficit.mono hp hq (by omega : C' ≤ C-D) le_rfl y hy)
  apply le_of_mul_le_mul_right _ (by unfold period; positivity : (0:ℝ) < period q R)
  refine h₂.trans ?_
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₃ (by positivity : (0:ℝ) ≤ (3^(r-13):ℕ))) (by positivity)).trans_eq ?_
  have h₄ : period q R = 3^(r-13)*period q R' := by
    unfold period
    rw [← pow_add,show r-13+(q+R'-1)=q+R-1 by omega]
  rw [h₄,Nat.cast_mul]
  ring

#print axioms finish_link
#print axioms Slice.output
#print axioms Destination.labelled
#print axioms Slice.packet_count

end CollatzLocal.Narrow.DensityRoute.Port.Opening
end

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Opening
open Finset _root_.CollatzLocal.Five _root_.CollatzLocal.Fold CollatzPosDens.Level.FixedTime

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

def Closes (r D n v f : ℕ) : Prop :=
  ∀ x : ℕ, ¬ 3 ∣ x → ∀ w : BWord, w.length = n → ones w ≤ v →
    ∃ t : BWord, t.length = D ∧ ones t = r ∧
      numerator t + 3^r ≡ 2^D*x [MOD 3^(r+1)] ∧
      numerator t ≡ 3^(r-ones w)*numerator w [MOD 2^n] ∧
      numerator t < 2^n*(3^14*2^(f-21))

variable {r D n v f x z m a e : ℕ} {w : BWord}

def Form (r D n v f x B : ℕ) : Prop :=
  B < 2^n*(3^14*2^(f-21)) ∧ B ≡ 0 [MOD 2^n] ∧
  ∀ w : BWord, w.length = n → ones w ≤ v → ∃ t : BWord, ∃ δ : ℤ,
    t.length = D ∧ ones t = r ∧ numerator t + 3^r ≡ 2^D*x [MOD 3^(r+1)] ∧
    (3:ℤ)^14*δ + numerator t = B ∧ δ ≡ 0 [ZMOD (3:ℤ)^(r-13)] ∧
    (3:ℤ)^14*δ + 3^(r-ones w)*(numerator w:ℤ) ≡ 0 [ZMOD (2:ℤ)^n] ∧
    -(2:ℤ)^(n+(f-21)) < δ ∧ δ < (2:ℤ)^(n+(f-21))

theorem Closes.choose (hc : Closes r D n v f) (hr : 13 ≤ r) (hx : ¬ 3 ∣ x) :
    ∃ B, Form r D n v f x B := by
  have empty (k : ℕ) :
      ∃ w : BWord, w.length = k ∧ ones w = 0 ∧ numerator w = 0 := by
    induction k with
    | zero => exact ⟨[],rfl,rfl,rfl⟩
    | succ k ih =>
      obtain ⟨u,hl,ho,hu⟩ := ih
      exact ⟨false::u,by simp [hl],by simpa [ones] using ho,hu⟩
  obtain ⟨u,hu,hu₀,hu'⟩ := empty n
  obtain ⟨b,_,_,be,bm,bb⟩ := hc x hx u hu (by omega)
  rw [hu',mul_zero] at bm
  refine ⟨numerator b,bb,bm,?_⟩
  intro w hw ho
  obtain ⟨t,hl,ht,te,tm,tb⟩ := hc x hx w hw ho
  have hm := Nat.ModEq.add_right_cancel' _ (te.trans be.symm)
  obtain ⟨k,hk⟩ := Nat.modEq_iff_dvd.mp hm
  push_cast at hk
  let δ : ℤ := 3^(r-13)*k
  have he : (3:ℤ)^14*δ + numerator t = numerator b := by
    unfold δ
    rw [← mul_assoc,← pow_add,show 14+(r-13)=r+1 by omega,← hk]
    ring
  refine ⟨t,δ,hl,ht,te,he,?_,?_,?_⟩
  · exact Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  · have hbm := Int.natCast_modEq_iff.mpr bm
    have htm := Int.natCast_modEq_iff.mpr tm
    push_cast at hbm htm
    exact (htm.symm.add_left ((3:ℤ)^14*δ)).trans (by rw [he]; exact hbm)
  · have hb' : (numerator b:ℤ) < (3:ℤ)^14 * 2^(n+(f-21)) := by
      rw [pow_add,mul_left_comm]
      exact_mod_cast bb
    have ht' : (numerator t:ℤ) < (3:ℤ)^14 * 2^(n+(f-21)) := by
      rw [pow_add,mul_left_comm]
      exact_mod_cast tb
    constructor <;> linarith only [hb',ht',he,Int.natCast_nonneg (numerator b),
      Int.natCast_nonneg (numerator t)]

private theorem cancel_Q {u v : ℤ} (h : (3:ℤ)^14*u ≡ 3^14*v [ZMOD (2:ℤ)^n]) :
    u ≡ v [ZMOD (2:ℤ)^n] := by
  obtain ⟨k,hk⟩ := Int.mod_coprime (((show Nat.Coprime 3 2 by decide).pow_left 14).pow_right n)
  push_cast at hk
  have hh := h.mul_left k
  rw [← mul_assoc,mul_comm k,← mul_assoc,mul_comm k] at hh
  simpa only [one_mul] using ((hk.symm.mul_right u).trans (hh.trans (hk.mul_right v)))

def Edge (r a n v : ℕ) (X Y : ℤ) : Prop :=
  ∃ w : BWord, w.length = n ∧ ones w ≤ v ∧
    3^14*Y + 2^a*3^(r-ones w)*(numerator w:ℤ) ≡ 3^14*X [ZMOD (2:ℤ)^(a+n)]

theorem Edge.image {X Y u δ : ℤ} (hx : Pass.rem (a+n) u = X)
    (hy : Pass.rem (a+n) Y = Y)
    (ht : 3^14*Y + 2^a*3^(r-ones w)*(numerator w:ℤ) ≡ 3^14*X [ZMOD (2:ℤ)^(a+n)])
    (hd : (3:ℤ)^14*δ + 3^(r-ones w)*(numerator w:ℤ) ≡ 0 [ZMOD (2:ℤ)^n]) :
    Pass.rem (a+n) (u+2^a*δ) = Y := by
  have h₁ := hd.mul_left' (c:=(2:ℤ)^a)
  rw [← pow_add,mul_zero] at h₁
  have h₂ := h₁.add_left (3^14*u)
  rw [show (3:ℤ)^14*u + 2^a*(3^14*δ+3^(r-ones w)*(numerator w:ℤ)) =
    3^14*(u+2^a*δ) + 2^a*3^(r-ones w)*(numerator w:ℤ) by ring,add_zero] at h₂
  have h₃ : u ≡ X [ZMOD (2:ℤ)^(a+n)] := by
    rw [← hx]
    exact (Int.mod_modEq _ _).symm
  have h₄ := cancel_Q (Int.ModEq.add_right_cancel' _ ((h₂.trans (h₃.mul_left _)).trans ht.symm))
  exact (show Pass.rem (a+n) (u+2^a*δ) = Pass.rem (a+n) Y from h₄).trans hy

variable {G U : Finset ℕ} {q R C d : ℕ} {L : Finset ℤ}

theorem Slice.classes (h : Slice G q R C d z U)
    (ha : Aligned U (period q R) d m e L) (hq : 0 < q) (hr : 13 ≤ r)
    (hs : r ≤ R+13) (i : ℕ) :
    ∃ x : ℕ, ¬3 ∣ x ∧ ∀ u ∈ L, Pass.residue (3^(r-13)) u = i →
      (2:ℤ)^(m+e)*x ≡ 2^(m+e)*z + 3^14*u [ZMOD (3:ℤ)^(r+1)] := by
  by_cases hi : ∃ v ∈ L, Pass.residue (3^(r-13)) v = i
  · obtain ⟨v,hv,hv'⟩ := hi
    obtain ⟨_,_,X,_,hx⟩ := ha.projection (by unfold period; positivity) hv
    refine ⟨z+3^14*X,by have := h.unit; omega,?_⟩
    intro u _ hu
    have hp : 0 < (3:ℕ)^(r-13) := by positivity
    have hr' := congrArg (fun t : ℕ => (t:ℤ)) (hv'.trans hu.symm)
    rw [Pass.residue_int hp,Pass.residue_int hp,Int.natCast_pow,Nat.cast_ofNat] at hr'
    have he : v ≡ u [ZMOD (3:ℤ)^(r-13)] := hr'
    have he' := he.mul_left' (c:=(3:ℤ)^14)
    rw [← pow_add,show 14+(r-13)=r+1 by omega] at he'
    have ho := origin (z:=z) hq hx
    push_cast
    exact (ho.symm.of_dvd (pow_dvd_pow 3 (by omega : r+1 ≤ q+R+13))).trans
      (he'.add_left _)
  · exact ⟨1,by decide,fun u hu he => (hi ⟨u,hu,he⟩).elim⟩

def Box (m : ℕ) : Finset ℤ :=
  Ico (-(2:ℤ)^(m-21)) (2^m + 2^(m-21))

theorem box_add {u δ : ℤ} (hu : 0 ≤ u) (hu' : u < 2^m)
    (hm : m=a+n+f) (hf : 21 ≤ f)
    (h₁ : -(2:ℤ)^(n+(f-21)) < δ) (h₂ : δ < (2:ℤ)^(n+(f-21))) :
    u + 2^a*δ ∈ Box m := by
  have hp : (0:ℤ) < 2^a := by positivity
  have hl := mul_lt_mul_of_pos_left h₁ hp
  have hr := mul_lt_mul_of_pos_left h₂ hp
  rw [mul_neg,← pow_add,show a+(n+(f-21))=m-21 by omega] at hl
  rw [← pow_add,show a+(n+(f-21))=m-21 by omega] at hr
  exact mem_Ico.mpr ⟨by omega,by omega⟩

theorem class_preserved {u δ : ℤ} (hd : δ ≡ 0 [ZMOD (3:ℤ)^(r-13)]) (a : ℕ) :
    Pass.residue (3^(r-13)) (u+2^a*δ) = Pass.residue (3^(r-13)) u := by
  have h := (hd.mul_left ((2:ℤ)^a)).add_left u
  rw [mul_zero,add_zero] at h
  apply Int.ofNat_inj.mp
  have hp : 0 < (3:ℕ)^(r-13) := by positivity
  rw [Pass.residue_int hp,Pass.residue_int hp,Int.natCast_pow,Nat.cast_ofNat]
  exact h

theorem translated {x B : ℕ} {u δ : ℤ} {H : ℕ → ℤ} {t : BWord}
    (hu : u ∈ L) (hl : t.length = D) (ho : ones t = r)
    (he : numerator t + 3^r ≡ 2^D*x [MOD 3^(r+1)])
    (hx : (2:ℤ)^(a+D)*x ≡ 2^(a+D)*z + 3^14*u [ZMOD (3:ℤ)^(r+1)])
    (hd : (3:ℤ)^14*δ + numerator t = B)
    (hr : δ ≡ 0 [ZMOD (3:ℤ)^(r-13)])
    (hb : H (Pass.residue (3^(r-13)) u) = 2^a*B) :
    Shifted L z r a D 1 H (u+2^a*δ) := by
  refine ⟨u,hu,t,hl,ho,?_,?_⟩
  · rw [class_preserved hr,hb,← hd]
    ring
  · have h := Int.natCast_modEq_iff.mpr he
    push_cast at h
    have h' := h.mul_left ((2:ℤ)^a)
    rw [← mul_assoc,← pow_add] at h'
    rw [Int.natCast_one,mul_one]
    exact h'.trans hx

theorem Slice.mobile_low {R' C' d' : ℕ}
    (h : Slice G q R C d z U) (ha : Aligned U (period q R) d m e L)
    (hq : 0 < q) (hr : R'+r=R+13) (hr' : 13 ≤ r)
    (hm : m=a+n+f) (hf : 21 ≤ f) (ht : a+D=m+e) (hc : C'+D ≤ C)
    (hp : Deficit G q R' C' d') (close : Closes r D n v f) :
    ∃ E : Finset ℤ,
      (E.card:ℝ) ≤ (((2^m+2*2^(m-21):ℕ):ℝ)+period q R) * 2^(-(d':ℝ)/65536) ∧
      ∀ (nbr : ℤ → ℤ → Finset ℤ) (F : ℕ → ℝ),
        (∀ u ∈ L.image (Pass.rem a), ∀ S ⊆ (Pass.fib L a u).image (Pass.rem (a+n)),
          (2:ℝ)^n * F S.card ≤ (S.biUnion (nbr u)).card) →
        (∀ u X Y, Y ∈ nbr u X → Pass.rem a Y = u ∧
          Pass.rem (a+n) Y = Y ∧ Edge r a n v X Y) →
        Pass.Move L L E a (a+n) F := by
  classical
  choose x hx hrep using h.classes ha hq hr' (by omega : r ≤ R+13)
  choose B hB using fun i => close.choose hr' (hx i)
  let H (i : ℕ) : ℤ := 2^a * B i
  let E := (Box m).filter (Shifted L z r a D 1 H)
  have hw (u : ℤ) (hu : u ∈ E) :
      -(2:ℤ)^(m-21) ≤ u ∧ u < -(2:ℤ)^(m-21) + ((2^m+2*2^(m-21):ℕ):ℤ) := by
    obtain ⟨hl,hb⟩ := mem_Ico.mp (mem_filter.mp hu).1
    push_cast
    exact ⟨hl,by omega⟩
  refine ⟨E,h.packet_count ha hq hr hr' ht hc (.inl rfl) hp hw
    (fun u hu => (mem_filter.mp hu).2),?_⟩
  intro nbr F expand valid
  refine Pass.move_labels (Pass.residue (3^(r-13))) nbr (by omega) ?_ ?_
  · simpa only [Nat.add_sub_cancel_left] using expand
  · intro p _ X _ Y hy
    obtain ⟨hu,hy',w,hw',ho,ht'⟩ := valid p X Y hy
    choose t δ hh using fun i => (hB i).2.2 w hw' ho
    refine ⟨hu,fun i => 2^a*δ i,?_⟩
    intro u hu'
    obtain ⟨hul,hx'⟩ := mem_filter.mp hu'
    obtain ⟨hlo,hhi,_,_,_⟩ := ha.projection (by unfold period; positivity) hul
    let i := Pass.residue (3^(r-13)) u
    obtain ⟨hl,hrank,he,hd,hkeep,hmove,lb,ub⟩ := hh i
    have hip := hrep i u hul rfl
    rw [← ht] at hip
    refine ⟨mem_filter.mpr ⟨box_add hlo hhi hm hf lb ub,?_⟩,
      class_preserved hkeep a,Edge.image hx' hy' ht' hmove⟩
    exact translated hul hl hrank he hip hd hkeep rfl

#print axioms Closes.choose
#print axioms Slice.mobile_low

end CollatzLocal.Narrow.DensityRoute.Port.Opening
end

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Opening
open Finset _root_.CollatzLocal.Five _root_.CollatzLocal.Fold CollatzPosDens.Level.FixedTime

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000


variable {G U : Finset ℕ} {q R C d d' z m e a n f v D r R' C' : ℕ}
  {L E : Finset ℤ}

theorem opening_ratio :
    1 + ((2:ℝ)^19)⁻¹ + ((2:ℝ)^30)⁻¹ ≤
      (1-((2:ℝ)^30)⁻¹) * 2^((1:ℝ)/65536) := by
  have hp : (131072:ℕ)^65536 ≤ 131071^65536 * 2^1 := by decide +kernel
  have hs : (131072:ℝ) ≤ 131071 * 2^((1:ℝ)/65536) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity)
      (show (65536:ℕ) ≠ 0 by decide)).mp
    rw [mul_pow,← Real.rpow_mul_natCast (by positivity),show ((1:ℝ)/65536)*↑(65536:ℕ)=1 by norm_num,
      Real.rpow_one]
    rw [pow_one] at hp
    exact_mod_cast hp
  linarith only [hs]

theorem Aligned.ratio {P j : ℕ} (h : Aligned U P d m e L)
    (hp : P*2^30 ≤ 2^m) (hm : 20 ≤ m) (hj : 20 ≤ j)
    (he : (E.card:ℝ) ≤ (((2^m+2*2^(m-j):ℕ):ℝ)+P) * 2^(-(d':ℝ)/65536)) :
    (E.card:ℝ) ≤ 2^(((d:ℝ)-d'+1)/65536)*L.card := by
  have hv : (P:ℝ)*2^30 ≤ 2^m := by exact_mod_cast hp
  have hw : (2:ℝ)^(m-j)*2^20 ≤ 2^m := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hs : (((2^m+2*2^(m-j):ℕ):ℝ)+P) ≤
      ((1-((2:ℝ)^30)⁻¹) * 2^((1:ℝ)/65536))*2^m := by
    push_cast
    refine le_trans ?_ (mul_le_mul_of_nonneg_right opening_ratio (by positivity))
    linarith only [hv,hw,show (0:ℝ) ≤ 2^m by positivity]
  refine he.trans ((mul_le_mul_of_nonneg_right hs (by positivity)).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.lower (by positivity))
  rw [show ((d:ℝ)-d'+1)/65536 = ((1:ℝ)/65536 + -(d':ℝ)/65536) - -(d:ℝ)/65536 by ring,
    Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_add (by norm_num : (0:ℝ)<2)]
  exact le_of_eq (by field_simp)

theorem Slice.low_cost (h : Slice G q R C d z U)
    (ha : Aligned U (period q R) d m e L)
    (hq : 0 < q) (hr : R'+r=R+13) (hr' : 13 ≤ r)
    (hm : m=a+n+f) (hf : 21 ≤ f) (ht : a+D=m+e) (hc : C'+D ≤ C)
    (hp : Deficit G q R' C' d') (close : Closes r D n v f)
    (hwidth : period q R*2^30 ≤ 2^m)
    (nbr : ℤ → ℤ → Finset ℤ) (F : ℕ → ℝ) (hf1 : 0 < F 1)
    (expand : ∀ u ∈ L.image (Pass.rem a), ∀ S ⊆ (Pass.fib L a u).image (Pass.rem (a+n)),
       (2:ℝ)^n * F S.card ≤ (S.biUnion (nbr u)).card)
    (valid : ∀ u X Y, Y ∈ nbr u X → Pass.rem a Y = u ∧
       Pass.rem (a+n) Y = Y ∧ Edge r a n v X Y) :
    (∑ u ∈ L.image (Pass.rem a), Pass.cost L a (a+n) m (fun j => (2:ℝ)^n * F j) u) ≤
      2^(((d:ℝ)-d'+1)/65536) * L.card := by
  obtain ⟨E,he,hmv⟩ := h.mobile_low ha hq hr hr' hm hf ht hc hp close
  have hx := Pass.single_cost (by omega) m (hmv nbr F expand valid) hf1
  rw [Nat.add_sub_cancel_left] at hx
  exact hx.trans (ha.ratio hwidth (by omega) (by decide : 20 ≤ 21) he)

#print axioms opening_ratio
#print axioms Aligned.ratio
#print axioms Slice.low_cost

end CollatzLocal.Narrow.DensityRoute.Port.Opening
end
