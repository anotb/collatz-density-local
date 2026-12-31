module
public import D37PassHigh
public import D37HeaderSmall
public import D37ClipTypes
public import Mathlib.Data.Int.Interval

/-! The terminal two-row window and the pair of carry corrections. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Pass
open Finset Real
set_option maxHeartbeats 1500000

open scoped Pointwise
variable {F : ℝ → ℝ} {a b : ℕ} {U V : Finset ℤ}

def shifts (n : ℕ) (T : Finset ℤ) (x y : ℕ) : Prop :=
  ∃ d ∈ T, (x:ℤ) + d ≡ y [ZMOD 2^n]

open CollatzPosDens.Level.FixedTime _root_.CollatzLocal.Fold

def Row (n e r c : ℕ) (d : ℤ) : Prop :=
  ∃ w : BWord, w.length = n+e ∧ ones w = 13 ∧
    (3:ℤ)^14*d = 2^n*r - numerator w ∧ numerator w < 2^n*(3^14*c)

def rows (n e r c : ℕ) : Finset ℤ := by
  classical
  exact (Icc (-((2:ℤ)^n*c)) (2^n)).filter (Row n e r c)

theorem row_mem {n e r c : ℕ} {d : ℤ} (hr : r < 3^14) :
    d ∈ rows n e r c ↔ Row n e r c d := by
  classical
  unfold rows
  rw [mem_filter]
  refine and_iff_right_of_imp ?_
  rintro ⟨w,_,_,he,hu⟩
  exact mem_Icc.mpr (row_bounds (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast hr) (by positivity) (by exact_mod_cast hu) he)

def Completes (n p e r c v : ℕ) : Prop :=
  ∀ w : BWord, w.length = n → ones w ≤ v →
    ∃ t : BWord, t.length = n+p+e ∧ ones t = 13 ∧
      numerator t ≡ 2^(n+p)*r [MOD 3^14] ∧
      numerator t ≡ 3^(13-ones w)*numerator w [MOD 2^n] ∧
      numerator t < 2^(n+p)*(3^14*c)

theorem complete_shifts {n p e r c v q x y : ℕ} (hr : r < 3^14) (hv : v ≤ 13)
    (cap : Completes n p e r c v) (hq : (3:ℤ)^14*q ≡ -1 [ZMOD 2^n])
    (hxy : Clip.Row n v (q * 3^(13-v)) x y) :
    shifts n (rows (n+p) e r c) x y := by
  obtain ⟨w,hl,ho,he⟩ := hxy
  obtain ⟨t,ht,ht',hd,hm,hu⟩ := cap w hl ho
  have hd' : (numerator t:ℤ) ≡ 2^(n+p)*r [ZMOD 3^14] := by
    simpa using Int.natCast_modEq_iff.mpr hd
  obtain ⟨d,hde⟩ := Int.modEq_iff_dvd.mp hd'
  refine ⟨d,(row_mem hr).mpr ⟨t,ht,ht',hde.symm,hu⟩,?_⟩
  let k := 3^(13-ones w)*numerator w
  have hm' : (numerator t:ℤ) ≡ k [ZMOD 2^n] := by
    simpa [k] using Int.natCast_modEq_iff.mpr hm
  have hq' : d ≡ (q:ℤ)*k [ZMOD 2^n] := by
    have hD : (3:ℤ)^14*d ≡ 3^14*((q:ℤ)*k) [ZMOD 2^n] := by
      rw [← hde,← mul_assoc ((3:ℤ)^14)]
      have hz : (2:ℤ)^(n+p)*r ≡ 0 [ZMOD 2^n] :=
        Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
      refine (hz.sub hm').trans ?_
      simpa only [neg_one_mul,zero_sub] using (hq.mul_right (k:ℤ)).symm
    apply Int.modEq_iff_dvd.mpr
    apply (two_three n 14).dvd_of_dvd_mul_left
    rw [mul_sub]
    exact hD.dvd
  rw [mul_assoc q,← pow_add,show 13-v+(v-ones w) = 13-ones w by omega,mul_assoc q] at he
  exact (hq'.add_left x).trans (by simpa [k] using Int.natCast_modEq_iff.mpr he.symm)

theorem complete_pair {n p e r c v q x y : ℕ} (hr : r < 3^14) (hv : v ≤ 13)
    (cap : Completes n p e r c v) (hq : (3:ℤ)^14*q ≡ -1 [ZMOD 2^n])
    (hxy : Clip.Pair n v (q * 3^(13-v)) x y) :
    shifts n (rows (n+p) e r c + rows (n+p) e r c) x y := by
  obtain ⟨u,w,ul,wl,uo,wo,he⟩ := hxy
  let i := x + q * 3^(13-v) * 3^(v-ones u) * numerator u
  have h₁ : Clip.Row n v (q * 3^(13-v)) x i := ⟨u,ul,uo,Nat.ModEq.refl _⟩
  have h₂ : Clip.Row n v (q * 3^(13-v)) i y := ⟨w,wl,wo,he⟩
  obtain ⟨d,hd,hxd⟩ := complete_shifts hr hv cap hq h₁
  obtain ⟨f,hf,hyf⟩ := complete_shifts hr hv cap hq h₂
  refine ⟨d+f,mem_add.mpr ⟨d,hd,f,hf,rfl⟩,?_⟩
  rw [← add_assoc]
  exact (hxd.add_right f).trans hyf

theorem complete_radius {n p e r c v : ℕ} {t : ℝ}
    (hn : 0 < n) (hr : r < 3^14) (hv : v ≤ 13)
    (cap : Completes n p e r c v) (grow : Clip.Radius n v t) :
    Gauss.Expands (Gauss.shift t) (range (2^n)) (shifts n (rows (n+p) e r c)) := by
  obtain ⟨q,hq,h⟩ := odd_multiplier hn 0 14
  rw [pow_zero] at h
  have hodd : Odd (q * 3^(13-v)) := hq.mul ((show Odd (3:ℕ) by decide).pow)
  exact (grow _ hodd).mono (fun _ _ _ _ => complete_shifts hr hv cap h)

theorem complete_radius₂ {n p e r c v : ℕ} {t : ℝ}
    (hn : 0 < n) (hr : r < 3^14) (hv : v ≤ 13)
    (cap : Completes n p e r c v) (grow : Clip.Radius2 n v t) :
    Gauss.Expands (Gauss.shift t) (range (2^n))
      (shifts n (rows (n+p) e r c + rows (n+p) e r c)) := by
  obtain ⟨q,hq,h⟩ := odd_multiplier hn 0 14
  rw [pow_zero] at h
  have hodd : Odd (q * 3^(13-v)) := hq.mul ((show Odd (3:ℕ) by decide).pow)
  exact (grow _ hodd).mono (fun _ _ _ _ => complete_pair hr hv cap h)

structure HeaderInput (e r c : ℕ) : Prop where
  low : 38 ≤ e
  unit : ¬ 3 ∣ r
  size : r < 3^14
  pos : 1 ≤ c
  max : c ≤ 57000
  upper : Header.Upper r c

variable {e r c : ℕ}
theorem HeaderInput.hi (h : HeaderInput e r c) (n : ℕ) :
    Completes n 0 e r c 5 :=
  fun _ hl ho => Header.upper h.low h.unit h.pos h.max h.upper hl ho

def twice (U : Finset ℤ) := U + U

/-- One set of shortened shifts. The reference stays fixed over all choices of d. -/
def Realized (T : Finset ℤ) (z D y : ℕ) (R : ℤ) : Prop :=
  ∀ d ∈ T, ∃ w : BWord, w.length = D ∧ ones w = 13 ∧
    (3:ℤ)^14*d + numerator w = R ∧
    numerator w + 3^13*y ≡ 2^D*z [MOD 3^14]

theorem row_realized {z y n : ℕ} (hr : r < 3^14)
    (hz : 2^n*r + 3^13*y ≡ 2^(n+e)*z [MOD 3^14]) :
    Realized (rows n e r c) z (n+e) y (2^n*(r:ℤ)) := by
  intro d hd
  obtain ⟨w,hw,ho,he,_⟩ := (row_mem hr).mp hd
  refine ⟨w,hw,ho,by linarith,?_⟩
  have hw' : numerator w ≡ 2^n*r [MOD 3^14] := by
    apply Nat.modEq_iff_dvd.mpr
    push_cast
    exact ⟨d,he.symm⟩
  exact (hw'.add_right _).trans hz

theorem row_target {z s : ℕ} (n : ℕ) (hs : ¬3 ∣ s)
    (hz : r + 3^13*s ≡ 2^e*z [MOD 3^14]) :
    ∃ y, (y = 1 ∨ y = 2) ∧ 2^n*r + 3^13*y ≡ 2^(n+e)*z [MOD 3^14] := by
  have hns : ¬3 ∣ 2^n*s :=
    fun h => (Nat.prime_three.dvd_mul.mp h).elim
      (fun h' => (by decide : ¬ 3 ∣ (2:ℕ)) (Nat.prime_three.dvd_of_dvd_pow h')) hs
  refine ⟨(2^n*s)%3,by omega,?_⟩
  have h : 3^13*((2^n*s)%3) ≡ 3^13*(2^n*s) [MOD 3^14] :=
    (Nat.mod_modEq (2^n*s) 3).mul_left' (3^13)
  have h' := hz.mul_left (2^n)
  rw [mul_add,mul_left_comm (2^n) (3^13),← mul_assoc _ (2^e),← pow_add] at h'
  exact (h.add_left _).trans h'

structure Correction (z a ζ o b l : ℕ) (S : Finset ℕ) where
  width : ℕ
  i : ℕ
  j : ℕ
  key : ℕ
  lo : width ≤ j
  mid : j < i
  hi : i < a
  rank : ∀ u ∈ S, ∃ w : BWord, w.length = width ∧ ones w = 11 ∧
      numerator w = key + 3^12*u
  aligned : 2^i + 3*2^j + 9*key + 3^13*ζ ≡ 2^a*z [MOD 3^14]
  target : ζ = 1 ∨ ζ = 2
  sums : ∀ t < l, ∃ u ∈ S, ∃ v ∈ S, u+v = o + 2^b*t

def repair (S : Finset ℕ) (J : ℤ) := S.image (fun u : ℕ => J - u)

variable {z a' ζ o l : ℕ} {S : Finset ℕ}

theorem Correction.realized (h : Correction z a' ζ o b l S) (J : ℤ) :
    Realized (repair S J) z a' ζ (2^h.i + 3*2^h.j + 9*h.key + 3^14*J) := by
  intro d hd
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hd
  obtain ⟨t,ht,ho,he⟩ := Header.correction h.lo h.mid h.hi (h.rank _ hu)
  refine ⟨t,ht,ho,?_,?_⟩
  · rw [he]
    push_cast
    ring
  · rw [he,add_right_comm _ (3^14*u),Nat.ModEq]
    rw [Nat.add_mul_mod_self_left]
    exact h.aligned
#print axioms Correction.realized
#print axioms row_target
#print axioms row_realized

/-- Bounds in units of the entire current binary window. -/
def Bounded (n : ℕ) (T : Finset ℤ) (l u : ℤ) :=
  ∀ d ∈ T, -(2^n*l) ≤ d ∧ d ≤ 2^n*u

variable {l₁ u₁ l₂ u₂ : ℤ} {n : ℕ}
theorem Bounded.add (h : Bounded n U l₁ u₁) (g : Bounded n V l₂ u₂) :
    Bounded n (U+V) (l₁+l₂) (u₁+u₂) := by
  intro d hd
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hd
  obtain ⟨hx₁,hx₂⟩ := h x hx
  obtain ⟨hy₁,hy₂⟩ := g y hy
  constructor <;> linarith

theorem Bounded.mono (h : Bounded n U l₁ u₁) (hl : l₁ ≤ l₂) (hu : u₁ ≤ u₂) :
    Bounded n U l₂ u₂ := by
  intro d hd
  have h0 : 0 ≤ (2:ℤ)^n := by positivity
  exact ⟨(neg_le_neg (mul_le_mul_of_nonneg_left hl h0)).trans (h d hd).1,
    (h d hd).2.trans (mul_le_mul_of_nonneg_left hu h0)⟩

theorem rows_bound (n e r c : ℕ) : Bounded n (rows n e r c) c 1 := by
  classical
  intro d hd
  rw [mul_one]
  exact mem_Icc.mp (mem_filter.mp hd).1

def scale (a : ℕ) (T : Finset ℤ) := T.image (fun t => 2^a*t)
/-- The two upper rows need only the progression guaranteed by the short table. -/
theorem upper_pair {M A D o l c x y s : ℤ} {T : Finset ℤ}
    (hm : 0 < M) (had : A*D = M) (hl : 6*c + 26 < l)
    (cover : ∀ t : ℤ, 0 ≤ t → t < l → ∃ u ∈ T, ∃ v ∈ T, u+v = o+D*t)
    (hx : 0 ≤ x ∧ x < M) (hy : 0 ≤ y ∧ y < M)
    (hs : -(M*(6*c)) ≤ s ∧ s ≤ M*24)
    (he : x + s ≡ y [ZMOD M]) :
    ∃ u ∈ T, ∃ v ∈ T, y = x + s + (-(A*u)) + (A*(o+D*(1+6*c))-A*v) := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_add_fac.mp he
  have hk1 : k < 1+6*c := by
    apply (mul_lt_mul_iff_right₀ hm).mp
    linarith
  have hk2 : -25 < k := by
    apply (mul_lt_mul_iff_right₀ hm).mp
    linarith
  obtain ⟨u,hu,v,hv,h⟩ := cover (1+6*c-k) (by omega) (by omega)
  refine ⟨u,hu,v,hv,?_⟩
  have e := congrArg (fun z => A*z) h
  change A*(u+v) = A*(o + D*(1+6*c-k)) at e
  rw [mul_add A o, ← mul_assoc,had] at e
  have ea : A*(o + D*(1+6*c)) = A*o+M*(1+6*c) := by
    rw [mul_add A o,← mul_assoc,had]
  rw [ea]
  linarith only [e,hk]

def offset (o b c : ℕ) : ℤ := o+2^b*(1+6*(c:ℤ))

def corrected (n b o c : ℕ) (S : Finset ℕ) (T : Finset ℤ) :=
  T + scale (n-b) (repair S 0) + scale (n-b) (repair S (offset o b c))

theorem Correction.movement {x y : ℕ} (h : Correction z a' ζ o b l S) (hb : b ≤ n)
    (hl : 6*c+26 < l)
    (hU : Bounded n U (6*c) 24)
    (hx : x < 2^n) (hy : y < 2^n) (hxy : shifts n U x y) :
    (y:ℤ)-x ∈ corrected n b o c S U := by
  obtain ⟨s,hs,hxy⟩ := hxy
  have hm : (2:ℤ)^(n-b) * 2^b = 2^n := by rw [← pow_add,Nat.sub_add_cancel hb]
  have hc (t : ℤ) (ht : 0 ≤ t) (htl : t < (l:ℤ)) :
      ∃ u ∈ S.image (fun i : ℕ => (i:ℤ)), ∃ v ∈ S.image (fun i : ℕ => (i:ℤ)),
        u + v = (o:ℤ) + 2^b*t := by
    obtain ⟨u,hu,v,hv,he⟩ := h.sums t.toNat (by omega)
    refine ⟨u,mem_image_of_mem _ hu,v,mem_image_of_mem _ hv,?_⟩
    have hh := congrArg (fun k : ℕ => (k:ℤ)) he
    push_cast at hh
    rwa [Int.toNat_of_nonneg ht] at hh
  obtain ⟨u,hu,v,hv,he⟩ := upper_pair (by positivity) hm (c:=(c:ℤ))
    (by exact_mod_cast hl) hc ⟨by positivity,by exact_mod_cast hx⟩
    ⟨by positivity,by exact_mod_cast hy⟩ (hU _ hs) hxy
  obtain ⟨u,huS,rfl⟩ := mem_image.mp hu
  obtain ⟨v,hvS,rfl⟩ := mem_image.mp hv
  refine mem_add.mpr ⟨_,mem_add.mpr ⟨_,hs,_,mem_image_of_mem _ (mem_image_of_mem _ huS),rfl⟩,
    _,mem_image_of_mem _ (mem_image_of_mem _ hvS),?_⟩
  dsimp [offset]
  linarith only [he]

theorem Correction.growth (h : Correction z a' ζ o b l S) (hb : b ≤ n)
    (hl : 6*c+26 < l)
    (hU : Bounded n U (6*c) 24)
    (g : Gauss.Expands F (range (2^n)) (shifts n U)) :
    Gauss.Expands F (range (2^n)) (fun x y => (y:ℤ)-x ∈ corrected n b o c S U) :=
  g.mono (fun _ hx _ hy => h.movement hb hl hU (mem_range.mp hx) (mem_range.mp hy))

#print axioms Correction.growth

theorem terminal_of_radius {t : ℝ} (hn : 0 < n) (h : HeaderInput e r c) (g : Clip.Radius2 n 5 t) :
    Gauss.Expands (Gauss.shift t) (range (2^n))
      (shifts n (twice (rows n e r c))) :=
  complete_radius₂ (n:=n) (p:=0) (v:=5) hn h.size (by decide) (h.hi n) g

theorem corrected_of_radius {t : ℝ} (hn : 0 < n) (h : HeaderInput e r c) (g : Clip.Radius2 n 5 t)
    (d : Correction z a' ζ o b l S) (hb : b ≤ n) (hl : 6*c+26 < l) :
    Gauss.Expands (Gauss.shift t) (range (2^n))
      (fun x y => (y:ℤ)-x ∈ corrected n b o c S (twice (rows n e r c))) := by
  have ht := let h := rows_bound n e r c; h.add h
  exact d.growth hb hl (ht.mono (by omega) (by norm_num)) (terminal_of_radius hn h g)

#print axioms corrected_of_radius

end CollatzLocal.Narrow.DensityRoute.Port.Pass
end
end
