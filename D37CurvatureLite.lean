module
public import D37CurvatureLiteEpoch
public import D37CurvatureLiteBudget
public import D37Variance

/-! Expansion for a complete released-row schedule. The scalar guarantee
at each stage is distributed adversarially over the current block and
all remaining positions. No assumption on the distribution of physical
rows, or on the choice of closing translation, is used. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Bellman

open Gauss Finset
set_option maxHeartbeats 1700000
set_option maxRecDepth 4096

variable {M : Live} {m c p t H q s n w : ℕ} {bs : List Part}

theorem cut_product {P : ℕ → Prop} {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ a z : ℝ, 0 ≤ a → 0 ≤ z → a^2 + z^2 ≤ d^2 →
      ∃ E : ℕ → Prop, Expands (shift a) (range (2^n)) (Along E t n H) ∧
        ∀ K, E K → ∃ T, T ≡ K [MOD 2^(t+n)] ∧
          Expands (shift z) (range (2^w)) (Along P (t+n) w T)) :
    Expands (shift d) (range (2^(n+w))) (Along P t (n+w) H) := by
  let R (x y : ℕ × ℕ) := Along P t (n+w) H (pack n x) (pack n y)
  suffices g : Expands (shift d) (range (2^n) ×ˢ range (2^w)) R from
    g.transport _ _ (pack_bij n w) (pack_bij n w) (fun _ _ _ _ e => e)
  apply Disk.product ⟨0,mem_range.mpr (by positivity)⟩ ⟨0,mem_range.mpr (by positivity)⟩ hd
  intro a z ha hz he
  obtain ⟨E,hl,hh⟩ := h a z ha hz he
  refine ⟨Along E t n H,fun i j x y => R (i,x) (j,y),hl,?_,fun _ _ _ _ _ _ _ _ _ e => e⟩
  rintro i _ j _ ⟨K,hK,e⟩
  obtain ⟨T,hT,ht⟩ := hh K hK
  exact Bellman.join (e.trans (hT.symm.add_right _)) ht

theorem recursive (mach : Machine M) (hp : 0 < p)
    (fit : Fits m c p t bs) (live : M bs t s H) (empty : bs=[] → s=0)
    (play : Game (frames bs) s q) :
    Expands (shift (price c p*q)) (range (2^(m-t))) (Along (M [] m 0) t (m-t) H) := by
  induction bs generalizing t H q s with
  | nil =>
    rw [Fits] at fit
    have e := empty rfl
    subst s
    subst t
    rw [Nat.sub_self]
    apply full
    intro i hi j hj
    rw [pow_zero] at hi hj
    exact ⟨H,live,by rw [show i=j by omega]⟩
  | cons b bs ih =>
    have valid := fit
    rw [Fits] at valid
    obtain ⟨ht,he,hm,hv,_,_,tail⟩ := valid
    have hd : 0 ≤ price c p*q := mul_nonneg (price_nonneg _ _) (by positivity)
    have hn : t+(b.e-t)=b.e := Nat.add_sub_of_le ht
    rw [show m-t=(b.e-t)+(m-b.e) by omega]
    apply cut_product hd
    intro a z _ _ hz
    obtain ⟨y,r,hz,ha,un⟩ := allocate fit hp play hz
    let out (u : ℕ) := Game (frames bs) (next b.f (frames bs) u) y
    refine ⟨Exit M b bs out,?_,?_⟩
    · have g := epoch (out:=out) (bs:=bs) Variance.four mach hv
        (show b.e-t ≤ 3400 by omega) t s H r hn live un
      exact g.weaken ⟨0,mem_range.mpr (by positivity)⟩ (fun x _ => shift_le ha x)
    · rintro K ⟨u,hg,hk⟩
      obtain ⟨T,mt,eq⟩ := mach.cut hk
      have z0 : bs=[] → next b.f (frames bs) u = 0 := by
        rintro rfl
        rfl
      have g := ih tail mt z0 hg
      rw [hn]
      exact ⟨T,eq,g.weaken ⟨0,mem_range.mpr (by positivity)⟩ (fun x _ => shift_le hz x)⟩

theorem expand {M : Live} {m c p : ℕ} {bs : List Part}
    (mach : Machine M) (start : M bs 0 0 0) (fit : Fits m c p 0 bs)
    (pg : 0 < p) (game : Game (frames bs) 0 p) :
    Expands (shift ((c:ℝ)/512)) (range (2^m))
      (fun i j => ∃ H, M [] m 0 H ∧ j ≡ i+H [MOD 2^m]) := by
  have h := recursive mach pg fit start (fun _ => rfl) game
  have he : price c p*p = (c:ℝ)/512 := by unfold price; field_simp
  rw [he,Nat.sub_zero] at h
  apply h.mono
  rintro i _ j _ ⟨H,hh,eq⟩
  exact ⟨H,hh,by simpa only [pow_zero,one_mul,zero_add,add_comm H i] using eq⟩

#print axioms cut_product
#print axioms recursive
#print axioms expand
end CollatzLocal.Narrow.DensityRoute.Port.Bellman
end
end
