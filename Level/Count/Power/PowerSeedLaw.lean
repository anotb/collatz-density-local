module

public import Level.Count.Power.PowerSeedStep
public import Level.Count.Power.PowerCache
public import Level.Count.Power.PowerMain

/-!
# Sparse verification of doubling on one residue ring

Only the key returned by a lookup is trusted, and only after comparing
the key with the requested integer. Hashing need not be injective.
Two omitted neighbors use the default disk. If the projected input
would exceed that disk, the previous row must name a present endpoint
at each of its three lifts.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Seed
open Five.Baby CollatzPosDens Finset

structure Dict where
  cold : ℕ
  size : ℕ
  index : ℕ → ℕ
  packed : ℕ → ℕ

namespace Dict

def pos (T : Dict) (x : ℕ) : ℕ := T.index x % T.size

def word (T : Dict) (i : ℕ) : ℕ :=
  (Orbit.atNat T.packed (i / 64) >>> (128 * (i % 64))) % 2 ^ 128

def key (T : Dict) (i : ℕ) : ℕ := T.word i % 2 ^ 26

def Active (T : Dict) (x : ℕ) : Prop := T.key (T.pos x) = x

instance (T : Dict) (x : ℕ) : Decidable (T.Active x) := by unfold Active; infer_instance

def get (T : Dict) (x : ℕ) : Point :=
  if T.Active x then
    let w := T.word (T.pos x)
    ⟨(((w >>> 26) % 2 ^ 35 : ℕ) : ℤ) - 2 ^ 34,
     (((w >>> 61) % 2 ^ 35 : ℕ) : ℤ) - 2 ^ 34, w >>> 96⟩
  else zero T.cold

def read (T : Dict) (n x : ℕ) : Point := orient n x (T.get (center n x))

def proj (T : Dict) (n x : ℕ) : Point := if n = 1 then base else T.read n x

def Due (T : Dict) (n x : ℕ) : Prop := T.Active x ∨ T.Active (center n (2 * x))

instance (T : Dict) (n x : ℕ) : Decidable (T.Due n x) := by unfold Due; infer_instance

theorem absent {T : Dict} {x : ℕ} (h : ¬ T.Active x) : T.get x = zero T.cold := by
  rw [get,ite_eq_right h]

end Dict

def budget (d x : ℕ) : ℕ :=
  if 4 ≤ d ∧ x % 2 = 1 then 770
  else if 8 ≤ d ∧ x % 2 = 0 ∧ x % 8 ≠ 0 then 660 else 1000

def bound (d x : ℕ) : ℕ := M * budget d x / localSeed d

def Move (d : ℕ) (U T : Dict) (x : ℕ) : Prop :=
  Good (3 ^ (d + 1)) x (T.get x) (U.proj (3 ^ d) x) (T.read (3 ^ (d + 1)) (2 * x))

instance (d : ℕ) (U T : Dict) (x : ℕ) : Decidable (Move d U T x) := by unfold Move; infer_instance

def Charge (d : ℕ) (U T : Dict) (x : ℕ) : Prop :=
  Fits (T.get x) (bound (d + 1) x) ∧ Move d U T x ∧
    (T.Active (back (3 ^ (d + 1)) x) ∨ Move d U T (back (3 ^ (d + 1)) x))

instance (d : ℕ) (U T : Dict) (x : ℕ) : Decidable (Charge d U T x) := by unfold Charge; infer_instance

def Lifts (d : ℕ) (U T : Dict) (x : ℕ) : Prop :=
  Fits (U.get x) T.cold ∨
    (T.Due (3 ^ (d + 1)) x ∧ T.Due (3 ^ (d + 1)) (3 ^ d - x) ∧
      T.Due (3 ^ (d + 1)) (3 ^ d + x))

instance (d : ℕ) (U T : Dict) (x : ℕ) : Decidable (Lifts d U T x) := by unfold Lifts; infer_instance

def rowTest (d : ℕ) (U T : Dict) (i : ℕ) : Bool :=
  decide (T.key i = 0 ∨ Charge d U T (T.key i))

def oldTest (d : ℕ) (U T : Dict) (i : ℕ) : Bool :=
  decide (U.key i = 0 ∨ Lifts d U T (U.key i))

structure Stage (d : ℕ) (U T : Dict) : Prop where
  size : 0 < T.size
  cold : U.cold ≤ T.cold
  cap : T.cold * localSeed (d + 1) ≤ M * 660
  rows : Orbit.Covers (rowTest d U T) 0 T.size
  prior : (d = 0 ∧ Move d U T 1) ∨
    (0 < d ∧ 0 < U.size ∧ Orbit.Covers (oldTest d U T) 0 U.size)

variable {d x : ℕ} {U T : Dict}

theorem Stage.charge (h : Stage d U T) (hx : 0 < x) (ha : T.Active x) : Charge d U T x := by
  have he : T.key (T.pos x) = 0 ∨ Charge d U T (T.key (T.pos x)) :=
    of_decide_eq_true (h.rows _ (Nat.zero_le _) (Nat.mod_lt _ h.size))
  rw [show T.key (T.pos x) = x from ha] at he
  exact he.resolve_left hx.ne'

theorem Stage.lifts (h : Stage d U T) (hd : 0 < d) (hx : 0 < x) : Lifts d U T x := by
  by_cases ha : U.Active x
  · obtain ⟨_,hu,rows⟩ := h.prior.resolve_left (by rintro ⟨he,_⟩; omega)
    have he : U.key (U.pos x) = 0 ∨ Lifts d U T (U.key (U.pos x)) :=
      of_decide_eq_true (rows _ (Nat.zero_le _) (Nat.mod_lt _ hu))
    rw [show U.key (U.pos x) = x from ha] at he
    exact he.resolve_left hx.ne'
  left
  rw [Dict.absent ha]
  exact ⟨h.cold,by unfold Inside zero; norm_num; positivity⟩

theorem Stage.fit (h : Stage d U T) (hx : 0 < x) : Fits (T.get x) (bound (d + 1) x) := by
  by_cases ha : T.Active x
  · exact (h.charge hx ha).1
  rw [Dict.absent ha]
  refine ⟨(Nat.le_div_iff_mul_le ?_).mpr (h.cap.trans ?_),by unfold Inside zero; norm_num; positivity⟩
  · unfold localSeed; split <;> decide
  exact Nat.mul_le_mul_left M (by unfold budget; split_ifs <;> decide)

theorem next_back {n : ℕ} (hn : n % 2 = 1) (hx : Legal n x) :
    0 < center n (2 * x) ∧ back n (center n (2 * x)) = x := by
  rw [center,Nat.mod_eq_of_lt hx.2.1]
  unfold back Legal at *
  split_ifs <;> omega

theorem Stage.move (h : Stage d U T) (hx : Legal (3 ^ (d + 1)) x)
    (ha : T.Due (3 ^ (d + 1)) x) : Move d U T x := by
  by_cases h₁ : T.Active x
  · exact (h.charge hx.1 h₁).2.1
  have ho : 3 ^ (d + 1) % 2 = 1 := by
    rw [← Nat.odd_iff]
    exact (by decide : Odd 3).pow
  obtain ⟨h₂,he⟩ := next_back ho hx
  have h₃ := (h.charge h₂ (ha.resolve_left h₁)).2.2
  rw [he] at h₃
  exact h₃.resolve_left h₁

private theorem centered_lift {m : ℕ} (hx : 2 * x < m * 3) :
    x = center m x ∨ x = m - center m x ∨ x = m + center m x := by
  by_cases hu : x < m
  · rw [center,Nat.mod_eq_of_lt hu]
    split <;> omega
  have h : x % m = x - m := by
    rw [Nat.mod_eq_sub_mod (by omega : m ≤ x),Nat.mod_eq_of_lt (by omega)]
  rw [center,h]
  split <;> omega

theorem Stage.quiet (h : Stage d U T) (hd : 0 < d) (hx : Legal (3 ^ (d + 1)) x)
    (ha : ¬ T.Due (3 ^ (d + 1)) x) : Fits (U.get (center (3 ^ d) x)) T.cold := by
  rcases h.lifts hd (center_legal hd hx.2.2).1 with h₁ | ⟨h₁,h₂,h₃⟩
  · exact h₁
  have ht := hx.2.1
  rw [pow_succ] at ht
  exfalso
  apply ha
  rcases centered_lift ht with he | he | he
  · rwa [← he] at h₁
  · rwa [← he] at h₂
  rwa [← he] at h₃

noncomputable section

def Around (T : Dict) (d : ℕ) (E : ℝ) : Prop :=
  ∀ x, Legal (3 ^ d) x → ‖Y d x - V (T.get x)‖ ≤ Rad (T.get x) + E

def Proved (d : ℕ) (T : Dict) : Prop := Around T d 0

def Rates (d : ℕ) : Prop := ∀ x, Legal (3 ^ d) x →
  ‖Y d x‖ * (localSeed d : ℝ) ≤ budget d x

theorem Proved.proj (h : Proved d U) (hx : x % 3 ≠ 0) :
    ‖Y d x - V (U.proj (3 ^ d) x)‖ ≤ Rad (U.proj (3 ^ d) x) := by
  rw [Dict.proj]
  split
  next he =>
    have hd : d = 0 := by
      by_contra! ht
      have hh : 3 ^ 1 ≤ (3 : ℕ) ^ d := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    subst d
    rw [Y_zero,V_base,sub_self,norm_zero]
    exact div_nonneg (Nat.cast_nonneg _) M_pos.le
  next he =>
    have hd : 0 < d := by by_contra! h; rw [show d = 0 by omega] at he; contradiction
    rw [Dict.read,orient_distance,orient_rad]
    simpa only [add_zero] using h _ (center_legal hd hx)

theorem Stage.contract (h : Stage d U T) (hp : Proved d U) {E : ℝ}
    (he : Around T (d + 1) E) : Around T (d + 1) (E / 2) := by
  intro y hy
  let x := back (3 ^ (d + 1)) y
  obtain ⟨hx,hc⟩ := back_center hy
  have hra := he x hx
  have hrb := hp.proj hx.2.2
  have claim : ‖Y (d + 1) (2 * x) - V (T.read (3 ^ (d + 1)) (2 * x))‖ ≤
      Rad (T.read (3 ^ (d + 1)) (2 * x)) + E / 2 := by
    rw [Y_step]
    by_cases hv : Move d U T x
    · exact Good.bound hv hra hrb
    have hq : ¬ T.Due (3 ^ (d + 1)) x := fun ht => hv (h.move hx ht)
    have hd : 0 < d := by
      rcases h.prior with ⟨rfl,h₁⟩ | h₁
      · have h₂ : x = 1 := by change Legal 3 x at hx; unfold Legal at hx; omega
        exact False.elim (hv (h₂.symm ▸ h₁))
      exact h₁.1
    have hsmall := h.quiet hd hx hq
    have hU : ‖Y d x‖ ≤ (T.cold : ℝ) / M := by
      have h₁ : ‖Y d x‖ = ‖Y d (center (3 ^ d) x)‖ := by
        have h₂ := orient_distance d x (zero 0)
        rw [V_zero] at h₂
        simp only [orient] at h₂
        split at h₂
        · simpa only [V_zero,sub_zero] using h₂
        simpa only [V_flip,V_zero,map_zero,sub_zero] using h₂
      rw [h₁]
      refine (norm_le_norm_sub_add _ (V (U.get (center (3 ^ d) x)))).trans ?_
      rw [add_comm]
      exact (add_le_add le_rfl ((hp _ (center_legal hd hx.2.2)).trans_eq (add_zero _))).trans
        hsmall.bound
    have hx₀ : ¬ T.Active x := fun h₀ => hq (Or.inl h₀)
    have hy₀ : ¬ T.Active (center (3 ^ (d + 1)) (2 * x)) := fun h₀ => hq (Or.inr h₀)
    rw [Dict.absent hx₀,V_zero,sub_zero] at hra
    rw [Dict.read,Dict.absent hy₀,orient_rad]
    have hv₀ : V (orient (3 ^ (d + 1)) (2 * x) (zero T.cold)) = 0 := by
      unfold orient
      split <;> simp [V_flip,V_zero]
    rw [hv₀,sub_zero,norm_div,Complex.norm_ofNat]
    refine (div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
    rw [norm_mul, AddChar.norm_apply,one_mul]
    change ‖Y (d + 1) x‖ ≤ (T.cold : ℝ) / M + E at hra
    change _ ≤ (T.cold : ℝ) / M + E / 2
    linarith only [hra,hU]
  change center (3 ^ (d + 1)) (2 * x) = y at hc
  rw [Dict.read,orient_distance,orient_rad,hc] at claim
  exact claim

theorem Stage.prove (h : Stage d U T) (hp : Proved d U) : Proved (d + 1) T := by
  let n := 3 ^ (d + 1)
  let S := (range n).filter (Legal n)
  let f (x : ℕ) := ‖Y (d + 1) x - V (T.get x)‖ - Rad (T.get x)
  have hn : 3 ≤ n := Nat.pow_le_pow_right (n := 3) (by decide) (by omega : 1 ≤ d + 1)
  have hm : S.Nonempty := ⟨1,mem_filter.mpr ⟨mem_range.mpr (by omega),
    by unfold Legal; omega⟩⟩
  obtain ⟨w, hw, hmax⟩ := exists_max_image S f hm
  have he : Around T (d + 1) (f w) := by
    intro x hx
    rw [add_comm (Rad (T.get x))]
    exact sub_le_iff_le_add.mp (hmax x (mem_filter.mpr
      ⟨mem_range.mpr (by change Legal n x at hx; unfold Legal at hx; omega),hx⟩))
  have h₁ := h.contract hp he w (mem_filter.mp hw).2
  have h₂ : f w ≤ f w / 2 := by
    change _ - _ ≤ _
    rw [sub_le_iff_le_add,add_comm (f w / 2)]
    exact h₁
  intro x hx
  exact (he x hx).trans (add_le_add le_rfl (by linarith only [h₂]))

theorem Stage.rates (h : Stage d U T) (hp : Proved (d + 1) T) : Rates (d + 1) := by
  intro x hx
  have he : ‖Y (d + 1) x‖ ≤ (bound (d + 1) x : ℝ) / M := by
    refine (norm_le_norm_sub_add _ (V (T.get x))).trans ?_
    rw [add_comm]
    exact (add_le_add le_rfl ((hp x hx).trans_eq (add_zero _))).trans (h.fit hx.1).bound
  refine (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ M_pos,mul_comm (budget (d + 1) x : ℝ)]
  exact_mod_cast (show bound (d + 1) x * localSeed (d + 1) ≤ M * budget (d + 1) x from
    Nat.div_mul_le_self _ _)

theorem seed_eq {s : ℕ} (hs : s ≤ 16) : mixedWeight s = (localSeed s : ℝ) / 1000 := by
  have he (a b k : ℕ) : earlyWeight a b k s = (localSeed s : ℝ) / 1000 := by
    rw [earlyWeight,earlyNum,earlyDen,Nat.sub_eq_zero_of_le hs,
      Nat.sub_eq_zero_of_le (show min s k ≤ 85 by omega),
      Nat.sub_eq_zero_of_le (show min s k ≤ 16 by omega)]
    simp
  rw [mixedWeight,he,he,he,max_self,max_self]
  apply max_eq_right
  rw [unmarkedWeight_early (by omega),
    div_le_div_iff₀ (Nat.cast_pos.mpr (unmarkedDen_pos _)) (by norm_num)]
  exact_mod_cast (show ∀ s ≤ 16, unmarkedNum s * 1000 ≤ localSeed s * unmarkedDen s by
    decide +kernel) s hs

theorem Rates.centered (h : Rates d) (hd : 0 < d) (ht : d ≤ 16)
    (y : ResidueGroup d) (hy : IsUnit y) :
    ‖refLawDft d y‖ * mixedWeight d ≤ (budget d (center (3 ^ d) y.val) : ℝ) / 1000 := by
  let x := y.val
  have hu : x % 3 ≠ 0 := by
    intro hz
    let f := residueReduction (by omega : 1 ≤ d)
    have hu := hy.map f
    have he : f y = 0 := by
      rw [← ZMod.natCast_zmod_val y, map_natCast]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hz)
    letI : Nontrivial (ResidueGroup 1) := by change Nontrivial (ZMod 3); infer_instance
    exact hu.ne_zero he
  have hx := center_legal hd hu
  have hn : ‖refLawDft d y‖ = ‖Y d (center (3 ^ d) x)‖ := by
    have hc := orient_distance d x (zero 0)
    have ho (p t : ℕ) : V (orient p t (zero 0)) = 0 := by
      rw [orient]
      split <;> simp [V_zero,V_flip]
    rw [ho,V_zero,sub_zero,sub_zero] at hc
    refine Eq.trans ?_ hc
    rw [Y, show (x : ResidueGroup d) = y from ZMod.natCast_zmod_val y, conjugate,
      Complex.norm_conj]
  rw [hn,seed_eq ht,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h _ hx) (by norm_num)

theorem Rates.power (h : Rates d) (hd : 0 < d) (ht : d ≤ 16) : PowerAt d (mixedWeight d) := by
  intro y hy
  rw [le_div_iff₀ (mixedWeight_pos _)]
  exact (h.centered hd ht y hy).trans (by unfold budget; split_ifs <;> norm_num)

end
end CollatzLocal.Narrow.Seed
end
