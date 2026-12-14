module

public import Level.Count.Power.PowerSeeds
public import Level.Count.Power.PowerLocalPrice

/-!
# Four scalar transfers with the same residue keys

Project all frequencies to depth 17. The first row uses the complex
disks there. Each subsequent row remembers only the radius needed at
a projected frequency. The same doubling recurrence transports these
radii with coefficients one half.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Seed.Rise
open Finset CollatzPosDens
open Five.Baby (Inside)

def modulus : ℕ := 3 ^ 17

def Paid (U T : Dict) (x : ℕ) : Prop :=
  let a := (T.get x).b
  let c := (T.get (center modulus (2 * x))).b
  a ≤ 2 * c ∧ Fits (U.get x) (2 * c - a)

instance (U T : Dict) (x : ℕ) : Decidable (Paid U T x) := by
  unfold Paid
  dsimp
  infer_instance

def active (U T : Dict) (i : ℕ) : Bool :=
  let x := T.key i
  decide (x = 0 ∨ (Paid U T x ∧ (T.Active (back modulus x) ∨ Paid U T (back modulus x))))

def prior (U T : Dict) (i : ℕ) : Bool :=
  let x := U.key i
  decide (x = 0 ∨ Fits (U.get x) T.cold ∨ T.Due modulus x)

def cap (T : Dict) (R i : ℕ) : Bool :=
  let x := T.key i
  decide (x = 0 ∨ Fits (T.get x) R)

structure Step (U T : Dict) : Prop where
  old : 0 < U.size
  new : 0 < T.size
  cold : U.cold ≤ T.cold
  head : Orbit.Covers (active U T) 0 T.size
  tail : Orbit.Covers (prior U T) 0 U.size

structure Cap (T : Dict) (R : ℕ) : Prop where
  size : 0 < T.size
  cold : T.cold ≤ R
  all : Orbit.Covers (cap T R) 0 T.size

variable {x y d R : ℕ} {U T : Dict}

theorem Cap.fit (h : Cap T R) (hx : 0 < x) : Fits (T.get x) R := by
  by_cases ha : T.Active x
  · have he : T.key (T.pos x) = 0 ∨ Fits (T.get (T.key (T.pos x))) R :=
      of_decide_eq_true (h.all _ (Nat.zero_le _) (Nat.mod_lt _ h.size))
    rw [show T.key (T.pos x) = x from ha] at he
    exact he.resolve_left hx.ne'
  rw [Dict.absent ha]
  exact ⟨h.cold,by unfold Inside zero; norm_num; positivity⟩

theorem Step.charge (h : Step U T) (hx : 0 < x) (ha : T.Active x) :
    Paid U T x ∧ (T.Active (back modulus x) ∨ Paid U T (back modulus x)) := by
  let z := T.key (T.pos x)
  have he : z = 0 ∨ (Paid U T z ∧ (T.Active (back modulus z) ∨ Paid U T (back modulus z))) :=
    of_decide_eq_true (h.head _ (Nat.zero_le _) (Nat.mod_lt _ h.new))
  rw [show z = x from ha] at he
  exact he.resolve_left hx.ne'

theorem Step.paid (h : Step U T) (hx : Legal modulus x) : Paid U T x := by
  by_cases ha : T.Active x
  · exact (h.charge hx.1 ha).1
  by_cases hb : T.Active (center modulus (2 * x))
  · obtain ⟨hc,hd⟩ := next_back (by decide : modulus % 2 = 1) hx
    have he := (h.charge hc hb).2
    rw [hd] at he
    exact he.resolve_left ha
  have hfit : Fits (U.get x) T.cold := by
    by_cases h₁ : U.Active x
    · let z := U.key (U.pos x)
      have he : z = 0 ∨ Fits (U.get z) T.cold ∨ T.Due modulus z :=
        of_decide_eq_true (h.tail _ (Nat.zero_le _) (Nat.mod_lt _ h.old))
      rw [show z = x from h₁] at he
      exact (he.resolve_left hx.1.ne').resolve_right (not_or.mpr ⟨ha,hb⟩)
    rw [Dict.absent h₁]
    exact ⟨h.cold,by unfold Inside zero; norm_num; positivity⟩
  unfold Paid
  rw [Dict.absent ha,Dict.absent hb]
  change T.cold ≤ 2 * T.cold ∧ Fits (U.get x) (2 * T.cold - T.cold)
  rw [show 2 * T.cold - T.cold = T.cold by omega]
  exact ⟨by omega,hfit⟩

private theorem same_center (x : ℕ) :
    center modulus (2 * x) = center modulus (2 * center modulus x) := by
  have he : (2 * x) % modulus = (2 * (x % modulus)) % modulus := by
    rw [Nat.mul_mod 2 x modulus, Nat.mod_eq_of_lt (by decide : 2 < modulus)]
  have hlt := Nat.mod_lt x (by decide : 0 < modulus)
  have ho : modulus % 2 = 1 := by decide
  unfold center
  rw [he]
  by_cases h : 2 * (x % modulus) < modulus
  · rw [ite_eq_left h]
  rw [ite_eq_right h,Nat.mod_eq_sub_mod (by omega : modulus ≤ 2 * (x % modulus)),
    Nat.mod_eq_of_lt (by omega : 2 * (x % modulus) - modulus < modulus),
    Nat.mod_eq_of_lt (by omega : 2 * (modulus - x % modulus) < modulus)]
  split_ifs <;> omega

noncomputable section

def Control (d : ℕ) (T : Dict) : Prop :=
  ∀ x : ℕ, x % 3 ≠ 0 → ∀ r, Fits (T.get (center modulus x)) r →
      ‖Y d x‖ ≤ (r : ℝ) / M

def State (d : ℕ) (T : Dict) (E : ℝ) : Prop :=
  ∀ x < 3 ^ d, x % 3 ≠ 0 → ‖Y d x‖ ≤ Rad (T.get (center modulus x)) + E

theorem control_first (p : Proved 17 T) : Control 17 T := by
  intro x hx r h
  have hc := orient_distance 17 x (zero 0)
  have hz : V (orient (3 ^ 17) x (zero 0)) = 0 := by
    rw [orient]
    split <;> simp [V_zero,V_flip]
  rw [hz,V_zero,sub_zero,sub_zero] at hc
  rw [hc]
  refine (norm_le_norm_sub_add _ (V (T.get (center modulus x)))).trans ?_
  rw [add_comm ‖_ - _‖]
  exact (add_le_add le_rfl ((p _ (center_legal (by decide) hx)).trans_eq (add_zero _))).trans h.bound

theorem Step.contract (H : Step U T) (hd : 17 ≤ d) (p : Control d U)
    {E : ℝ} (e : State (d+1) T E) : State (d+1) T (E/2) := by
  intro y hy hy'
  let n := 3 ^ (d + 1)
  have hn : n % 2 = 1 := by
    rw [← Nat.odd_iff]
    exact (by decide : Odd 3).pow
  have h3 : n % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (by omega : d + 1 ≠ 0))
  let x := if y % 2 = 0 then y / 2 else (y + n) / 2
  change y < n at hy
  have hh : 2 * x = y ∨ 2 * x = y + n := by unfold x; split <;> omega
  have hx : x < n := by omega
  have hu : x % 3 ≠ 0 := by omega
  have hc : Y (d+1) y = Y (d+1) (2 * x) ∧
      center modulus y = center modulus (2 * x) := by
    rcases hh with h | h
    · rw [h]; exact ⟨rfl,rfl⟩
    rw [h]
    constructor
    · rw [Y,Y,Nat.cast_add,show (n : ResidueGroup (d+1)) = 0 from ZMod.natCast_self _,add_zero]
    have hn' : modulus ∣ n := pow_dvd_pow _ (by omega : 17 ≤ d+1)
    rw [center,center,Nat.add_mod y n modulus,Nat.mod_eq_zero_of_dvd hn',Nat.add_zero,Nat.mod_mod]
  have ha := e x hx hu
  obtain ⟨hle,hfit⟩ := H.paid (center_legal (by decide : 0 < 17) hu)
  have hb := p x hu _ hfit
  rw [Nat.cast_sub hle,Nat.cast_mul,Nat.cast_ofNat] at hb
  rw [hc.1,hc.2,same_center,Y_step,norm_div,Complex.norm_ofNat]
  refine (div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  rw [norm_mul,AddChar.norm_apply,one_mul]
  change ‖Y (d+1) x‖ ≤ Rad (T.get (center modulus x)) + E at ha
  change ‖Y d x‖ ≤ (2 * ((T.get (center modulus (2 * center modulus x))).b : ℝ) -
    ((T.get (center modulus x)).b : ℝ)) / M at hb
  norm_num [Rad,M] at ha hb ⊢
  linarith only [ha,hb]

theorem Step.control (H : Step U T) (hd : 17 ≤ d) (p : Control d U) :
    Control (d+1) T := by
  let S := (range (3 ^ (d+1))).filter (fun x => x % 3 ≠ 0)
  let f (x : ℕ) := ‖Y (d+1) x‖ - Rad (T.get (center modulus x))
  have hn : 3 ≤ (3 : ℕ) ^ (d+1) := Nat.pow_le_pow_right (n := 3) (by decide)
    (by omega : 1 ≤ d+1)
  obtain ⟨w,hw,hmax⟩ := exists_max_image S f
    (show S.Nonempty from ⟨1,mem_filter.mpr ⟨mem_range.mpr (by omega),by decide⟩⟩)
  have hE : State (d+1) T (f w) := by
    intro x hx hu
    rw [add_comm (Rad _)]
    exact sub_le_iff_le_add.mp (hmax x (mem_filter.mpr ⟨mem_range.mpr hx,hu⟩))
  have hhalf : f w ≤ f w / 2 := by
    unfold f at *
    rw [sub_le_iff_le_add, add_comm (_ / 2)]
    exact H.contract hd p hE w (mem_range.mp (mem_filter.mp hw).1) (mem_filter.mp hw).2
  intro x hx r hr
  have h₁ : modulus ∣ 3 ^ (d+1) := pow_dvd_pow _ (by omega : 17 ≤ d+1)
  have h₂ : 3 ∣ 3 ^ (d+1) := dvd_pow_self _ (by omega)
  have hh := hE (x % 3 ^ (d+1)) (Nat.mod_lt _ (by positivity))
    (by rwa [Nat.mod_mod_of_dvd _ h₂])
  have hc : center modulus (x % 3 ^ (d+1)) = center modulus x := by
    rw [center,center,Nat.mod_mod_of_dvd _ h₁]
  rw [hc,Y,ZMod.natCast_mod] at hh
  refine hh.trans ?_
  exact (add_le_of_nonpos_right (by linarith only [hhalf] : f w ≤ 0)).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hr.1) M_pos.le)

theorem Control.power (h : Control d T) (hc : Cap T R) (hd : 17 ≤ d) (ht : d ≤ 190)
    (hr : R * (PowerLocal.profile d).n ≤ M * (PowerLocal.profile d).d) :
    PowerAt d (mixedWeight d) := by
  intro y hy
  have hu : y.val % 3 ≠ 0 := by
    intro hz
    let f := residueReduction (by omega : 1 ≤ d)
    have h₁ := hy.map f
    have he : f y = 0 := by
      rw [← ZMod.natCast_zmod_val y,map_natCast]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hz)
    let _ : Nontrivial (ResidueGroup 1) := by change Nontrivial (ZMod 3); infer_instance
    exact h₁.ne_zero he
  have hn := h y.val hu R (hc.fit (center_legal (by decide : 0 < 17) hu).1)
  rw [Y,ZMod.natCast_zmod_val,conjugate,Complex.norm_conj] at hn
  refine hn.trans ?_
  change (R : ℝ) / M ≤ PowerLocal.C d
  rw [PowerLocal.C_eq ht,div_le_div_iff₀ M_pos
    (Nat.cast_pos.mpr (PowerLocal.profile_num ht)),mul_comm _ (M : ℝ)]
  exact_mod_cast hr

end
end CollatzLocal.Narrow.Seed.Rise
end
