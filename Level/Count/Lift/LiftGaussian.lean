module

public import Level.Count.Lift.LiftSum
public import Level.Count.Selection.ProfileCyclic
public import Level.Count.Lift.LiftBridge
public import Level.Count.Selection.ProfileWide
import Mathlib.Data.Int.ModEq
public import Level.Count.Lift.LiftLedger
public import Level.Count.Comparison.GaussNormal

/-!
# Passing a Gaussian expansion certificate to the two budget laws

There are two inputs. The normal mesh supplies directed upper and lower
powers at the tabulated quantiles. For each allowed low address a binary
relation must admit a realization by a fixed translate and a unit multiple
of its displacements. The input set is supplied only after these choices.
-/

@[expose] public section
namespace CollatzLocal.Narrow.LiftReplay

open Finset Gauss
open scoped Pointwise

def NormalBounds (s : Data) : Prop :=
  ∀ h < s.points,
    cdf (6 - (h : ℝ) / 512) ^ 65536 * 2 ^ s.lo h ≤ 1 ∧
    1 ≤ cdf (6 - (h : ℝ) / 512) ^ 65536 * 2 ^ s.hi h

def Angular (s : Data) : Prop :=
  ∀ a, a < s.profiles →
    let p := s.profile a
    ∀ n, 600 ≤ n → 317 * n + 6000 ≤ 200 * p.width →
    ∀ i, (i = 1 ∨ i = 2) → ∀ z < 3 ^ p.steps,
    ∃ y : ℕ → ℕ, (∀ j, y j = 1 ∨ y j = 2) ∧
      (p.mult 2 + p.mult 3 + p.mult 4 = 0 →
        ∃ d, p.duration 1 = p.duration 0 + d ∧ y 1 = 2 ^ d * y 0 % 3) ∧
      ∃ (R : ℕ → ℕ → Prop) (u d : RingAt n), IsUnit u ∧
        Expands (shift ((p.shift : ℝ) / 512)) (range (2 ^ p.width)) R ∧
        Encodes p.width (p.copies (fun j => masks n p.steps (p.duration j) i z (y j))).sum R u d

variable {s : Data}

theorem NormalBounds.ordered (h : NormalBounds s) (i : ℕ) (hi : i < s.points) :
    s.lo i ≤ s.hi i := by
  have hp := pow_pos (cdf_pos (6 - (i : ℝ) / 512)) 65536
  apply (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
  exact (mul_le_mul_iff_right₀ hp).mp ((h i hi).1.trans (h i hi).2)

theorem Angular.jointMasks (h : Angular s) (mesh : NormalBounds s) : JointMasks s := by
  intro a ha p n hn hw i hi z hz
  obtain ⟨y, hy, ht, R, u, d, hu, hr, he⟩ := h a ha n hn hw i hi z hz
  refine ⟨y, hy, ht, ?_⟩
  intro X j hj
  have hk : j - p.shift < s.points := (Nat.sub_le j p.shift).trans_lt hj
  exact cyclic_growth hw hr hu he (mesh j hj).1 (mesh _ hk).2 X

theorem Angular.localLaws (h : Angular s) (mesh : NormalBounds s)
    (hm : ∀ a, a < s.profiles → 0 < (s.profile a).mass) : LocalLaws s :=
  let masks := h.jointMasks mesh
  ⟨masks.out.outward hm, masks.inward.inward mesh.ordered hm, hm⟩

theorem laws_of_data {m profiles count lo hi turns base seed : ℕ}
    (h : Angular (unpackData m profiles count lo hi))
    (mesh : NormalBounds (unpackData m profiles count lo hi))
    (G : Finset ℕ) {q : ℕ} (hq : 600 ≤ q) :
    Laws ⟨unpackData m profiles count lo hi, turns, base, seed⟩ G q :=
  (h.localLaws mesh (fun a _ => unpack_mass m profiles count lo hi a)).laws G hq

end CollatzLocal.Narrow.LiftReplay
end

/-!
# Integer witnesses for a whole family of ternary precisions

A row of duration L contributes an integer shift t. At a common duration
D its contribution is scaled by 2^(D-L). Once a binary displacement is
represented by the sum of these integers, reduction modulo every eligible
power of three follows from the same witnesses.
-/

@[expose] public section
namespace CollatzLocal.Narrow.LiftReplay

open Finset CollatzPosDens.Level.FixedTime Gauss
open scoped Pointwise

def IntegralShift (r L x y : ℕ) (t : ℤ) : Prop :=
  ∃ w : BWord, w.length = L ∧ ones w = r ∧
    (Fold.numerator w : ℤ) + 3 ^ r * y + 3 ^ (r+1) * t = 2 ^ L * x

variable {n r L i z y D : ℕ} {t : ℤ}

theorem IntegralShift.mem (h : IntegralShift r L (i + 3 * z) y t) (hn : 0 < n)
    {g : RingAt n} (hg : (2 : RingAt n) ^ L * g = t) : g ∈ masks n r L i z y := by
  classical
  obtain ⟨w, hw, hr, hc⟩ := h
  refine mem_filter.mpr ⟨mem_univ _, w, hw, hr, ?_⟩
  have hm : (unscale n L g : ℤ) ≡ t [ZMOD ((3 ^ (n - 1) : ℕ) : ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    rw [Int.cast_natCast]
    change ((unscale n L g : ℕ) : RingAt n) = (t : RingAt n)
    rw [unscale, ZMod.natCast_zmod_val]
    exact hg
  have hf := (hm.mul_left' (c := (3 : ℤ) ^ (r + 1))).add_left
    ((Fold.numerator w : ℤ) + 3 ^ r * y)
  rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add, show r+1+(n-1) = n+r by omega, hc] at hf
  rw [address, mul_zero, add_zero]
  apply Int.natCast_modEq_iff.mp
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hf ⊢
  convert hf using 1
  ring

/-- The list stores the index of the duration used in each summand. -/
inductive Writes (r i z D : ℕ) (cost digit : ℕ → ℕ) : List ℕ → ℤ → Prop
  | nil : Writes r i z D cost digit [] 0
  | cons {j : ℕ} {slots : List ℕ} {v t : ℤ} (hj : cost j ≤ D)
      (hv : IntegralShift r (cost j) (i + 3 * z) (digit j) v)
      (ht : Writes r i z D cost digit slots t) :
      Writes r i z D cost digit (j :: slots) (2 ^ (D - cost j) * v + t)

variable {cost digit : ℕ → ℕ} {slots slots' : List ℕ} {t' : ℤ}

theorem Writes.append (h : Writes r i z D cost digit slots t)
    (h' : Writes r i z D cost digit slots' t') :
    Writes r i z D cost digit (slots ++ slots') (t + t') := by
  induction h with
  | nil => simpa using h'
  | cons hj hv _ ih =>
    rw [List.cons_append, add_assoc]
    exact .cons hj hv ih

theorem Writes.mem (h : Writes r i z D cost digit slots t) (hn : 0 < n)
    (b : RingAt n) (hb : (2 : RingAt n) ^ D * b = 1) :
    b * t ∈ (slots.map (fun j => masks n r (cost j) i z (digit j))).sum := by
  induction h with
  | nil => simp
  | @cons j ls v a hj hv _ ih =>
    rw [List.map_cons, List.sum_cons, Int.cast_add, mul_add]
    refine add_mem_add (hv.mem hn ?_) ih
    rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    calc
      _ = ((2 : RingAt n) ^ cost j * 2 ^ (D - cost j)) * b * v := by ring
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le hj, hb, one_mul]

/-- A single binary relation at a given address. No ternary precision
appears here. The offset c and exponent E are common to every displacement. -/
def IntegerAngular (s : Data) : Prop :=
  ∀ a, a < s.profiles →
    let p := s.profile a
    ∀ i, (i = 1 ∨ i = 2) → ∀ z < 3 ^ p.steps,
    ∃ y : ℕ → ℕ, (∀ j, y j = 1 ∨ y j = 2) ∧
      (p.mult 2 + p.mult 3 + p.mult 4 = 0 →
        ∃ d, p.duration 1 = p.duration 0 + d ∧ y 1 = 2 ^ d * y 0 % 3) ∧
      ∃ (R : ℕ → ℕ → Prop) (D E : ℕ) (c : ℤ),
        Expands (shift ((p.shift : ℝ) / 512)) (range (2 ^ p.width)) R ∧
        ∀ X < 2 ^ p.width, ∀ Y < 2 ^ p.width, R X Y →
          Writes p.steps i z D p.duration y (p.copies id) (c + 2 ^ E * ((Y : ℤ) - X))

theorem IntegerAngular.angular {s : Data} (h : IntegerAngular s) : Angular s := by
  intro a ha p n hn _ i hi z hz
  obtain ⟨y, hy, hpad, R, D, E, c, hr, hw⟩ := h a ha i hi z hz
  let b := ((2 : RingAt n) ^ D)⁻¹
  have hb : (2 : RingAt n) ^ D * b = 1 := ZMod.mul_inv_of_unit _ (two_unit n D)
  have hb' : IsUnit b := ⟨⟨b, 2 ^ D, (mul_comm _ _).trans hb, hb⟩, rfl⟩
  refine ⟨y, hy, hpad, R, b * 2 ^ E, b * c, hb'.mul (two_unit n E), hr, ?_⟩
  intro X hX Y hY hxy
  have ht := (hw X hX Y hY hxy).mem (by omega : 0 < n) b hb
  rw [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    Int.cast_sub, Int.cast_natCast, Int.cast_natCast, mul_add, ← mul_assoc] at ht
  simpa only [Profile.copies, List.map_append, List.map_replicate, id_eq] using ht

/-- The entire mixed part, leaving the recorded arithmetic, the two analytic
receiver inputs, the binary expansion witnesses and the normal mesh explicit. -/
theorem Audited.from_integer {m profiles points lo hi turns base seed k₀ K B D C x : ℕ}
    {G F : Finset ℕ}
    (audit : Audited ⟨unpackData m profiles points lo hi, turns, base, seed⟩ k₀ K B D)
    (h0 : Deficit G 600 (36 + 13 * k₀) C x) (hc : C ≤ base + 187 * k₀)
    (hx : seed ≤ x) (loss : LiftLoss G F 600 1800 512)
    (words : IntegerAngular (unpackData m profiles points lo hi))
    (mesh : NormalBounds (unpackData m profiles points lo hi)) :
    Deficit F 2400 (36 + 13 * K) (base + 187 * K + 107 * B) D :=
  audit.endpoint h0 hc hx loss (laws_of_data words.angular mesh G (by decide))
    (laws_of_data words.angular mesh F (by decide))

end CollatzLocal.Narrow.LiftReplay
end

/-!
# Allocation-dependent carries

An allocation can change the reference numerator. One shift modulo the
ternary period suffices for all moves made under that allocation. The
enlarged output interval permits all those shifts simultaneously.
-/

@[expose] public section
namespace CollatzLocal.Narrow.LiftReplay

open Finset Gauss
open scoped Pointwise

variable {s : Data} {p : Profile} {n i z D E : ℕ} {y : ℕ → ℕ}

/-- Each allocation uses its own constant, independent of the input and output
binary addresses. Its residue modulo the period is selected before the test set. -/
theorem Writes.wide {R : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℤ}
    (hn : 0 < n) (hr : Allocated p.width p.shift R)
    (hw : ∀ j X, X < 2 ^ p.width → ∀ Y < 2 ^ p.width, R j X Y →
          Writes p.steps i z D p.duration y (p.copies id)
            (c j + 2 ^ E * ((Y : ℤ) - X))) :
    ∃ u : RingAt n, IsUnit u ∧
      Wide p.width (p.copies (fun j => masks n p.steps (p.duration j) i z (y j))).sum
        u p.shift := by
  let b := ((2 : RingAt n) ^ D)⁻¹
  have hb : (2 : RingAt n) ^ D * b = 1 := ZMod.mul_inv_of_unit _ (two_unit n D)
  have hb' : IsUnit b := ⟨⟨b, 2 ^ D, (mul_comm _ _).trans hb, hb⟩, rfl⟩
  let u : RingAt n := b * 2 ^ E
  have hu : IsUnit u := hb'.mul (two_unit n E)
  have hsurj : Function.Surjective (fun t => u * t) :=
    (IsUnit.isUnit_iff_mulLeft_bijective.mp hu).2
  choose v hv using fun j => hsurj (b * c j)
  let d (j : ℕ) := (v j).val
  have hval (j : ℕ) : u * (d j : RingAt n) = b * c j := by
    unfold d
    rw [ZMod.natCast_zmod_val]
    exact hv j
  refine ⟨u, hu, ?_⟩
  intro U hU V hV hmove
  apply hr (Route.P n) d (fun j => ZMod.val_lt _) U hU V hV
  intro j X hX Y hY hxy
  have he := ((hw j X (mem_range.mp (hU hX)) Y hY hxy).mem hn b hb)
  apply hmove X hX (Y + d j) (Nat.add_lt_add hY (ZMod.val_lt _))
  rw [Nat.cast_add, show u * (Y + (d j : RingAt n) - X) =
      b * ((↑(c j + 2 ^ E * ((Y : ℤ) - X))) : RingAt n) by
    simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
      Int.cast_sub, Int.cast_natCast, mul_add, ← hval j]
    unfold u
    ring]
  simpa only [Profile.copies, List.map_append, List.map_replicate, id_eq] using he

def AllocationData (s : Data) : Prop :=
  ∀ a, a < s.profiles →
    let p := s.profile a
    ∀ i, (i = 1 ∨ i = 2) → ∀ z < 3 ^ p.steps,
    ∃ y : ℕ → ℕ, (∀ j, y j = 1 ∨ y j = 2) ∧
      (p.mult 2 + p.mult 3 + p.mult 4 = 0 →
        ∃ d, p.duration 1 = p.duration 0 + d ∧ y 1 = 2 ^ d * y 0 % 3) ∧
      ∃ (R : ℕ → ℕ → ℕ → Prop) (D E : ℕ) (c : ℕ → ℤ),
        Allocated p.width p.shift R ∧
        ∀ j X, X < 2 ^ p.width → ∀ Y < 2 ^ p.width, R j X Y →
          Writes p.steps i z D p.duration y (p.copies id) (c j + 2 ^ E * ((Y : ℤ) - X))

theorem AllocationData.jointMasks (h : AllocationData s) (mesh : NormalBounds s) :
    JointMasks s := by
  intro a ha p n hn hwidth i hi z hz
  obtain ⟨y', hy, hpad, R, D, E, c, hr, hw⟩ := h a ha i hi z hz
  obtain ⟨u, hu, hwide⟩ := Writes.wide (p := p) (by omega : 0 < n) hr hw
  refine ⟨y', hy, hpad, ?_⟩
  intro X j hj
  have hk : j - p.shift < s.points := (Nat.sub_le j p.shift).trans_lt hj
  exact cyclic_growth_wide hwidth hu hwide (mesh j hj).1 (mesh _ hk).2 X

theorem AllocationData.localLaws (h : AllocationData s) (mesh : NormalBounds s)
    (hm : ∀ a, a < s.profiles → 0 < (s.profile a).mass) : LocalLaws s :=
  let masks := h.jointMasks mesh
  ⟨masks.out.outward hm, masks.inward.inward mesh.ordered hm, hm⟩

theorem Audited.from_allocated {m profiles points lo hi turns base seed k₀ K B t C x : ℕ}
    {G F : Finset ℕ}
    (audit : Audited ⟨unpackData m profiles points lo hi, turns, base, seed⟩ k₀ K B t)
    (h0 : Deficit G 600 (36 + 13 * k₀) C x) (hc : C ≤ base + 187 * k₀)
    (hx : seed ≤ x) (loss : LiftLoss G F 600 1800 512)
    (words : AllocationData (unpackData m profiles points lo hi))
    (mesh : NormalBounds (unpackData m profiles points lo hi)) :
    Deficit F 2400 (36 + 13 * K) (base + 187 * K + 107 * B) t := by
  have h := words.localLaws mesh (fun a _ => unpack_mass m profiles points lo hi a)
  exact audit.endpoint h0 hc hx loss (h.laws G (by decide)) (h.laws F (by decide))

end CollatzLocal.Narrow.LiftReplay
end

/-! The 15,325 quantile bounds used by the 101-odd-step entry. -/

@[expose] public section
namespace CollatzLocal.Narrow.LiftReplay.Late

theorem normal419 : NormalBounds chart419.data :=
  fun _ h => Gauss.Mesh.normal_table h

theorem law419 (words : AllocationData chart419.data) (G : Finset ℕ)
    {q : ℕ} (hq : 600 ≤ q) : Laws chart419 G q := by
  apply LocalLaws.laws _ _ hq
  exact words.localLaws normal419 (fun a _ => unpack_mass 978 packedProfiles 15325
    packedLower packedUpper a)

end CollatzLocal.Narrow.LiftReplay.Late
end
