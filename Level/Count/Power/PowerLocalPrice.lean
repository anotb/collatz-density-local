module

public import Level.Count.Power.PowerSeedLaw

/-!
# Normalizing the short unmarked cuts

Cuts of length at most 24 use one price row at each of depths 17 to 29.
A single upper row suffices for all depths from 30 through 190.
All ratios are checked against the exact mixed profile.
-/

@[expose] public section
namespace CollatzLocal.Narrow.PowerLocal
open Five

def K : ℕ := 1000000

def M : ℕ := 100000000

structure Fraction where
  n : ℕ
  d : ℕ

def Fraction.larger (a b : Fraction) : Fraction :=
  if a.n * b.d ≤ b.n * a.d then b else a

def ramp (a b k s : ℕ) : Fraction := ⟨earlyNum a b k s,earlyDen k s⟩

def profile (s : ℕ) : Fraction :=
  Fraction.larger ⟨unmarkedNum s,unmarkedDen s⟩
    ((ramp 10840 10450 122 s).larger
      ((ramp 10815 10400 145 s).larger (ramp 10790 10320 190 s)))

def key (s : ℕ) : ℕ := min s 30 - 17

set_option linter.style.longLine false in
def codes : ℕ → ℕ
  | 0 => 0x47bbf4947bbf4947bbf4947bbf4947bbf4947bbf4947bbf4947bbf49296abee1b1c4531218aee0cb2d54094623506e4eaa057151e045e40e0371fe002bef42024aa2101e5e220194f96015f44b012b1660108a6100f4241
  | 1 => 0x4dc28704dc28704dc28704dc28704dc28704dc28704dc28702ce56051d6340d139dd410dc3e730a0d90c07792b605e65be04bc2fd03bc14502fa007027be90020eb2901b6fdf017cc66014435f011ee110108a6100f4241
  | 2 => 0x544aad0544aad0544aad0544aad0544aad0544aad030aad1e1fdb34d1543a970eebe930ae5beb0819e0306653aa052202a040c63e033a02802b153a023af0b01dbde1019cc29015f71c0136fa1011ee110108a6100f4241
  | 3 => 0x5b5f48d5b5f48d5b5f48d5b5f48d5b5f48d34c15c522883e6170cee0102cc890bd015608c814d06eec1905906320463726037f65002eb3ae026ae620203d7101bf6e9017cf7301511950136fa1011ee110108a6100f4241
  | 4 => 0x630c270630c270630c270630c270392fcf9256ed2f18fc9b911889bf0cce1b40984eb90783d5f060809204c1d1003ca9b90329ff5029ee2f022f2bb01e5042019cf78016d6a501511950136fa1011ee110108a6100f4241
  | 5 => 0x6b5e11b6b5e11b6b5e11b3dfd8e12893c801b15ec31301a700de177a0a519f108257010689bc105281cf041c238036e09802d73db025e242020dc1f01bfa7f018c1c3016d6a501511950136fa1011ee110108a6100f4241
  | 6 => 0x7462e627462e6243329902bfc5ae1d5c5f4149a5df0f0bf560b2f84808d49d50716541059700a047484b03b7cad031454502910e90239ebd01e542501ad622018c1c3016d6a501511950136fa1011ee110108a6100f4241
  | 7 => 0x7e29aba48d79da2fae3991fd3bf5165569f104f85f0c200d9099281907aebb6060f34e04d45270407be203568c802c83ff0269cb6020e05501d173901ad622018c1c3016d6a501511950136fa1011ee110108a6100f4241
  | 8 => 0x4ef603f33af8c322802881835ad411ae4460d24cb20a605940853f000691821053c2c4045e68c039e54c0304142029db07023a34e01f88ca01d173901ad622018c1c3016d6a501511950136fa1011ee110108a6100f4241
  | 9 => 0x3806ff625660f41a3e481132a7930e3f6fa0b3f7b60907053071ec1305acbf604bc5b003ec2490344eef02d5f17026a1aa0222ee801f88ca01d173901ad622018c1c3016d6a501511950136fa1011ee110108a6100f4241
  | 10 => 0x288a47d1c729e014c69e00f71d220c315bc09c925507b7ddb0626c74052231804407da038b3c50312ec2029e0650250dfb0222ee801f88ca01d173901ad622018c1c3016d6a501511950136fa1011ee110108a6100f4241
  | 11 => 0x1ed65b6168561910bdf110d378d70a9b940085dd6b06ab0f4059095e049bec903d7718035506102d64e80282acd0250dfb0222ee801f88ca01d173901ad622018c1c3016d6a501511950136fa1011ee110108a6100f4241
  | 12 => 0x1869ac51225f5f0e53c560b7fafd0911c0d073a73e060840304ff09a042a0d8039cad8031351002b8a8f0282acd0250dfb0222ee801f88ca01d173901ad622018c1c3016d6a501511950136fa1011ee110108a6100f4241
  | 13 => 0x13ac38b0f87dd20c76f4d09d4c7d07d5e400689f7c056a7a1048399e03ea59c035573702f32de02b8a8f0282acd0250dfb0222ee801f88ca01d173901ad622018c1c3016d6a501511950136fa1011ee110108a6100f4241
  | _ => 0

def weights (i j : ℕ) : ℕ := (codes i >>> (28 * j)) % 2 ^ 28

def caps : ℕ → ℕ
  | 0 => 0x34834834834834834834834834834834834834f370
  | 1 => 0x1f41f41f41f41f41f41f41f41f41f61fc20e22d256
  | 2 => 0x26c26c26c26c26c26c26c26c26c26e2762882ae2e3
  | 3 => 0x1cc1cb1cb1cb1cb1cb1cb1cb1ce1d81ee21023c274
  | 4 => 0x19019019019019019019019119419c1b01cc1f0220
  | 5 => 0x16816816816816816816916a16e17718b1a41c81f6
  | 6 => 0x16816816816816816816916c1741811951b21d7209
  | 7 => 0x16816816816816816916a16f17a1891a01bf1e921f
  | 8 => 0x16816816816816916a16e1771841961b01d320123f
  | 9 => 0x16816816816816916a16f17818819f1be1e621c261
  | 10 => 0x16816516516516616716d17718a1a21c51f423027c
  | 11 => 0x1c21c11c11c11c21c41cb1d91ef20d23626d2b430f
  | 12 => 0x1c21bf1c01c01c31ca1d71ea20522a25b29c2f035b
  | 13 => 0x1c21c21c21c41c81cf1dd1f321023826e2b430f383
  | 14 => 0x1c21c31c31c51cb1d61e720122225028d2db3403c3
  | 15 => 0x1c21c11c31c61ce1dc1f120e2352682ad30537640f
  | 16 => 0x1c21bc1be1c31cd1dc1f42122422842da34a3e24b8
  | 17 => 0x1c21bf1c21c91d71ed21023d27a2c93303bb47c592
  | 18 => 0x1c21c21c91da1f221123b2732bc31c39a4485416a3
  | 19 => 0x1c21c91d71ea2052292582962e73523df4a35bb752
  | 20 => 0x1c21c91d81ee20b2322652a930137541850f66d845
  | 21 => 0x1c21cc1dc1f52142422832d934b3e84c56007ad9d7
  | 22 => 0x1c21d21ec20f23c2782c732f3be48459e724927b8f
  | _ => 0

def limit (u i : ℕ) : ℕ := (caps u >>> (12 * i)) % 4096

def target (u : ℕ) : ℕ :=
  if u = 0 then 840 else if u = 1 then 500 else if u = 2 then 620
  else if u = 3 then 460 else if u = 4 then 400 else if u ≤ 10 then 360 else 450

def priceTest (s j : ℕ) : Bool :=
  decide ((profile (s - j)).d * (K * (profile s).n) ≤
    weights (key s) j * (profile s).d * (profile (s - j)).n)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
-- One comparison per pair of a relevant conductor and a count.
private theorem prices :
    Swap.checkRange (fun s => Swap.checkRange (priceTest s) 0 25) 17 174 = true := by
  decide +kernel

theorem limit_large {u : ℕ} (hu : u ≤ 22) : limit u 13 = target u :=
  (show ∀ u ≤ 22, limit u 13 = target u by decide +kernel) _ hu

noncomputable section

def C (s : ℕ) : ℝ := 1 / mixedWeight s

def delta (s u : ℕ) : ℝ := (limit u (key s) : ℝ) / 1000

theorem delta_large {u s : ℕ} (hu : u ≤ 22) (hs : 30 ≤ s) :
    delta s u = (target u : ℝ) / 1000 := by
  rw [delta,key,min_eq_right hs,show 30 - 17 = 13 by decide,limit_large hu]

theorem C_pos (s : ℕ) : 0 < C s := one_div_pos.mpr (mixedWeight_pos s)

theorem C_zero : C 0 = 1 := by
  rw [C,Seed.seed_eq (by decide : 0 ≤ 16)]
  norm_num [localSeed]

theorem arc_eq (s j : ℕ) : arcPrice C 1 s j = C (s - j) := by
  rw [arcPrice]
  split
  · rfl
  next h => rw [Nat.sub_eq_zero_of_le (by omega : s ≤ j),C_zero,one_pow]

def Fraction.val (a : Fraction) : ℝ := (a.n : ℝ) / a.d

theorem Fraction.larger_spec {a b : Fraction} (ha : 0 < a.d) (hb : 0 < b.d) :
    0 < (a.larger b).d ∧ (a.larger b).val = max a.val b.val := by
  have hh : a.val ≤ b.val ↔ a.n * b.d ≤ b.n * a.d := by
    rw [Fraction.val,Fraction.val,div_le_div_iff₀ (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb)]
    norm_cast
  rw [Fraction.larger]
  split
  next h => exact ⟨hb,(max_eq_right (hh.mpr h)).symm⟩
  next h => exact ⟨ha,(max_eq_left (le_of_not_ge (mt hh.mp h))).symm⟩

theorem profile_spec {s : ℕ} (hs : s ≤ 190) :
    0 < (profile s).d ∧ (profile s).val = mixedWeight s := by
  have h₁ : 0 < (ramp 10840 10450 122 s).d := by unfold ramp earlyDen; dsimp; positivity
  have h₂ : 0 < (ramp 10815 10400 145 s).d := by unfold ramp earlyDen; dsimp; positivity
  have h₃ : 0 < (ramp 10790 10320 190 s).d := by unfold ramp earlyDen; dsimp; positivity
  have h₄ := Fraction.larger_spec h₂ h₃
  have h₅ := Fraction.larger_spec h₁ h₄.1
  have h₆ := Fraction.larger_spec (a := ⟨unmarkedNum s,unmarkedDen s⟩)
    (unmarkedDen_pos _) h₅.1
  refine ⟨h₆.1,?_⟩
  rw [profile,h₆.2,h₅.2,h₄.2,mixedWeight,unmarkedWeight_early (by omega)]
  rfl

theorem profile_num {s : ℕ} (hs : s ≤ 190) : 0 < (profile s).n := by
  have h := mixedWeight_pos s
  rw [← (profile_spec hs).2,Fraction.val,lt_div_iff₀ (Nat.cast_pos.mpr (profile_spec hs).1),
    zero_mul] at h
  exact Nat.cast_pos.mp h

theorem C_eq {s : ℕ} (hs : s ≤ 190) : C s = ((profile s).d : ℝ) / (profile s).n := by
  rw [C,← (profile_spec hs).2,Fraction.val,one_div,inv_div]

theorem weight_bound {s j : ℕ} (hs : 17 ≤ s) (ht : s ≤ 190) (hj : j ≤ 24) :
    arcPrice C 1 s j ≤ (weights (key s) j : ℝ) / K * C s := by
  have row : Swap.checkRange (priceTest s) 0 25 = true :=
    Swap.checkRange_sound (f := fun k => Swap.checkRange (priceTest k) 0 25)
      (lo := 17) (r := 174) prices hs (by omega)
  have cell : priceTest s j = true :=
    Swap.checkRange_sound (f := priceTest s) (lo := 0) (r := 25) row (Nat.zero_le _) (by omega)
  have hh : (profile (s - j)).d * (K * (profile s).n) ≤
      weights (key s) j * (profile s).d * (profile (s - j)).n :=
    of_decide_eq_true cell
  have hsj : s - j ≤ 190 := by omega
  have hk : 0 < K := by decide
  rw [arc_eq,C_eq hsj,C_eq ht,div_mul_div_comm,
    div_le_div_iff₀ (Nat.cast_pos.mpr (profile_num hsj))
      (mul_pos (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr (profile_num ht)))]
  exact_mod_cast hh

end
end CollatzLocal.Narrow.PowerLocal
end
