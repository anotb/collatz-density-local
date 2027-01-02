module
public import FanTideMask
public import FanCharge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Twelfth-root likelihood prices

Pulse/Root/generate.py rounds each conditional forward likelihood root
upward on the five low trits of the child. The check clears both
denominators. A second upward rounding gives coefficients on six trits
of the parent for the positive potential test.
-/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 150000

def rootRawSkip : ℕ := 0xe23227b40bdf6f777c360000000000e0287cacc3e2026a50220000000000e1af1dccd2e0906c66b70000000000e21126069fe1b90e5b6b0000000000e1601a230ce12b08d5370000000000e09f3588dbe167fceac00000000000e18b801343e05ead4d530000000000e1864e3b39e20fa8aca40000000000e1a5ee07a2e1094be2270000000000e146043b0ddfe1464dda0000000000e15091afc8e0be96aca90000000000e17f8cf057e150aac4080000000000e254b9542be1dc27a7650000000000e164394858e2d58e20340000000000e1006bebc1e1b05a52fc0000000000e13f46d68be1b1b80b460000000000e1844cb969e1b346aa520000000000e0faf58a99e1d30c2b760000000000e23c4ad036e1d9a73bb40000000000e01c52324fe197ee82800000000000e217244212e14579077b0000000000e1a5da3da5e11e874e5c0000000000e1aa1e19f7e29ff8eb700000000000e17627ea5fe192291d4d0000000000e11142fd48e110c69fa40000000000e239742220e1590520ae0000000000e14a16ccd9e16d7a6d9d0000000000e2d38ee60ce11d654f780000000000e01fb22de4e1ab0970b90000000000e18f7f3cb9e139cf9a450000000000e217bee8c3e215aea3220000000000e1be39db5ae1a07472550000000000e09bc138f9e1503f914e0000000000e2175f62b1e18d4b7c240000000000e1025ce726e155009f260000000000e1a7a8e2e5e137613b2f0000000000e1a2e209b0e08d6ec0820000000000e114d5cd8ae0848f6d680000000000e12ee9cda9e0c04e6ea10000000000e1e2e199ede0ba9c14770000000000e15f43cd26e1f01783ab0000000000e152ca88dbe1dd4c69a50000000000e0c0feaad5e124dda0e60000000000e1a629cfaee0d6a738500000000000e1284ff412e1d0991fec0000000000e2b01f5bede227b4d24c0000000000e1053fdbebe23eff19c60000000000e1ade21040e0c7c0d4a50000000000e1b1c09045e0e85953040000000000e1adbdc0afe1f9b670470000000000e142b9b5b9e229ed32320000000000e1d2122722e10af500260000000000e15c6c3d6fe01c4ca2ba0000000000e0ec20a7e3e1edeb02fc0000000000e1291465eddf601e2fe50000000000e13198158be20be4150b0000000000e15411974be08b0f1d3e0000000000e1d551b38ae0f77fd9460000000000e1a118a730e1b41021ce0000000000e10f95855be0ed4e29070000000000e151d5f6fde0561c6ff50000000000e1c8a7c45fe1666425050000000000e18dac7252e14c60c8eb0000000000e19553055ae14732ff410000000000e090ea65b8e0d280a26c0000000000e16faf0534e1022dbb860000000000e16bf7cfe9e07b9a2e6f0000000000e21c9a373be04b8dc6d30000000000e13828b1b4e159eeffcb0000000000e0b472e4c9e186d8c6640000000000e0f2ba8890e076cc4d620000000000e11a00c9ace1ae080d370000000000e1c965fadbe1251ed71b0000000000e088d6fc06e0deb037ee0000000000e1bede7936e11d685edc0000000000e1839ce693dff3cff0cc0000000000e1767ed60fe14ae4b4670000000000e118996943e1ab323e2a0000000000e19ef071cfe0b6d36dbf0000000000e1820f64aee10831aacc0000000000e0e9bd221ce16a22b2d90000000000
def rootRawMark : ℕ := 0xd232c73cf3d7423471ed0000000000d61dff0b3ad29c21361f0000000000d34c87b217d56d18cf080000000000d27bf59048d337f49c2f0000000000d3ebc3b65cd4529a970e0000000000d5531e5977d3dc352ed00000000000d3953db673d5c2fd751c0000000000d39fb758cdd27f39c4d30000000000d35f6f66efd4925ca25f0000000000d41eb6a25fd691bc0e190000000000d40a32501cd51b4870820000000000d3ad4a0266d40a0166920000000000d1e46f9fd7d2ee49d53a0000000000d3e3a47f73d0aff4b0c80000000000d4a2ee2dbbd349fa40020000000000d42bc05952d34727b32d0000000000d3a3c09a26d343ef61430000000000d4ad163907d3018ea7f50000000000d21bfcd950d2f39794bd0000000000d63212bd0ad37c0a36d80000000000d26ec957aad41fc466ba0000000000d35f9802dfd46a61ac980000000000d356d48b1ad1338f2dd10000000000d3c0132a32d387c33aa90000000000d4836b860ad4845551020000000000d2226276fdd3f9ac8e880000000000d416cf735ad3d1557c360000000000d0b4f3072fd46c86e2d30000000000d62c8437aed354f039860000000000d38d28cd32d4364987330000000000d26d74b443d271ffbee90000000000d32d3457dfd36aa6e42a0000000000d55934e2b6d40ad273a20000000000d26e471f5dd3919d5dc90000000000d49f502f7bd4018a02e00000000000d35be21d57d43af678130000000000d365ae95ded572538d880000000000d47cb1c9aad581ca392d0000000000d44b31b7a8d51832ca680000000000d2dffca4e6d5226a98920000000000d3ed697406d2c3b918e70000000000d405dc2fc8d2ebdc74460000000000d516f61fc3d45e5a9e190000000000d35ef4b673d4efcd67b60000000000d457cb4e6fd306b892a20000000000d10c681e68d24a1cfec80000000000d499ed731fd215e1ebb10000000000d34f130655d50acadfca0000000000d347161723d4cf7472d10000000000d34f5de601d2aefdd12d0000000000d42516199ed2452b073a0000000000d3039df96fd48f40996a0000000000d3f2ff800bd6321be2d80000000000d4c88181a4d2c863d8cd0000000000d45654f685d7593f7c0e0000000000d446103a4ed2877954950000000000d4035d450ad57678774a0000000000d2fcc2e4f5d4b380dc200000000000d36956f782d3424e76790000000000d486929936d4c65642990000000000d407b9a673d5d18ccfe60000000000d317697a70d3df5d15740000000000d390d94de7d4125c30600000000000d381575eafd41c6b96cb0000000000d56c3c4b7ed4f757f5ac0000000000d3ccf4b966d49fa81e670000000000d3d4541aa0d59153dbe30000000000d262bd5fcdd5e367624b0000000000d439770c01d3f7e20dee0000000000d52d6e4dd6d39ea05ced0000000000d4bc54b148d599a12c7f0000000000d472f19d62d34ec4af750000000000d315daa718d45dde9d8c0000000000d57a572a13d4e1276a400000000000d32bdd67e2d46c8117ab0000000000d3a52219ded67403d1220000000000d3bf65d308d4153f4ee40000000000d47598686cd3549c3a230000000000d36dc02024d5292f7ea40000000000d3a840c453d4946cabb50000000000d4cce68c53d3d7f562c20000000000

def rootEntry (y : ℕ) (e : Bool) : ℕ :=
  ((if e then rootRawMark else rootRawSkip) >>> (40*(y%243))) % 1099511627776

private theorem powers : ∀ i : Fin 243,
    (maskWN i - maskHN i) * 1000000000000^12 ≤ rootEntry i false ^ 12 * maskWN i ∧
    maskHN i * 1000000000000^12 ≤ rootEntry i true ^ 12 * maskWN i := by
  decide +kernel

theorem rootEntry_mod (y : ℕ) (e : Bool) : rootEntry (y%243) e = rootEntry y e := by
  rw [rootEntry,rootEntry,Nat.mod_mod]

theorem root_power (y : ℕ) (e : Bool) :
    (if e then maskHN y else maskWN y - maskHN y) * 1000000000000^12 ≤
      rootEntry y e ^ 12 * maskWN y := by
  have h := powers ⟨y%243, Nat.mod_lt _ (by decide)⟩
  simp only [maskWN_mod,maskHN_mod243,rootEntry_mod] at h
  cases e
  · exact h.1
  · exact h.2

def maskRoot : Kernel := fun x e => (rootEntry (move x e) e : ℝ) / 1000000000000

theorem maskRoot_nn (x : ℕ) (e : Bool) : 0 ≤ maskRoot x e := by
  unfold maskRoot
  positivity

theorem maskRootBound : RootBound maskP maskRoot 12 where
  nn x e _ _ := maskRoot_nn x e
  cover x e hx he := by
    let y := move x e
    have hw : 0 < maskW y := maskW_pos _ (next_unit hx he)
    have hcast : (if e then maskH y else maskW y - maskH y) =
        ((if e then maskHN y else maskWN y - maskHN y : ℕ) : ℝ) := by
      cases e <;> simp only [maskH,maskW,Bool.false_eq_true,↓reduceIte,
        Nat.cast_sub (maskHN_le y)]
    change (if e then maskH y else maskW y - maskH y) / maskW y ≤
      ((rootEntry y e : ℝ) / 1000000000000)^12
    rw [hcast, div_pow, div_le_div_iff₀ hw (by positivity)]
    unfold maskW
    exact_mod_cast root_power y e


def rootCoeff (x : ℕ) (e : Bool) : ℕ :=
  let d := 1000 * maskWN x
  (maskWeight x e * rootEntry (move x e) e + d - 1) / d

theorem rootCoeff_mod (x : ℕ) (e : Bool) (hx : x%3 ≠ 0) :
    rootCoeff (x%729) e = rootCoeff x e := by
  have hw : maskWN (x%729) = maskWN x := by
    rw [← maskWN_mod (x%729), Nat.mod_mod_of_dvd _ (by decide : 243 ∣ 729), maskWN_mod]
  have hm : maskWeight (x%729) e = maskWeight x e := by
    rw [← maskWeight_mod (x%729), Nat.mod_mod_of_dvd _ (by decide : 243 ∣ 729), maskWeight_mod]
  have he : rootEntry (move (x%729) e) e = rootEntry (move x e) e := by
    rw [← rootEntry_mod (move (x%729) e),mask_move_mod729 x e hx,rootEntry_mod]
  simp only [rootCoeff,hw,hm,he]

private theorem rounded {a d : ℕ} (hd : 0 < d) : a ≤ ((a+d-1)/d) * d := by
  have h := Nat.mod_add_div (a+d-1) d
  have hr := Nat.mod_lt (a+d-1) hd
  rw [Nat.mul_comm]
  omega

theorem rootCoeff_le (x : ℕ) (e : Bool) (hx : x%3 ≠ 0) :
    maskLaw x e * maskRoot x e ≤ (rootCoeff (x%729) e : ℝ) / 1000000000 := by
  have hp : 0 < maskWN x := lt_of_lt_of_le (by decide) (maskWN_lower x hx)
  have hh : maskWeight x e * rootEntry (move x e) e ≤ rootCoeff x e * (1000*maskWN x) :=
    rounded (Nat.mul_pos (by decide) hp)
  have hc : (maskWeight x e : ℝ) * rootEntry (move x e) e ≤ (rootCoeff x e : ℝ) * (1000 * maskW x) := by
    unfold maskW
    exact_mod_cast hh
  rw [rootCoeff_mod x e hx,maskLaw_eq x e hx,maskRoot,div_mul_div_comm,
    div_le_div_iff₀ (mul_pos (maskW_pos x hx) (by norm_num)) (by norm_num)]
  linarith only [hc]

#print axioms root_power
#print axioms maskRootBound
#print axioms rootCoeff_le
end CollatzLocal.TritCube.Path.Fan.Tide
end
end
