module

public import Level.Count.Forecast.Forecast
public import Level.Count.Comparison.ErrorBase
public import Level.Count.Comparison.ActiveDefs

/-!
# Eight equal-width conductor bands per comparison

The same head barrier, count radius and primitive-depth bound work across
all eight bands. Each row includes an integer upper bound on the cost after
summing over the parent times. The last column accumulates the costs.
-/

@[expose] public section
namespace CollatzLocal.Narrow.ClockGrid

open Active

def width (j : ℕ) := (nextQ j - curQ j + 7) / 8
def head (n : ℕ) := (317 * n + 199) / 200
def times (j : ℕ) := lo j + hi j + 1

-- Exact packed columns. The first digit in each column has index 144.
set_option linter.style.longLine false in
def w (j : ℕ) := ForecastLedger.read 0xB79300000000B1DD00000000AD1000000000A7B900000000A387000000009E71000000009A2B00000000956B0000000091AE000000008D2700000000895900000000851E0000000081CA000000007DC2000000007A6000000000769B0000000073A500000000700F000000006D0B0000000069B100000000670D0000000063DC00000000612D000000005E30000000005BD70000000058FF00000000569C0000000053F30000000051DC000000004F54000000004D34000000004AD60000000048FA0000000046B90000000044D40000000042B9000000004111000000003F0F000000003D5F000000003B7F000000003A0600000000383C0000000036BC0000000035110000000033C00000000032290000000030D3000000002F57000000002E2B000000002CC1000000002B90000000002A3E0000000029330000000027F10000000026E10000000025B40000000024C60000000023A70000000022B60000000021A90000000020D6000000001FD6000000001EFF000000001E10000000001D54000000001C70000000001BB1000000001ADC000000001A3400000000196A0000000018BF00000000180200000000176D0000000016B80000000016200000000015770000000014F20000000014510000000013CA0000000013340000000012BD00000000122E0000000011B500000000112F0000000010C6000000001046000000000FDB000000000F64000000000F06000000000E94000000000E35000000000DCB000000000D77000000000D12000000000CBD000000000C5E000000000C13000000000BBA000000000B6E000000000B1A000000000AD7000000000A87000000000A430000000009F90000000009BD00000000097600000000093A0000000008F70000000008C2 (j - 144)
set_option linter.style.longLine false in
def r (j : ℕ) := ForecastLedger.read 0x88F3370000008DBE060000007A7FE7000000838DB30000006C9C0500000070695E00000061273F0000006855CE0000005623FC0000005928550000004D0ED000000052C16500000044537700000046B86B0000003D1FEE00000041A5340000003633760000003819FE000000307DB900000034140E0000002B00320000002C827400000026791D0000002951F6000000221E7D0000002351350000001E875800000020C9E40000001B13570000001C06F4000000183A690000001A05BE000000157D41000000163ECC000000133B2100000014A7E4000000110EF300000011A8C10000000F44650000001066200000000D8B2A0000000E056F0000000C1F680000000D059A0000000AC1560000000B229100000009A0C00000000A57B2000000088AF700000008D85000000007A5FD00000008376D00000006C9860000000707160000000613D300000006877E0000000564D50000000595DB00000004D49E0000000530A70000000449B10000000470C100000003D73900000004207A0000000368E800000003880C000000030E0600000003485C00000002B66900000002CF40000000026E3D000000029CB90000000228A3000000023C6700000001EF3100000002143200000001B7DE00000001C7A9000000018A3D00000001A7C1000000015E45000000016AE5000000013A0400000001519400000001171000000001212C00000000FA40000000010D1300000000DE7400000000E68D00000000C78B00000000D69900000000B16F00000000B7EE000000009F3600000000AB44000000008D9F0000000092D6000000007F1F0000000088C700000000711D00000000754F000000006594000000006D52000000005A6A000000005DCC00000000513A000000005773000000004855 (j - 144)
set_option linter.style.longLine false in
def g (j : ℕ) := ForecastLedger.read 0x349A000000002EC7000000004180000000003521000000005389000000004A4A00000000680400000000545E0000000084A70000000075F800000000A52B0000000085F800000000D2A100000000BB5000000001064200000000D4B7000000014E6C00000001296700000001A05E0000000151B80000000212EA00000001D8230000000294F900000002181B000000034AC300000002ED710000000419240000000352F000000005399B00000004A57A00000006810B00000005467C000000084ABB000000075F9D0000000A5213000000085EF00000000D28140000000BB2EC000000105F9A0000000D47A500000014DEF5000000128EC600000019F8AA0000001510650000002119A50000001D6E69000000292F4D0000002166E9000000347BBC0000002EAA2B000000414AC200000034F3DA0000005331E300000049F7D2000000677AC700000053EB0200000083D4380000007532A0000000A3F32E00000084F042000000D0D399000000B9A09000000103A1AD000000D2835E0000014AA39500000125E0810000019AFD3C0000014D33010000020B3B11000001D109F70000028A342E0000020F18B40000033BA2CC000002DF9144000004048B9400000341C0440000051CB5E60000048AE7B100000659E60300000525C7D3000008141F310000072D695A00000A083FC300000820E92100000CC1C68700000B545D7F00000FD5C12700000CD3BCA7000014209824000011DECCD0000018F93DA300001438E23E00001FB9B6EB00001C29024200002758432C00001FD75597000031F1DF5B00002C52CDD100003DE8FF0B000032167B3300004E8DCAD5000045AB6A7A00006145D0E500004EACEE3200007B5EF6CF00006D5B20AE000098B0248900007B6043B60000C17701F0 (j - 144)
set_option linter.style.longLine false in
def a (j : ℕ) := ForecastLedger.read 0x25923897CD002591A216DA00259118E4EA0025908ABE2500259011683800258F8AD40700258F10275900258E90C42400258E24100200258DAB181900258D3CD72800258CC9E8AC00258C67E38700258BFA2DBE00258B9637C100258B2D52E200258AD3F55100258A6EF2A100258A12F84D002589B160B00025895E638E002588FF0E4C002588A858420025884AB150002587FB4CE40025879DC58A00258748DB42002586EAADD50025869B36680025863A2940002585E247DD0025857D4314002585288EC5002584BC425B0025845A85EB002583E554D600258383C7DA00258300A1340025828AB39F002581F726080025817D3624002580D1616E00258037654C00257F6F865A00257ECB5D1200257DDB1DCF00257D0464DA00257BE5E60E00257AFBAA950025799B812C002578615B84002576B655410025755A48BE00257345B9200025716B435B00256EDEBEE100256CCBF99200256997050B002566BC4457002562C81E5C00255F91EC0000255A91FC000025561F5C3900254FEFED9F00254AEAA48C0025431273BF00253C18B0420025325F8FE100252A7C36C900251E22C4BC00251328182B002503D5CFC30024F768DAAC0024E3EEF6950024D038F2870024B5B5398E00249FD5BA7200247EE23D6C0024616AE9990024392805BF0024182F13360023E5AC67730023B8A14ECD00237A8204DF002347DE162F0022F97FF45E0022B3BFD3BB00225302DEC10022045F8438002189F8E22C00211D2900C6002085C4B17100200AEE9139001F4B1C5231001EA0B8D4BF001DB3430412001CF2DD6037001BC5E06808001ABAA720EC001945F0E678001818331CA200163FB0B6DA00149C84990A001253C1860700107A9BF679000D9550B788000B042389DD00076EFEECBA000489C0BDD1000000000000 (j - 144)

def pass (j : ℕ) : Bool :=
  decide (0 < curQ j ∧ curQ j ≤ nextQ j ∧ nextQ j ≤ curQ j + 8 * width j ∧
    1158 ≤ r j ∧ 18 * head (nextQ j) ≤ w j ^ 2 ∧
    400 * (r j + w j) + 317 * width j + 200 ≤ 83 * curQ j ∧
    376 * times j * 8 * 134 * 100000 * (2 * w j + 1) * 1000000000000 ^ 2 ≤
      1000 * g j ^ 2 * r j ^ 5 ∧
    1000 * 2 ^ 48 * (a j + 6 * g j + 22 * ForecastLedger.f j) +
      22 * 376 * times j * 32 * 1000000000000 ≤ 1000 * 2 ^ 48 * a (j + 1) ∧
    a (j + 1) ≤ 170000000000 ∧ ForecastLedger.u j ≤ ForecastLedger.u 144 + 1000000000)

def scan : ℕ → Bool
  | 0 => true
  | n + 1 => pass (n + 144) && scan n

private theorem pass_of_scan {n : ℕ} (h : scan n = true)
    (j : ℕ) (hl : 144 ≤ j) (hu : j < n + 144) : pass j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan, Bool.and_eq_true] at h
    rcases eq_or_ne j (n + 144) with rfl | hn
    · exact h.1
    · exact ih h.2 (by omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
-- The kernel checks all 109 timetable rows together.
theorem checked (j : ℕ) (hl : 144 ≤ j) (hu : j < 253) : pass j = true :=
  pass_of_scan (n := 109) (by decide +kernel) j hl hu

theorem start : a 144 = 0 := by decide +kernel

theorem local_band {j l u : ℕ} (hl : 144 ≤ j) (hu : j < 253)
    (h₀ : curQ j ≤ l) (h₁ : l ≤ u) (h₂ : u ≤ nextQ j) (h₃ : u ≤ l + width j) :
    1158 ≤ r j ∧ 18 * head u ≤ w j ^ 2 ∧ 0 < head u ∧ r j + head u / 2 + w j ≤ l + 1 := by
  have h := checked j hl hu
  rw [pass, decide_eq_true_eq] at h
  obtain ⟨hp, _, _, hr, hw, hg, _⟩ := h
  unfold head at *
  exact ⟨hr, by omega, by omega, by omega⟩

end CollatzLocal.Narrow.ClockGrid
end

/-!
# Clock costs in units of the mass at generation 144

We first use the scalar comparison to bound the raw mass of every later
parent family. The eight conductor bands share a single energy bound.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Active

namespace ClockGrid

noncomputable def energy (j : ℕ) : ℝ :=
  134 * 10 ^ 5 * (2 * (w j : ℝ) + 1) / (r j : ℝ) ^ 5

noncomputable def coeff (j : ℕ) : ℝ := (g j : ℝ) / 1000000000000

noncomputable def fixed (j : ℕ) : ℝ :=
  0.376 * (window j).card * (32 * (1 / 2 ^ 48)) + forecastF j

noncomputable def spent (j : ℕ) : ℝ := (a j : ℝ) / 1000000000000

theorem coeff_nonneg (j : ℕ) : 0 ≤ coeff j := by unfold coeff; positivity

theorem fixed_nonneg (j : ℕ) : 0 ≤ fixed j :=
  add_nonneg (by positivity) (forecastF_nonneg j)

variable {j : ℕ}

private theorem times_eq (hj : j < 253) : (window j).card = times j := card_window (by omega)

theorem coeff_ge (hl : 144 ≤ j) (hu : j < 253) :
    Real.sqrt (0.376 * (window j).card * (8 * energy j)) ≤ coeff j := by
  have h := checked j hl hu
  rw [pass, decide_eq_true_eq] at h
  obtain ⟨_, _, _, hr, _, _, he, _⟩ := h
  have hg : 376 * (times j : ℝ) * 8 * 134 * 100000 * (2 * w j + 1) *
      1000000000000 ^ 2 ≤ 1000 * (g j : ℝ) ^ 2 * (r j : ℝ) ^ 5 := by exact_mod_cast he
  have hp : 0 < (r j : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [times_eq hu]
  refine Real.sqrt_le_iff.mpr ⟨coeff_nonneg _, ?_⟩
  unfold energy coeff
  field_simp
  linarith only [hg]

theorem debit (hl : 144 ≤ j) (hu : j < 253) :
    spent j + 6 * coeff j + 22 * fixed j ≤ spent (j + 1) := by
  have h := checked j hl hu
  rw [pass, decide_eq_true_eq] at h
  obtain ⟨_, _, _, _, _, _, _, he, _⟩ := h
  have ha : 1000 * 2 ^ 48 * ((a j : ℝ) + 6 * g j + 22 * ForecastLedger.f j) +
      22 * 376 * times j * 32 * 1000000000000 ≤ 1000 * 2 ^ 48 * (a (j + 1) : ℝ) := by
    exact_mod_cast he
  unfold spent coeff fixed forecastF
  rw [times_eq hu]
  linarith only [ha]

theorem spent_le (hl : 144 ≤ j) (hu : j ≤ 253) : spent j ≤ 0.17 := by
  rcases hl.eq_or_lt with rfl | hl
  · norm_num [spent, start]
  have h := checked (j - 1) (by omega) (by omega)
  rw [pass, decide_eq_true_eq] at h
  obtain ⟨_, _, _, _, _, _, _, _, ha, _⟩ := h
  rw [Nat.sub_add_cancel (by omega)] at ha
  have he : (a j : ℝ) ≤ 170000000000 := by exact_mod_cast ha
  unfold spent
  linarith only [he]

private theorem room (hl : 144 ≤ j) (hu : j < 253) :
    forecastU j ≤ forecastU 144 + 0.001 := by
  have h := checked j hl hu
  rw [pass, decide_eq_true_eq] at h
  obtain ⟨_, _, _, _, _, _, _, _, _, he⟩ := h
  have hc : (ForecastLedger.u j : ℝ) ≤ ForecastLedger.u 144 + 1000000000 := by
    exact_mod_cast he
  unfold forecastU
  linarith only [hc]

variable {M B : ℕ → ℝ}

private theorem later (hc : ForecastCap M B) (hl : 144 ≤ j) (hu : j < 253) :
    M j ≤ M 144 + 0.001 := by
  have hk := (forecast_cap hc).2
  have h₀ : M j - M 144 ≤ forecastU j - forecastU 144 := by
    induction j, hl using Nat.le_induction with
    | base => simp
    | succ i hi ih =>
      have hs : Real.sqrt (B i) ≤ 10 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, (hk i (by omega)).trans (by norm_num)⟩
      have ht := mul_le_mul_of_nonneg_left hs (forecastE_nonneg i)
      linarith only [ih (by omega), ht, hc.step i (by omega),
        (forecast_upper_row i (by omega)).1]
  linarith only [h₀, room hl hu]

theorem raw_level (h : ForecastControl M B) (hc : ForecastCap M B)
    (hl : 144 ≤ j) (hu : j < 253) : B j ≤ 1.2 * M 144 := by
  have hm := h.lower 144 (by decide)
  have hr := (forecast_finite h).late_ratio
  have hd := h.delay (j - 3) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at hd
  refine hd.trans ?_
  rcases lt_or_ge (j - 3) 144 with hj | hj
  · have h₁ := hr 141 (by decide) (by decide)
    have h₂ := hr 142 (by decide) (by decide)
    have h₃ := hr 143 (by decide) (by decide)
    have hv : j - 3 = 141 ∨ j - 3 = 142 ∨ j - 3 = 143 := by omega
    rcases hv with he | he | he <;> rw [he] <;> linarith only [hm, h₁, h₂, h₃]
  · exact (later hc hj (by omega)).trans (by linarith only [hm])

end ClockGrid

noncomputable def forecastClockCost (j : ℕ) : ℝ :=
  ClockGrid.spent (j + 1) - ClockGrid.spent j

open ClockGrid

theorem forecast_clock_cost {M B : ℕ → ℝ} (h : ForecastControl M B) (hc : ForecastCap M B)
    {j : ℕ} (hl : 144 ≤ j) (hu : j < 253) :
    coeff j * Real.sqrt (B j) + fixed j ≤ forecastClockCost j * M 144 := by
  have hm := h.lower 144 (by decide)
  have hs : Real.sqrt (B j) ≤ 6 * M 144 := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith only [hm], (raw_level h hc hl hu).trans ?_⟩
    nlinarith only [hm]
  have hd : 6 * coeff j + 22 * fixed j ≤ forecastClockCost j := by
    unfold forecastClockCost
    linarith only [debit hl hu]
  have h₁ := mul_le_mul_of_nonneg_left hs (coeff_nonneg j)
  have h₂ := mul_le_mul_of_nonneg_left
    (by linarith only [hm] : 1 ≤ 22 * M 144) (fixed_nonneg j)
  have h₃ := mul_le_mul_of_nonneg_right hd (by linarith only [hm] : 0 ≤ M 144)
  linarith only [h₁, h₂, h₃]

end CollatzLocal.Narrow
end

/-!
# Bounded marks across the eight clock bands

Each comparison may stop anywhere between consecutive forecast horizons.
The last band is truncated at this horizon and later bands are empty.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens Five Active ClockGrid

private theorem join_clock_bands {m q D : ℕ} {f : ResidueGroup q → ℝ} {E R : ℝ}
    (hm : m ≤ q)
    (h : ∀ l u : ℕ, m ≤ l → l ≤ u → u ≤ q → u ≤ l + D → BandBound l u f E R)
    (k : ℕ) : BandBound m (min q (m + k * D)) f (k * E) (k * R) := by
  induction k with
  | zero =>
    simpa only [zero_mul, Nat.add_zero, min_eq_right hm, Nat.cast_zero] using
      (BandBound.empty m f)
  | succ k ih =>
    rw [Nat.succ_mul]
    have h₁ : m ≤ min q (m + k * D) := by omega
    have h₂ : min q (m + k * D) ≤ min q (m + (k * D + D)) := by omega
    have hs := BandBound.join h₁ h₂ ih (h _ _ h₁ h₂ (by omega) (by omega))
    simpa only [Nat.cast_succ, add_mul, one_mul] using hs

/-- A single conductor band estimate for arbitrary bounded time marks. -/
def ClockBandEstimate : Prop :=
  ∀ {l u q r W : ℕ}, l ≤ u → u ≤ q → 1158 ≤ r →
    18 * ((317 * u + 199) / 200) ≤ W ^ 2 → 0 < (317 * u + 199) / 200 →
    r + ((317 * u + 199) / 200) / 2 + W ≤ l + 1 →
    ∀ (S : ℕ) {F : ℕ → ℝ}, (∀ i, 0 ≤ F i ∧ F i ≤ 1) →
      BandBound l u (suffixLaw q S F)
        (134 * 10 ^ 5 * (2 * (W : ℝ) + 1) / (r : ℝ) ^ 5) (2 * (4 * (1 / 2 ^ 48)))

variable {j q : ℕ} {F : ℕ → ℝ}

theorem clock_band_bound (h : ClockBandEstimate) (hl : 144 ≤ j) (hu : j < 253)
    (hq : curQ j ≤ q) (hqt : q ≤ nextQ j) (S : ℕ) (hf : ∀ i, 0 ≤ F i ∧ F i ≤ 1) :
    BandBound (curQ j) q (suffixLaw q S F) (8 * energy j) (2 * (32 * (1 / 2 ^ 48))) := by
  have hc := ClockGrid.checked j hl hu
  rw [ClockGrid.pass, decide_eq_true_eq] at hc
  have ht := hqt.trans hc.2.2.1
  have hb (l u : ℕ) (ha : curQ j ≤ l) (hb : l ≤ u) (hc : u ≤ q)
      (hd : u ≤ l + ClockGrid.width j) :
      BandBound l u (suffixLaw q S F) (energy j) (2 * (4 * (1 / 2 ^ 48))) := by
    obtain ⟨hr, hw, hp, hd⟩ := local_band hl hu ha hb (hc.trans hqt) hd
    exact h hb hc hr hw hp hd S hf
  have hv := join_clock_bands hq hb 8
  rw [min_eq_left ht] at hv
  convert hv using 1 <;> norm_num

/-- Price of a full or partial comparison. The term δ bounds the deleted
mass, with δ = 0 for a partial comparison. -/
theorem clock_compare {M B : ℕ → ℝ} {δ : ℝ} {A : ℕ → ResidueGroup q → ℝ}
    (hs : ForecastControl M B) (hc : ForecastCap M B) (hb : ClockBandEstimate)
    (hl : 144 ≤ j) (hu : j < 253) (hq : curQ j ≤ q) (hqt : q ≤ nextQ j)
    (ha : ∀ i ∈ window j, ∀ x, 0 ≤ A i x ∧ A i x ≤ 0.376)
    (hm : B j = ∑ i ∈ window j, residueAvg q (A i))
    (hf : ∀ i, 0 ≤ F i ∧ F i ≤ 1) (hd : |δ| ≤ forecastF j) :
    (∑ i ∈ window j, residueAvg q (fun x => A i x * proj (curQ j) (suffixLaw q i F) x)) ≤
      (∑ i ∈ window j, residueAvg q (fun x => A i x * suffixLaw q i F x)) - δ +
        forecastClockCost j * M 144 := by
  have he := error_step (δ := δ) (r := fixed j) (f' := fun i => suffixLaw q i F)
    (b := 32 * (1 / 2 ^ 48)) hq ha (fun i _ => clock_band_bound hb hl hu hq hqt i hf)
    hm rfl rfl (coeff_ge hl hu) (add_le_add le_rfl hd)
  have hp := he.trans (forecast_clock_cost hs hc hl hu)
  rw [abs_sub_comm] at hp
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans hp)

end CollatzLocal.Narrow
end
