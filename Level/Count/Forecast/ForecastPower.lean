module

public import Level.Count.Forecast.ForecastEarly

/-!
# Reallocating the scalar error budget from generation 30

Through generation 29 keep the original prices. Allow a five percent
increase in the square-root coefficient and twice as much discarded mass
at generations 30–66. From 67 through 76 use ten bands, and from 77
through 143 use eight.
-/

@[expose] public section
namespace CollatzLocal.Narrow.ForecastPower

set_option linter.style.longLine false in
def e (j : ℕ) := if j < 30 then ForecastLedger.e j else ForecastLedger.read 0x6AE9CE0000008855150000007BB590000000A9215F000000A2B5D0000000CEF0EF000000BBF1920000010026E0000000F6706F00000138A3F60000011C1E2700000181EECD000001735F67000001D5D712000001AB54DE0000024280ED0000022CBCA9000002BE2E6A0000027F21860000035DB97E0000033D7E14000004130B71000003B5EE59000004FBE528000004CC1C16000006036A560000057AFB3100000754099E0000070DF1D9000008D061E5000008095C0E00000AB3A9F600000A4CCFC100000CD1C36600000BB281B400000F82239B00000EEC81D20000127F1571000010E3A541000016491B930000156E5F1F00001A7C06D80000182CED2F00001FBFD88100001E86293500002588A9030000224BAE9F00002CD3218A00002B0D52C2000034C274D900003031A78B00003EA6E39400003C1F9CBC0000495B4F6F00004303699800005696E7B000005327BF2F000064E3E2BF00005C06C0710000765A025C0000718B23C200008921FEAB00007D09D1EF00009FEEB69600009DDAE0E70000810857A1000079FA31B7000093D0CF68000094B9FFE70000B2A317B00000ACDD6F6C0000D36ACA280000D40682900000FDDEABFF0000F5113D5800012B09559700012BFB378C00006C14941E00006886DEFC00007C0B273D00007B982555000090210A6900008B62F42E0000A4EE41310000A48BBD510000C3F491910000BD9DB4DD0000E5483AEF0000E86A7F4900011B90252B000114352A900001667ABCCD0001745191790001EF9530990001E90A630C00029427EC1D0002ADEC6C6B000366BDD16A00035F50C877000423820B89000433310BDC0004CDDE293A0004B5943644000539A5155200052704ECCA0005785B045E00053F4E5901000579CCF3580005416F0A010005593B4358000508422E050005154DD6D30004C5BE4AE10004C3FFBC42 (j - 30)
set_option linter.style.longLine false in
def f (j : ℕ) := if 30 ≤ j ∧ j < 67 then ForecastLedger.read 0x757D2FC7000063F48CE500006EE53C4400005FF45FCA00005CAD16D600005BA37FC100005796193D000057BA8FB00000542870590000489081C200004F7D4674000044F686950000428C24EA0000430D165800003E171F2A00003F3C3A2C00003E85ACE700003EB2726C00003A36B68F00003D036952000039868634000033352F6B0000374BA650000030C85C7500002FAFA151000030F2661700002FC7F1AA000030E2774600002E67FEBA00002FC4219000002D19E86D000030D4D3DB00002D7E59950000320C6CA500002D4620E500002F8D5A0D00002D3495EE (j - 30) else ForecastLedger.f j
set_option linter.style.longLine false in
def y (j : ℕ) := if j < 30 then ForecastLedger.y j else ForecastLedger.read 0x769C4C27F000769E2B0E300076A059A1000076A25FAC200076A4E395700076A75154B00076AA3996300076ACE7BA200076B0550CD00076B3A38B500076B7ABABB00076BB5EFA800076C03209700076C4D909100076CA9658C00076CFD778400076D6C5D8A00076DD7412900076E5BF8D000076ED54F7900076F76493D000770117014000770D2A6EA0007718324200007726DD8EC00077350059A00077469DDF80007756B4750000776C171A50007780B2965000779A5C0E700077B1CC83300077D0E6EDB00077EEDEEB200078141B397000783623B0C00078632DB1E000788E93D5500078C455C7B00078F58260F00079365C8170007974D596800079C2118340007A08B84330007A6578BF00007ABED6BF00007B2CE323C0007B91B46CF0007C15B0D2D0007C94D559B0007D3104E110007DC02F87D0007E7ACE5740007F2E9D4FD000800AC7A5600080D4D91FD00081DAF8CDF00082D80E584000840CA48F30008527E498D00086963030800087F830B6800089ABEDB910008B3FD7D830008D4CD2F3500092CBAB22B00097B5390C30009CAFE9EB2000A1E32C060000A731A9111000ACD08E192000B278BDF8D000B893FD512000BEDB163AC000C5A3D18C9000CC83E1DC8000D41F64751000DDC4529E0000E6E17B4EA000EEDE3FA65000F7E55DFB50010003B297C0010851486A4001108293BC900118F0BCCCE001216ACFC130012A4AAD45E00132606C65D0013BB2EAD70001447E736690014E36EA64200157ED9E68D001631CFE3860016ED3B846B0017D4F160500018BF392D220019E72AD73E001B22D9A182001CA960D8F7001E31950FB80020186A622700220D9AC02C00245314E76F0026A004D13D002938BFDB9B002BDC171EF6002EB60F1A860031875FD4ED003484F43C2000377A56CCFA003A896AACF5003D814110D400409311F4C6004390261A1F0046ADE9C770 (j - 30)
set_option linter.style.longLine false in
def u (j : ℕ) := if j < 30 then ForecastLedger.u j else ForecastLedger.read 0x46D04379DC8346D03F41E08446D039E3F93F46D03504953446D02E5F38D146D027FA4DB746D01FDB50E446D0187A8BFD46D00E6FECF446D004C6A09746CFF88789C246CFED65E39046CFDE4A4ACE46CFCFC0754246CFBD5E26A946CFACA51BEA46CF960489A446CF803DC50446CF64C8BDB946CF4BCA593D46CF2A1A33F246CF09AC798146CEE0E765B246CEBBC592EF46CE89E8477B46CE59E8E50846CE1DC09D0A46CDE6ECC6D946CD9D9E838C46CD570D3A2A46CCFEE3AB3946CCAE806A5E46CC4376446446CBDC70AA2746CB5C39A1A846CAE73B32A246CA4C20932A46C9B6DE456746C8FDE24BA446C854F8B6F546C77618960A46C69FC3C48346C596E675D646C4A52025EE46C3679DF69046C2365C9DBF46C0BF02644246BF6809F8DD46BDA7C7307246BBF93E759946B9E9A2855246B807AEA41F46B595267ECB46B33BE7168546B05E52CD6C46ADC02D7CA746AA5E4555DB46A71EB4C07E46A32DCAD9FD469F95843FCC469AF5FD2E324696868AC14546912B33CA0D468C48CE94A5468609788B36467FA7E65EEE467A6A50024D4675712495EE466F7822EB774669751215C246624933E3F6465B55DB99314652E3850425464A696A7E6C4640501D015A46368C721632462AB01576C9461EAB589BBA4619FD0DA2C7461583D4600A46103C7F9B64460B0899C64846050AA2475845FF3D213DCB45F8743C98A445F1AF0CA3CA45E9B35683C745E2029CF16345D8BE4D5D9945CF652DDE2A45C40F00459245B901DF859A45AAC2FD066E459BF8911D8845885E378AA74575051D39C3455B01574A12453FF917A492451DBC26F03A44FBCFC9EC2944D23569D27F44A804B6FF724477CA59C1DD4448819D3D1E44141162764043E05A4EBF1643A9785894B04374CF84F916433DE0698F394309213E575442D3776F5C4F42A0F2CD2378426DF07C9E55423E0780577E420E324E66FC (j - 30)

noncomputable def coeff (j : ℕ) : ℝ := e j / (1000000000000 : ℝ)
noncomputable def fixed (j : ℕ) : ℝ := f j / (1000000000000 : ℝ)
noncomputable def lower (j : ℕ) : ℝ := y j / (1000000000000 : ℝ)
noncomputable def upper (j : ℕ) : ℝ := u j / (1000000000000 : ℝ)

theorem fixed_eq {j : ℕ} (hj : j < 30 ∨ 67 ≤ j) : fixed j = forecastF j := by
  rw [fixed, f, ite_eq_right (by omega), forecastF]

theorem fixed_nonneg (j : ℕ) : 0 ≤ fixed j := by unfold fixed; positivity

theorem coeff_old {j : ℕ} (hj : j < 30) : coeff j = forecastE j := by
  rw [coeff, e, ite_eq_left hj, forecastE]

theorem coeff_nonneg (j : ℕ) : 0 ≤ coeff j := by unfold coeff; positivity

def pass (j : ℕ) : Bool :=
  decide (u j + 10 * e j + f j ≤ u (j + 1) ∧ u (j + 1) ≤ 78000000000000 ∧
    30000000000 ≤ y (j + 1) ∧ (j < 3 ∨
      (y (j + 1) + f j ≤ y j ∧ e j ^ 2 * y (j - 3) ≤
        1000000000000 * (y j - (y (j + 1) + f j)) ^ 2)))

def scan : ℕ → Bool
  | 0 => true
  | j + 1 => pass j && scan j

private theorem of_scan {n : ℕ} (h : scan n = true) (j : ℕ) (hj : j < n) : pass j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | lt
    · exact h.1
    · exact ih h.2 lt

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
-- Check the lower and upper recurrences together on all 144 generations.
theorem checked (j : ℕ) (hj : j < 144) : pass j = true :=
  of_scan (n := 144) (by decide +kernel) j hj

theorem endpoint :
    y 144 = 31839273599 ∧ u 144 = 77860299201667 ∧
    5 * y 141 ≤ 6 * y 144 ∧ 5 * y 142 ≤ 6 * y 144 ∧ 5 * y 143 ≤ 6 * y 144 := by
  decide +kernel

private theorem charge {v w a b p : ℕ} (h : w + b ≤ v)
    (hs : a ^ 2 * p ≤ 1000000000000 * (v - (w + b)) ^ 2) :
    (w : ℝ) / 1000000000000 + ((a : ℝ) / 1000000000000 *
      Real.sqrt ((p : ℝ) / 1000000000000) + (b : ℝ) / 1000000000000) ≤
      (v : ℝ) / 1000000000000 := by
  have hu : (a : ℝ) ^ 2 * p ≤
      1000000000000 * ((v - (w + b) : ℕ) : ℝ) ^ 2 := by exact_mod_cast hs
  have hl : (a : ℝ) * Real.sqrt ((p : ℝ) / 1000000000000) ≤
      ((v - (w + b) : ℕ) : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by positivity) (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith only [hu]
  rw [Nat.cast_sub h, Nat.cast_add] at hl
  linarith only [hl]

theorem upper_row (j : ℕ) (hj : j < 144) :
    upper j + 10 * coeff j + fixed j ≤ upper (j + 1) ∧
    upper (j + 1) ≤ 78 := by
  have h := checked j hj
  rw [pass, decide_eq_true_eq] at h
  have h₁ : (u j : ℝ) + 10 * e j + f j ≤ u (j + 1) := by exact_mod_cast h.1
  have h₂ : (u (j + 1) : ℝ) ≤ 78000000000000 := by exact_mod_cast h.2.1
  unfold upper coeff fixed
  constructor <;> linarith only [h₁, h₂]

private theorem lower_pos (j : ℕ) (hj : j ≤ 144) : 0 < lower j := by
  cases j with
  | zero =>
    have hu := ForecastLedger.initial.1
    norm_num [lower, y, hu]
  | succ j =>
    have h := checked j hj
    rw [pass, decide_eq_true_eq] at h
    have hv : (30000000000 : ℝ) ≤ y (j + 1) := by exact_mod_cast h.2.2.1
    unfold lower
    linarith only [hv]

private theorem debit (j : ℕ) (hl : 3 ≤ j) (hj : j < 144) :
    lower (j + 1) + (coeff j * Real.sqrt (lower (j - 3)) + fixed j) ≤ lower j := by
  have h := checked j hj
  rw [pass, decide_eq_true_eq] at h
  obtain ⟨h₁, h₂⟩ := h.2.2.2.resolve_left (not_lt.mpr hl)
  exact charge h₁ h₂

structure Input (M B : ℕ → ℝ) : Prop where
  delay : ∀ j < 254, B (j + 3) ≤ M j
  step : ∀ j < 144, |M (j + 1) - M j| ≤ coeff j * Real.sqrt (B j) + fixed j

namespace Input

variable {M B : ℕ → ℝ}

private def Scaled (M : ℕ → ℝ) (j : ℕ) (c : ℝ) : Prop :=
  1 ≤ c ∧ M j = lower j * c ∧ ∀ i ≤ j, M i ≤ lower i * c

private theorem scale_start (h₀ : ForecastStart M) : ∃ c, Scaled M 3 c := by
  have ha : 0.55 * M 0 ≤ M 3 := h₀.first
  have hb : 0.63 * M 1 ≤ M 3 := h₀.second
  have hc : 0.73 * M 2 ≤ M 3 := h₀.third
  have hd : 3.7877 ≤ M 3 := h₀.floor
  obtain ⟨hy₀, hy₁, hy₂, hy₃, _⟩ := ForecastLedger.initial
  refine ⟨M 3 / 3.7877, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by norm_num), one_mul]
    exact hd
  · norm_num [lower, y, hy₃]
    <;> ring
  · intro i hi
    interval_cases i <;> norm_num [lower, y, hy₀, hy₁, hy₂, hy₃]
    all_goals linarith only [ha, hb, hc, hd]

private theorem scale_step {c : ℝ} {j : ℕ} (h : Input M B)
    (hl : 3 ≤ j) (hu : j < 144) (hc : Scaled M j c) :
    lower (j + 1) * c ≤ M (j + 1) := by
  obtain ⟨hc, hm, hp⟩ := hc
  have hc₀ : 0 ≤ c := zero_le_one.trans hc
  have hy := (lower_pos (j - 3) (by omega)).le
  have hd : B j ≤ M (j - 3) := by
    simpa only [Nat.sub_add_cancel hl] using h.delay (j - 3) (by omega)
  have hs : Real.sqrt (B j) ≤ Real.sqrt (lower (j - 3)) * c := by
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) hc₀, ?_⟩
    rw [mul_pow, Real.sq_sqrt hy]
    exact (hd.trans (hp _ (Nat.sub_le _ _))).trans
      (mul_le_mul_of_nonneg_left (by nlinarith only [hc] : c ≤ c ^ 2) hy)
  have hf := le_mul_of_one_le_right (fixed_nonneg j) hc
  have he := mul_le_mul_of_nonneg_left hs (coeff_nonneg j)
  have hr := mul_le_mul_of_nonneg_right (debit j hl hu) hc₀
  have hs₀ := h.step j hu
  rw [abs_sub_comm] at hs₀
  have hd₀ := (le_abs_self _).trans hs₀
  linarith only [hm, hd₀, hf, he, hr]

private theorem scales (h : Input M B) (h₀ : ForecastStart M) (j : ℕ) (hl : 3 ≤ j) (hu : j ≤ 144) :
    ∃ c, Scaled M j c := by
  induction j, hl using Nat.le_induction with
  | base => exact scale_start h₀
  | succ j hj ih =>
    obtain ⟨c, hc⟩ := ih (by omega)
    have hy := lower_pos (j + 1) hu
    let d := M (j + 1) / lower (j + 1)
    have hcd : c ≤ d := (le_div_iff₀ hy).mpr
      ((mul_comm _ _).trans_le (h.scale_step hj (by omega) hc))
    have he : M (j + 1) = lower (j + 1) * d := (mul_div_cancel₀ _ hy.ne').symm
    refine ⟨d, hc.1.trans hcd, he, fun i hi => ?_⟩
    rcases hi.eq_or_lt with rfl | hi
    · exact he.le
    exact (hc.2.2 i (by omega)).trans
      (mul_le_mul_of_nonneg_left hcd (lower_pos i (by omega)).le)

theorem start (h : Input M B) (hs : 5.02 ≤ M 0 - forecastPenalty B)
    (hb : ∀ j < 3, 0 ≤ B j) : 0.031 ≤ M 144 ∧ ∀ j, 141 ≤ j → j < 144 → M j ≤ 1.2 * M 144 := by
  have hs' (j : ℕ) (hj : j < 3) :
      M j - M (j + 1) ≤ forecastE j * Real.sqrt (B j) + forecastF j := by
    have h' := h.step j (by omega)
    rw [abs_sub_comm, coeff_old (by omega), fixed_eq (by omega)] at h'
    exact (le_abs_self _).trans h'
  obtain ⟨he₀, he₁, he₂, hf₀, hf₁, hf₂⟩ := forecast_terms
  have h₀ := forecast_start (M := M) (B := B) hs hb
    ((hs' 0 (by decide)).trans (add_le_add (by rw [he₀]) hf₀))
    ((hs' 1 (by decide)).trans (add_le_add (by rw [he₁]) hf₁))
    ((hs' 2 (by decide)).trans (add_le_add (by rw [he₂]) hf₂))
  obtain ⟨c, hc, hm, hp⟩ := h.scales h₀ 144 (by decide) le_rfl
  have hc₀ := zero_le_one.trans hc
  refine ⟨?_, ?_⟩
  · rw [hm]
    refine le_trans ?_ (le_mul_of_one_le_right (lower_pos 144 le_rfl).le hc)
    norm_num [lower, endpoint.1]
  · intro j hl hu
    have hz : 5 * y j ≤ 6 * y 144 := by
      obtain ⟨_, _, h₁, h₂, h₃⟩ := endpoint
      interval_cases j <;> assumption
    have hz' : (5 : ℝ) * y j ≤ 6 * y 144 := by exact_mod_cast hz
    rw [hm]
    refine (hp j hu.le).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hc₀
    unfold lower
    linarith only [hz']

theorem cap (h : Input M B) (h₀ : M 0 ≤ 52) (hB : ∀ i < 3, B i ≤ 100) :
    ClockStart M 78 := by
  have hm (j : ℕ) (hj : j ≤ 144) : M j ≤ upper j ∧ M j ≤ 78 := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      cases j with
      | zero =>
        have hu := ForecastLedger.initial.2.2.2.2.1
        refine ⟨?_, h₀.trans (by norm_num)⟩
        norm_num [upper, u, hu]
        <;> linarith only [h₀]
      | succ j =>
        have hb : B j ≤ 100 := by
          rcases lt_or_ge j 3 with hl | hl
          · exact hB j hl
          have hd := h.delay (j - 3) (by omega)
          rw [Nat.sub_add_cancel hl] at hd
          exact hd.trans ((ih (j - 3) (by omega) (by omega)).2.trans (by norm_num))
        have hs : Real.sqrt (B j) ≤ 10 :=
          Real.sqrt_le_iff.mpr ⟨by norm_num, hb.trans (by norm_num)⟩
        have he := mul_le_mul_of_nonneg_left hs (coeff_nonneg j)
        have hu := upper_row j (by omega)
        have ht : M (j + 1) ≤ upper (j + 1) := by
          linarith only [(ih j (by omega) (by omega)).1, (le_abs_self _).trans (h.step j (by omega)), he, hu.1]
        exact ⟨ht, ht.trans hu.2⟩
  exact ⟨by norm_num, (hm 144 le_rfl).2,
    fun j _ hj => (hm j hj.le).2.trans (by norm_num)⟩

end Input
end CollatzLocal.Narrow.ForecastPower
end
