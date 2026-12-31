module
public import D37Mixed
public import D37Clock
public import D37ReweightVisit40

/-! The paid thresholds at all eight openings give a common floor
0.6249. Carry the narrower caps at the three initial dates as well. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clock.Wind
open Finset Real CollatzPosDens.Level.FixedTime Five
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 25000

structure Funded (m b : ℕ → ℝ) : Prop where
  low : 0.6249 ≤ m 25
  cap : m 25 ≤ 60
  old25 : b 25 - m 25 ≤ 0.386
  old26 : b 26 - m 25 ≤ 0.293
  old27 : b 27 - m 25 ≤ 0.226

theorem Funded.basic {m b : ℕ → ℝ} (h : Funded m b) : Mixed.Entry m b :=
  ⟨by linarith only [h.low],h.cap,by linarith only [h.old25],
    by linarith only [h.old26],by linarith only [h.old27]⟩

def e (j : ℕ) : ℕ := if j < 67 then Mixed.e j else ForecastPower.e j
def f (j : ℕ) : ℕ := if j < 67 then Mixed.f j else ForecastPower.f j

set_option linter.style.longLine false in
def y (j : ℕ) : ℕ := ForecastLedger.read 0xa006cbbac000a008dbef5000a00b49619000a00d8879b000a0105a624000a013132aa000a0165adae000a0195faa9000a01d431d2000a0210340a000a0259b8d1000a029d1e09000a02f56e75000a034a927a000a03b3f1fc000a041454d4000a0493e70e000a050ed642000a05a7ca8b000a06338ca0000a06ed5c0b000a07a06ab3000a087fb0d8000a094b8e5c000a0a5b0845000a0b609979000a0ca6cefe000a0dd0a6e0000a0f5ce1a8000a10daa4ac000a12b6426f000a1468939f000a16a92da7000a18d4a9f9000a1b87012d000a1dfdd3a1000a2140dbe7000a2465563f000a2849e821000a2bd948f6000a308b50ce000a3510f9ee000a3aa81705000a3fc4d857000a467b1345000a4cf21b97000a54e7bde1000a5c31ca3f000a65bc3068000a6eec02fa000a7a341c1d000a848a3726000a9202315b000a9efa828c000aaeda187f000abd695110000ad049b9dc000ae2801f40000af8b13b51000b0d0b71cb000b27581b51000b40bc365b000b5fdec699000b7ca32929000ba1e8e1fe000bfe3330d3000c50549d7b000ca34f6d96000cfa7e27de000d535ea625000db2084fd6000e1116b43c000e784e8ffc000ee23db4d5000f5549ad5c000fc97374c600104a91b5d30010ec2c46e300117d9d15db0011fd402f9300128d790a5000130f65c2410013948c0d47001417a6d1fc00149ecc93d00015265c09710015b457d6b80016358a11e30016cb3df145001758236b800017f492839f001891d5d3f1001946e5d9eb001a04831732001af16480aa001be269c05f001d2cc8698e001e863669a100207fa7e6bb0022880cce770024f6cf56b1002782bb7fb4002a7a8f1a15002d7c8dc1720030f8da04e10034c926a852003924f49adf003d68ee9c310041f2ee462f00465b0fe72f004ae82ec8ad004f512c8cca0053d10927db00583e370b12005cc41ffee400634347f63f006a53c26b170075b6ebb96a00817a66b1e600917ef1490000c61d979d0000d5b71a7b0000eb5e55dd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 j

noncomputable def coeff (j : ℕ) : ℝ := e j / (1000000000000 : ℝ)
noncomputable def fixed (j : ℕ) : ℝ := f j / (1000000000000 : ℝ)
noncomputable def floorY (j : ℕ) : ℝ := y j / (1000000000000 : ℝ)

structure Transport (m b : ℕ → ℝ) : Prop where
  delay : ∀ i, 25 ≤ i → i < 144 → b (i+3) ≤ m i
  step : ∀ i, 25 ≤ i → i < 144 →
    |m (i+1) - m i| ≤ coeff i * √(b i) + fixed i

private theorem row (j : ℕ) (hl : 25 ≤ j) (hr : j < 144) :
    e j ≤ 100000000000 ∧ f j ≤ 100000000000 ∧
      y (j+1) + f j ≤ y j ∧
      (e j)^2 * y (j-3) ≤ 1000000000000 * (y j - (y (j+1) + f j))^2 :=
  (show ∀ i < 144, 25 ≤ i →
    e i ≤ 100000000000 ∧ f i ≤ 100000000000 ∧
      y (i+1) + f i ≤ y i ∧
      (e i)^2 * y (i-3) ≤ 1000000000000 * (y i - (y (i+1) + f i))^2 by
    decide +kernel) j hr hl

private theorem starting :
    floorY 22 = 1.0109 ∧ floorY 23 = 0.9179 ∧ floorY 24 = 0.8509 ∧ floorY 25 = 0.6249 := by
  have hz : y 22 = 1010900000000 ∧ y 23 = 917900000000 ∧
      y 24 = 850900000000 ∧ y 25 = 624900000000 := by decide +kernel
  norm_num [floorY,hz.1,hz.2.1,hz.2.2.1,hz.2.2.2]

private theorem positive {i : ℕ} (hl : 22 ≤ i) (hr : i ≤ 144) : 0 < floorY i := by
  have h := (show ∀ j ≤ 144, 22 ≤ j → 0 < y j by decide +kernel) i hr hl
  unfold floorY
  positivity

private theorem debit {j : ℕ} (hl : 25 ≤ j) (hr : j < 144) :
    floorY (j+1) + (coeff j * √(floorY (j-3)) + fixed j) ≤ floorY j := by
  obtain ⟨_,_,hw,hs⟩ := row j hl hr
  have hu : (e j : ℝ) ^ 2 * y (j-3) ≤
      1000000000000 * ((y j - (y (j+1) + f j) : ℕ) : ℝ) ^ 2 := by exact_mod_cast hs
  have hh : (e j : ℝ) * √((y (j-3) : ℝ) / 1000000000000) ≤
      ((y j - (y (j+1) + f j) : ℕ) : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by positivity) (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith only [hu]
  rw [Nat.cast_sub hw, Nat.cast_add] at hh
  unfold floorY coeff fixed
  linarith only [hh]

variable {m b : ℕ → ℝ}

private def Rel (m b : ℕ → ℝ) (j : ℕ) (a : ℝ) : Prop :=
  1 ≤ a ∧ m j = a * floorY j ∧
    (∀ i, 25 ≤ i → i ≤ j → m i ≤ a * floorY i) ∧
    ∀ k, 25 ≤ k → k < 28 → b k ≤ a * floorY (k-3)

private theorem start (h : Funded m b) : ∃ a, Rel m b 25 a := by
  have hp := positive (by decide : 22 ≤ 25) (by decide)
  let a := m 25 / floorY 25
  have ha : 1 ≤ a := (one_le_div hp).mpr (starting.2.2.2.le.trans h.low)
  have he : m 25 = a * floorY 25 := (div_mul_cancel₀ _ hp.ne').symm
  refine ⟨a,ha,he,?_,?_⟩
  · intro i hi ht
    rw [show i = 25 by omega, he]
  intro k hk ht
  rcases (by omega : k = 25 ∨ k = 26 ∨ k = 27) with rfl|rfl|rfl
  · rw [show 25-3 = 22 by decide, starting.1]
    rw [starting.2.2.2] at he
    linarith only [h.old25, he, ha]
  · rw [show 26-3 = 23 by decide, starting.2.1]
    rw [starting.2.2.2] at he
    linarith only [h.old26, he, ha]
  · rw [show 27-3 = 24 by decide, starting.2.2.1]
    rw [starting.2.2.2] at he
    linarith only [h.old27, he, ha]

private theorem progress (p : Transport m b) {j : ℕ} {a : ℝ}
    (hl : 25 ≤ j) (hr : j < 144) (h : Rel m b j a) : ∃ c, Rel m b (j+1) c := by
  obtain ⟨ha,he,hp,hb⟩ := h
  have hm : b j ≤ a * floorY (j-3) := by
    rcases lt_or_ge j 28 with hj|hj
    · exact hb j hl hj
    have hd := p.delay (j-3) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : 3 ≤ j)] at hd
    exact hd.trans (hp _ (by omega) (by omega))
  have ha' := zero_le_one.trans ha
  have hy₀ := positive (by omega : 22 ≤ j-3) (by omega)
  have hy₁ := positive (by omega : 22 ≤ j+1) (by omega)
  have hs : √(b j) ≤ a * √(floorY (j-3)) := by
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg ha' (Real.sqrt_nonneg _), ?_⟩
    rw [mul_pow,Real.sq_sqrt hy₀.le]
    exact hm.trans (mul_le_mul_of_nonneg_right (by nlinarith only [ha] : a ≤ a^2) hy₀.le)
  have hx : a * floorY (j+1) ≤ m (j+1) := by
    have h₁ := mul_le_mul_of_nonneg_left (debit hl hr) ha'
    have h₂ := mul_le_mul_of_nonneg_left hs (by unfold coeff; positivity : 0 ≤ coeff j)
    have h₃ := le_mul_of_one_le_left (by unfold fixed; positivity : 0 ≤ fixed j) ha
    linarith only [h₁,h₂,h₃,(abs_le.mp (p.step j hl hr)).1,he]
  let c := m (j+1) / floorY (j+1)
  have hc : a ≤ c := (le_div_iff₀ hy₁).mpr hx
  have he' : m (j+1) = c * floorY (j+1) := (div_mul_cancel₀ _ hy₁.ne').symm
  refine ⟨c,ha.trans hc,he',?_,?_⟩
  · intro i hi hil
    rcases hil.eq_or_lt with rfl|hlt
    · exact he'.le
    exact (hp _ hi (by omega)).trans
      (mul_le_mul_of_nonneg_right hc (positive (by omega) (by omega)).le)
  · intro i hi hu
    exact (hb i hi hu).trans (mul_le_mul_of_nonneg_right hc (positive (by omega) (by omega)).le)


theorem floor {A : Finset BWord} {β : BWord → ℝ} {t : ℕ} (h : State A β t)
    (h0 : Funded (Restart.total A β t) (Restart.B A β t)) :
    0.0429 ≤ Restart.total A β t 144 := by
  have p := Mixed.transport h.laws.seed h.laws.weighted h.laws.decreasing h.laws.positive
  have w : Transport (Restart.total A β t) (Restart.B A β t) := by
    refine ⟨fun i hi hu => h.laws.early.delay i hi (by omega),?_⟩
    intro i hi hu
    rcases lt_or_ge i 67 with hh|hh
    · simpa only [coeff,fixed,e,f,ite_eq_left hh,Mixed.coeff,Mixed.fixed] using p.step i hi hh
    simpa only [coeff,fixed,e,f,ite_eq_right (not_lt.mpr hh),ForecastPower.coeff,ForecastPower.fixed]
      using h.laws.early.step i hh hu
  have iter (j : ℕ) (hl : 25 ≤ j) (hr : j ≤ 144) :
      ∃ a, Rel (Restart.total A β t) (Restart.B A β t) j a := by
    induction j, hl using Nat.le_induction with
    | base => exact start h0
    | succ j hj ih =>
      obtain ⟨a,ha⟩ := ih (by omega)
      exact progress w hj hr ha
  obtain ⟨a,ha,he,_⟩ := iter 144 (by decide) le_rfl
  have hc : 0.0429 ≤ floorY 144 := by
    have hq : (42900000000:ℝ) ≤ y 144 := by
      exact_mod_cast (show 42900000000 ≤ y 144 by decide +kernel)
    unfold floorY
    linarith only [hq]
  exact hc.trans ((le_mul_of_one_le_left (positive (by decide) le_rfl).le ha).trans he.ge)

#print axioms floor

section Opening
open Calendar Calendar.Raised Calendar.Reweight40 Calendar.Digits
def Fund (u : ℕ) : Prop :=
  u ≤ 180000 ∧ ∃ D : ℕ, 15922 ≤ D ∧ ∃ a b c C : ℝ, Tail D a b c ∧
    a+b+c ≤ 0.225 ∧ b+c ≤ 0.132 ∧ c ≤ 0.065 ∧
    Packed 7740 w41.date C ∧ seam C ≤ 0.161 ∧
    ∀ k : Fin 8, ∃ r, Height D k r ∧ r+a+b+c+0.7859 ≤ ((quote k : ℝ) + u)/10000

variable {u t : ℕ}

private theorem received (hp : Fund u) (ht : 1 ≤ t) (h : Pass u (t % 3^1560)) :
    ∃ (A : Finset BWord) (ξ : ℝ), Restart.SeedAt ξ A ∧ 0 ≤ ξ ∧ ξ ≤ 3/4 ∧
      ∀ β : BWord → ℝ, Restart.Weighted A β → (∀ u ∈ A, β u = 1) →
        Funded (Restart.total A β t) (Restart.B A β t) := by
  obtain ⟨hu₀,D,hd,a,b,c,C,hx,hsum,hs26,hs27,hs,hfee,hrows⟩ := hp
  obtain ⟨k,ξ,U,hU,hq⟩ := h
  rw [initial_mod] at hq
  obtain ⟨r,hr,hpay⟩ := hrows k
  obtain ⟨E,e,hE,htr,hL,hU'⟩ := height_apply hr hx ht (by omega) hU hq
  refine ⟨gate E,ξ,gate_seed hE,hU.1,hU.2.1,fun β hβ ho => ?_⟩
  have hm := total_gate hE (D:=D) (by omega) t ho
  have hl := seam_charge hE hs ht hd
  obtain ⟨h₁,h₂,h₃⟩ := htr
  obtain ⟨a₁,a₂⟩ := abs_le.mp h₁
  obtain ⟨b₁,b₂⟩ := abs_le.mp h₂
  obtain ⟨c₁,c₂⟩ := abs_le.mp h₃
  obtain ⟨h25,h26,h27,_⟩ := grid_facts
  have hv := mass_gate_le hE (j:=27) (by decide) le_rfl (D:=D) (by omega) 7740 t
  have hu₁ : (u : ℝ) ≤ 180000 := by exact_mod_cast hu₀
  have hu : (quote k : ℝ) ≤ 110000 := by exact_mod_cast quote_upper k


  have g₁ := B_gate_le hE (j:=25) le_rfl (by decide) (D:=D) (by omega) t hβ
  have g₂ := B_gate_le hE (j:=26) (by decide) (by decide) (D:=D) (by omega) t hβ
  have g₃ := B_gate_le hE (j:=27) (by decide) le_rfl (D:=D) (by omega) t hβ
  rw [h25] at g₁
  rw [h26] at g₂
  rw [h27] at g₃
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith only [hm,hl,hfee,hpay,hL,a₁,b₁,c₁]
  · linarith only [hm,hv,hU',hu,hu₁,hpay,a₂,b₂,c₂]
  · linarith only [hm,hl,hfee,hsum,g₁,a₁,b₁,c₁]
  · linarith only [hm,hl,hfee,hs26,g₂,b₁,c₁]
  · linarith only [hm,hl,hfee,hs27,g₃,c₁]

theorem funded_costs {u : ℕ} (hp : Reweight40.Rates) (hl : 0 ≤ u) (hu : u ≤ 180000) : Fund u := by
  have hl' : 0 ≤ (u:ℝ) := by exact_mod_cast hl
  refine ⟨hu,15922,le_rfl,_,_,_,751/1000,
    ⟨Reweight40.step39,Reweight40.step40,Reweight40.cost41⟩,?_,?_,?_,Reweight40.final_cap,seam_price,?_⟩
  · norm_num
  · norm_num
  · norm_num
  · intro k
    fin_cases k
    · refine ⟨_,Reweight40.bill0 hp,?_⟩
      norm_num [quote]
      linarith only [hl']
    · refine ⟨_,Reweight40.bill1 hp,?_⟩
      norm_num [quote]
      linarith only [hl']
    · refine ⟨_,Reweight40.bill2 hp,?_⟩
      norm_num [quote]
      linarith only [hl']
    · refine ⟨_,Reweight40.bill3 hp,?_⟩
      norm_num [quote]
      linarith only [hl']
    · refine ⟨_,Reweight40.bill4 hp,?_⟩
      norm_num [quote]
      linarith only [hl']
    · refine ⟨_,Reweight40.bill5 hp,?_⟩
      norm_num [quote]
      linarith only [hl']
    · refine ⟨_,Reweight40.bill6 hp,?_⟩
      norm_num [quote]
      linarith only [hl']
    · refine ⟨_,Reweight40.bill7 hp,?_⟩
      norm_num [quote]
      linarith only [hl']


theorem opening (rates : Calendar.Reweight40.Rates) (ht : 1 ≤ t) (h : Raised.Pass 0 (t % 3^1560)) :
    ∃ (A : Finset BWord) (ξ : ℝ), Restart.SeedAt ξ A ∧ 0 ≤ ξ ∧ ξ ≤ 3/4 ∧
      ∀ β : BWord → ℝ, Restart.Weighted A β → (∀ u ∈ A, β u = 1) →
        Funded (Restart.total A β t) (Restart.B A β t) :=
  received (funded_costs rates
    (by decide) (by decide)) ht h

#print axioms opening
end Opening

end CollatzLocal.Narrow.DensityRoute.Port.Clock.Wind
end
