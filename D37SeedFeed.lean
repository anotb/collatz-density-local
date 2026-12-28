module

public import D37SeedProof
public import D37PriorFeed

/-! From the 37-trit seed to the 77 coarse offers. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime
open Prior.Bank
noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000

private theorem square_bound {l : ℝ} (hl : 0 < l) (x y : ℝ) :
    y*x ≤ l*x^2 + y^2/(4*l) := by
  rw [add_comm,← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg (2*l*x-y)]

/-- At a failed coarse address use the uniform probability on all its failed lifts. -/
theorem cell_bound {m : ℕ} {B : Finset ℕ} {X R : ℕ → ℝ}
    {e r J l δ T μ : ℝ} (hm : 0 < m)
    (hb : B ⊆ range m) (hn : 0 < B.card) (hj : (m:ℝ) ≤ J*B.card)
    (hl : 0 < l) (hd : J-1 ≤ 4*l*δ)
    (hx : ∑ i ∈ range m, X i = 0)
    (he : ∑ i ∈ range m, X i ^ 2 ≤ (m:ℝ)*e)
    (hrr : ∀ i ∈ range m, 0 ≤ R i)
    (hr : ∑ i ∈ range m, R i ≤ (m:ℝ)*r)
    (hf : ∀ i ∈ B, μ+X i-R i ≤ T) :
    μ ≤ T+δ+l*e+J*r := by
  classical
  let b := (m:ℝ)/B.card
  let y (i : ℕ) := if i ∈ B then b else 0
  have hp : (0:ℝ) < B.card := Nat.cast_pos.mpr hn
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hb0 : 0 ≤ b := by unfold b; positivity
  have hbj : b ≤ J := (div_le_iff₀ hp).mpr hj
  have hj0 : 0 ≤ J := hb0.trans hbj
  have sy : ∑ i ∈ range m, y i = (m:ℝ) := by
    have ht : (range m).filter (fun i => i ∈ B) = B := by
      ext i
      exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨hb h,h⟩⟩
    unfold y
    rw [← sum_filter,ht,sum_const,nsmul_eq_mul]
    exact mul_div_cancel₀ _ hp.ne'
  have sq : ∑ i ∈ range m, (1-y i)^2 = (b-1)*m := by
    have hh (i : ℕ) : (1-y i)^2 = 1+(b-2)*y i := by
      unfold y
      split <;> ring
    simp only [hh,sum_add_distrib,← mul_sum,sy,sum_const,card_range,nsmul_eq_mul]
    ring
  have hs : ∀ i ∈ range m, (μ-T)*y i ≤
      l * X i^2 + (1-y i)^2/(4*l) - X i + J*R i := by
    intro i hi
    have h0 : (μ-T)*y i ≤ y i*(-X i+R i) := by
      unfold y
      split
      · next h => linarith only [mul_le_mul_of_nonneg_left (hf i h) hb0]
      · simp
    have h1 : y i ≤ J := by unfold y; split <;> assumption
    linarith only [h0, square_bound hl (X i) (1-y i),
      mul_le_mul_of_nonneg_right h1 (hrr i hi)]
  have hsum := sum_le_sum hs
  rw [← mul_sum,sy,sum_add_distrib,sum_sub_distrib,sum_add_distrib,← mul_sum,
    ← sum_div,sq,hx,← mul_sum] at hsum
  have hu : (b-1)*(m:ℝ)/(4*l) ≤ δ*m := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hbj hm'.le,
      mul_le_mul_of_nonneg_right hd hm'.le]
  apply le_of_mul_le_mul_left _ hm'
  linarith only [hsum, hu, mul_le_mul_of_nonneg_left he hl.le,
    mul_le_mul_of_nonneg_left hr hj0]

/-- Aggregate without dropping the contribution of the selected cells. -/
theorem coarse_bound {S : Finset ℕ} {P : ℕ → Prop} [DecidablePred P]
    {f e r : ℕ → ℝ} {a b δ T l J E V M p : ℝ}
    (hj : 0 ≤ J) (hl : 0 < l) (ha : T+δ < a)
    (he : ∀ i ∈ S, 0 ≤ e i) (hr : ∀ i ∈ S, 0 ≤ r i)
    (en : ∑ i ∈ S, e i ≤ S.card*V) (er : ∑ i ∈ S, r i ≤ S.card*E)
    (bad : ∀ i ∈ S, ¬P i → f i ≤ T+δ+l*e i+J*r i)
    (cap : ∑ i ∈ S.filter P, f i ≤ a*(S.filter P).card+b*S.card)
    (mean : S.card*M ≤ ∑ i ∈ S, f i)
    (price : (T+δ)*(1-p)+a*p+b+l*V+J*E ≤ M) :
    (S.card:ℝ)*p ≤ (S.filter P).card := by
  have pt : ∀ i ∈ S, f i ≤ (if P i then f i-(T+δ) else 0) + (T+δ) + l*e i + J*r i := by
    intro i hi
    split
    · linarith only [mul_nonneg hl.le (he i hi), mul_nonneg hj (hr i hi)]
    · next h => simpa only [zero_add] using bad i hi h
  have h := mean.trans (sum_le_sum pt)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_filter,
    sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    ← mul_sum,← mul_sum] at h
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ha)
  linarith only [h, cap, mul_le_mul_of_nonneg_left en hl.le,
    mul_le_mul_of_nonneg_left er hj, mul_le_mul_of_nonneg_left price
      (Nat.cast_nonneg (α:=ℝ) S.card)]

#print axioms cell_bound
#print axioms coarse_bound

private theorem seed_flatten (n m : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (n*m), f i = ∑ j ∈ range m, ∑ i ∈ range n, f (i + n*j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]
    simp only [Nat.add_comm (n*m)]

def site (u : ℕ) := address + 3^37*u
def indices (q : ℕ) := range (3^(q-37))
def lifts (q : ℕ) : ℕ := 3^(1560-q)

theorem site_mem {q u : ℕ} (hq : 37 ≤ q) (hu : u ∈ indices q) :
    site u < 3^q ∧ site u % 3^37 = Opening.address := by
  have hup := Nat.mul_le_mul_left (3^37) (Nat.succ_le_of_lt (mem_range.mp hu))
  rw [← pow_add,Nat.add_sub_of_le hq, Nat.mul_succ] at hup
  have h0 := address_spec.1
  refine ⟨?_,?_⟩
  · unfold site
    omega
  rw [site,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h0]
  rfl

theorem site_inj : Function.Injective site := by
  intro i j h
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^37)
    (Nat.add_left_cancel (show address + 3^37*i = address + 3^37*j from h))

def Datum.F (d : Datum) (z : ℕ) : ℝ :=
  signal d.origin d.h d.lo d.hi z

def Datum.avg (d : Datum) (u : ℕ) : ℝ :=
  (∑ v ∈ range (lifts d.q), d.F (site u + 3^d.q*v)) / lifts d.q

theorem avg_eq (d : Datum) (hq : 37 ≤ d.q) (hr : d.q ≤ 1560) :
    ∑ u ∈ indices d.q, d.avg u =
      (indices d.q).card * proj 37 (signal d.origin d.h d.lo d.hi) (↑address) := by
  let n : ℕ := 3^(d.q-37)
  let m := lifts d.q
  have e : 3^(1560-37) = n*m := by
    unfold n m lifts
    rw [← pow_add,show d.q-37+(1560-d.q) = 1560-37 by omega]
  have r : ∑ i ∈ range (3^(1560-37)),
      signal d.origin d.h d.lo d.hi (↑address + (↑(3^37*i : ℕ) : ResidueGroup 1560)) =
      ∑ u ∈ range n, ∑ v ∈ range m, d.F (site u + 3^d.q*v) := by
    rw [e,seed_flatten,sum_comm]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rw [← Nat.cast_add]
    have h : address + 3^37*(u+n*v) = site u + 3^d.q*v := by
      unfold n
      rw [site,Nat.mul_add,← Nat.mul_assoc,← pow_add,Nat.add_sub_of_le hq,Nat.add_assoc]
    rw [h]
    rfl
  rw [select_proj_sum (by decide : 37 ≤ 1560),r]
  have hpow : (3:ℝ)^(1560-37) = (n:ℝ)*m := by exact_mod_cast e
  rw [hpow,indices,card_range]
  change (∑ u ∈ range n, (∑ v ∈ range m, d.F (site u + 3^d.q*v))/(m:ℝ)) =
    (n:ℝ)*(((n:ℝ)*m)⁻¹ * ∑ u ∈ range n, ∑ v ∈ range m, d.F (site u + 3^d.q*v))
  have hn : (0:ℝ) < n := by unfold n; positivity
  have hm : (0:ℝ) < m := by unfold m lifts; positivity
  rw [← sum_div]
  field_simp

def Datum.initial (d : Datum) : Prop :=
  Row d.origin d.h d.lo d.hi ((d.mass:ℝ)/10^6)

def Datum.mean (d : Datum) : ℝ := (d.mass:ℝ)/10^6-(d.error:ℝ)/10^9
def Datum.reserve (d : Datum) : ℝ := 2*(d.error:ℝ)/10^9
def Datum.variance (d : Datum) : ℝ := ((d.sigma:ℝ)/10^6)^2

theorem averaged_lower (i : ℕ) (hi : i < 38) (hq : 37 ≤ (datum i).q)
    (hr : (datum i).q ≤ 1560) (hm : (datum i).initial) :
    let d := datum i
    (indices d.q).card*d.mean ≤ ∑ u ∈ indices d.q, d.avg u := by
  dsimp only
  rw [avg_eq _ hq hr]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hv := rows_checked i hi
  have he := (datum i).fee_ok hv
  obtain ⟨_,_,_,ht,_,hl,_⟩ := hv
  exact (sub_le_sub_left he _).trans (Row.mean hm hl (by omega))

/-- A centred perturbation plus a nonnegative error majorant. -/
def Noise (d : Datum) : Prop :=
  ∃ (X R : ℕ → ℕ → ℝ) (e r : ℕ → ℝ),
    (∑ i ∈ indices d.q, e i ≤ (indices d.q).card*d.variance) ∧
    (∑ i ∈ indices d.q, r i ≤ (indices d.q).card*d.reserve) ∧
    ∀ i ∈ indices d.q, 0 ≤ e i ∧ 0 ≤ r i ∧
      (∑ v ∈ range (lifts d.q), X i v = 0) ∧
      (∑ v ∈ range (lifts d.q), X i v^2 ≤ (lifts d.q:ℝ)*e i) ∧
      (∑ v ∈ range (lifts d.q), R i v ≤ (lifts d.q:ℝ)*r i) ∧
      ∀ v ∈ range (lifts d.q), 0 ≤ R i v ∧
        d.avg i + X i v - R i v ≤ d.F (site i + 3^d.q*v)

#print axioms site_mem
#print axioms avg_eq
#print axioms averaged_lower

structure Bid where
  row : ℕ
  first : ℕ
  a : ℕ
  b : ℕ
  k : ℕ
  d : ℕ

def bid (i : ℕ) : Bid :=
  match i with
  | 0 => ⟨12,221,36822766691859,18699617466,169412689940719,1509627171905⟩
  | 1 => ⟨12,227,32882168805611,80755394629,136600226374181,1247557717803⟩
  | 2 => ⟨12,229,31524156623905,129438658823,117307986408339,1089013663191⟩
  | 3 => ⟨12,231,30148722347431,203125304151,94749058038603,897986060175⟩
  | 4 => ⟨12,232,29455358634332,252182372979,81485534659819,782347446896⟩
  | 5 => ⟨12,233,28758697478225,311117937243,65940053524645,643261028759⟩
  | 6 => ⟨12,234,28059085267925,381358165260,56772536058955,559249281502⟩
  | 7 => ⟨13,234,29499162228648,381358165260,29555168743761,713355200782⟩
  | 8 => ⟨13,235,28796942371465,464410974309,25407900267365,619885934464⟩
  | 9 => ⟨13,235,28796942371465,464410974309,20530623609508,507372151222⟩
  | 10 => ⟨13,236,28092455439121,561845826742,17638159713955,439388242634⟩
  | 11 => ⟨13,236,28092455439121,561845826742,14216765647317,357559058048⟩
  | 12 => ⟨13,236,28092455439121,561845826742,12175680528127,307990998232⟩
  | 13 => ⟨14,237,28715326306547,675268903471,5763003332766,419341535503⟩
  | 14 => ⟨14,237,28715326306547,675268903471,4887186456320,358079237542⟩
  | 15 => ⟨14,237,28715326306547,675268903471,3829070557348,282923314447⟩
  | 16 => ⟨14,237,28715326306547,675268903471,3177674978802,236021621155⟩
  | 17 => ⟨14,238,28007316720404,806294045634,2360593637276,176509272959⟩
  | 18 => ⟨14,238,28007316720404,806294045634,1824378123782,137032995924⟩
  | 19 => ⟨14,238,28007316720404,806294045634,1049849741071,79376438431⟩
  | 20 => ⟨14,238,28007316720404,806294045634,686222839106,52044734858⟩
  | 21 => ⟨14,238,28007316720404,806294045634,468342905342,35586461280⟩
  | 22 => ⟨14,238,28007316720404,806294045634,325584031511,24769384702⟩
  | 23 => ⟨14,238,28007316720404,806294045634,228292855378,17382295919⟩
  | 24 => ⟨16,230,42144295324867,5754313509,282297728063856,1812802403725⟩
  | 25 => ⟨16,242,34596412427285,77427626804,227415441862667,1499824860351⟩
  | 26 => ⟨16,245,32562487826238,153556189144,195136743095424,1310619394088⟩
  | 27 => ⟨16,247,31184219609044,236156122615,157444381994108,1082392807596⟩
  | 28 => ⟨16,248,30489458133990,290309429895,135322539191634,944040813623⟩
  | 29 => ⟨16,249,29791412112677,354726829050,109442200990892,777427103650⟩
  | 30 => ⟨16,249,29791412112677,354726829050,94210318420262,676677470887⟩
  | 31 => ⟨17,250,30889861971479,430784206485,50377954408947,841968816804⟩
  | 32 => ⟨17,251,30186281726480,519923065996,43334859954906,732666496051⟩
  | 33 => ⟨17,251,30186281726480,519923065996,35065708666371,601252167294⟩
  | 34 => ⟨17,252,29480445414256,623630870670,30178982704801,521886378811⟩
  | 35 => ⟨17,252,29480445414256,623630870670,24416026188265,426632351487⟩
  | 36 => ⟨17,252,29480445414256,623630870670,20994773597688,369139489119⟩
  | 37 => ⟨17,253,28772689827340,743417586778,16940198602984,300075191116⟩
  | 38 => ⟨17,253,28772689827340,743417586778,14516211746309,258331861338⟩
  | 39 => ⟨17,253,28772689827340,743417586778,11620819355667,207960092375⟩
  | 40 => ⟨17,253,28772689827340,743417586778,9872190887874,177265616101⟩
  | 41 => ⟨17,253,28772689827340,743417586778,7751432556128,139759112331⟩
  | 42 => ⟨17,253,28772689827340,743417586778,6441358178194,116435071495⟩
  | 43 => ⟨18,253,30367861743911,743417586778,2431627351547,171353010322⟩
  | 44 => ⟨18,253,30367861743911,743417586778,1879886046694,132986784194⟩
  | 45 => ⟨18,254,29658521111150,880788839580,1082192950104,77004136209⟩
  | 46 => ⟨18,254,29658521111150,880788839580,707487203377,50480468826⟩
  | 47 => ⟨18,254,29658521111150,880788839580,482906071436,34513268010⟩
  | 48 => ⟨18,254,29658521111150,880788839580,335731236983,24020750055⟩
  | 49 => ⟨18,254,29658521111150,880788839580,235419046766,16856129625⟩
  | 50 => ⟨20,249,40840835320634,12999974553,357559059048663,1908542517375⟩
  | 51 => ⟨20,256,36365684832849,65477539667,306604125458199,1669090392164⟩
  | 52 => ⟨20,260,33668808539862,160319582188,247005676734445,1380872447317⟩
  | 53 => ⟨20,261,32982406688616,198148815616,212071353919306,1205962027749⟩
  | 54 => ⟨21,263,32910713462777,297714668499,144077566949646,1182811941336⟩
  | 55 => ⟨21,264,32212919294596,361806564226,123811085585488,1031813907422⟩
  | 56 => ⟨21,265,31512027603190,437138916699,100116534514584,849842972951⟩
  | 57 => ⟨21,266,30808382209862,525066839478,86176111041604,739764178605⟩
  | 58 => ⟨21,266,30808382209862,525066839478,69813839928962,607568165708⟩
  | 59 => ⟨21,267,30102323442459,626988833160,60152455555566,527825501167⟩
  | 60 => ⟨21,267,30102323442459,626988833160,48771188522383,432290743206⟩
  | 61 => ⟨21,267,30102323442459,626988833160,42026808345591,374760792457⟩
  | 62 => ⟨21,268,29394188370544,744326236502,34055977450284,305868967699⟩
  | 63 => ⟨21,268,29394188370544,744326236502,29309795263104,264416722479⟩
  | 64 => ⟨21,268,29394188370544,744326236502,23674579372285,214716944002⟩
  | 65 => ⟨21,268,29394188370544,744326236502,20301571325924,184714766153⟩
  | 66 => ⟨21,268,29394188370544,744326236502,16266303774654,148568888185⟩
  | 67 => ⟨21,268,29394188370544,744326236502,13825915463348,126573897016⟩
  | 68 => ⟨21,268,29394188370544,744326236502,10862756780546,99729134623⟩
  | 69 => ⟨21,268,29394188370544,744326236502,9030421556860,83052601175⟩
  | 70 => ⟨21,268,29394188370544,744326236502,6723414315913,61972481107⟩
  | 71 => ⟨21,268,29394188370544,744326236502,5204124196802,48038822778⟩
  | 72 => ⟨21,269,28684311109376,878499712377,3001332230617,27765447785⟩
  | 73 => ⟨21,269,28684311109376,878499712377,1963810381410,18186219023⟩
  | 74 => ⟨21,269,28684311109376,878499712377,1341118330346,12427439317⟩
  | 75 => ⟨21,269,28684311109376,878499712377,932701562560,8646405724⟩
  | 76 => ⟨21,269,28684311109376,878499712377,654172498221,6066066640⟩
  | _ => ⟨0,0,0,0,0,0⟩

def useful (i : ℕ) : Prop :=
  i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 20 ∨ i = 21

instance (i : ℕ) : Decidable (useful i) := by unfold useful; infer_instance

def Bid.sound (s : Bid) (z : Datum) (w p : ℕ) : Prop :=
  0 < w ∧ 0 < s.k ∧ 101611*10^8+s.d < s.a ∧
  8192*10^24 ≤ w*10^24+4*s.k*w*s.d ∧
  (w+16384)*z.error*10^15+w*(101611*10^8+s.d+s.b)*10^12+w*s.a*p*10^6+w*s.k*z.sigma^2
    ≤ w*z.mass*10^18+w*(101611*10^8+s.d)*p*10^6

instance (s : Bid) (z : Datum) (w p : ℕ) : Decidable (s.sound z w p) := by
  unfold Bid.sound
  infer_instance

def bidValid (i : ℕ) : Prop :=
  useful (bid i).row ∧ (bid i).row < 38 ∧
    (datum (bid i).row).q = qOf i ∧
    (bid i).sound (datum (bid i).row) (wOf i) (ppm i)

instance (i : ℕ) : Decidable (bidValid i) := by unfold bidValid; infer_instance

set_option maxHeartbeats 12000000 in
theorem bids_correct : ∀ i < 77, bidValid i := by decide +kernel

def Bid.slope (s : Bid) : ℝ := (s.a:ℝ)/10^12
def Bid.offset (s : Bid) : ℝ := (s.b:ℝ)/10^12
def Bid.penalty (s : Bid) : ℝ := (s.k:ℝ)/10^12
def Bid.extra (s : Bid) : ℝ := (s.d:ℝ)/10^12

theorem Bid.prices {s : Bid} {z : Datum} {w p : ℕ} (hs : s.sound z w p) :
    0 < w ∧ 0 < s.penalty ∧ 101611/10000+s.extra < s.slope ∧
    8192/(w:ℝ)-1 ≤ 4*s.penalty*s.extra ∧
    (101611/10000+s.extra)*(1-(p:ℝ)/10^6)+s.slope*(p/10^6)+s.offset+
      s.penalty*z.variance+8192/(w:ℝ)*z.reserve ≤ z.mean := by
  obtain ⟨hw,hk,ha,hd,h⟩ := hs
  have hp : (0:ℝ) < w := Nat.cast_pos.mpr hw
  refine ⟨hw,by unfold penalty; positivity,?_,?_,?_⟩
  · have ha' : (101611:ℝ)*10^8+s.d < s.a := by exact_mod_cast ha
    rw [extra,slope]
    linarith only [ha']
  · have hd' : (8192:ℝ)*10^24 ≤ (w:ℝ)*10^24+4*(s.k:ℝ)*w*s.d := by exact_mod_cast hd
    rw [penalty,extra]
    field_simp
    linarith only [hd']
  have h' : ((w:ℝ)+16384)*z.error*10^15+w*(101611*10^8+(s.d:ℝ)+s.b)*10^12+
      w*(s.a:ℝ)*p*10^6+w*(s.k:ℝ)*(z.sigma:ℝ)^2 ≤
      w*(z.mass:ℝ)*10^18+w*(101611*10^8+(s.d:ℝ))*p*10^6 := by exact_mod_cast h
  rw [extra,slope,offset,penalty,Datum.variance,Datum.reserve,Datum.mean]
  field_simp
  linarith only [h']

#print axioms bids_correct
#print axioms Bid.prices

def Upper (z : Datum) (s : Bid) : Prop :=
  ∀ A ⊆ indices z.q, ∑ i ∈ A, z.avg i ≤ s.slope*A.card+s.offset*(indices z.q).card

def Compact : Prop :=
  (∀ j, useful j → (datum j).initial ∧ Noise (datum j)) ∧
    ∀ i < 77, Upper (datum (bid i).row) (bid i)

theorem project {z : Datum} {w p : ℕ} {s : Bid} (hq : 37 ≤ z.q)
    (hs : s.sound z w p) (hu : Upper z s)
    (hm : (indices z.q).card*z.mean ≤ ∑ u ∈ indices z.q, z.avg u)
    (hv : Noise z) (hfail0 : ∀ y : ℕ, ¬Calendar.Pass y → z.F y ≤ 101611/10000) :
    ∃ A : Finset ℕ, 3^(z.q-37)*p ≤ 1000000*A.card ∧
      ∀ y ∈ A, y < 3^z.q ∧ y % 3^37 = Opening.address ∧ Opening.toll Calendar.Pass z.q w y := by
  classical
  let S := indices z.q
  let P (i : ℕ) := Opening.toll Calendar.Pass z.q w (site i)
  let J : ℝ := 8192/w
  obtain ⟨hw,hl,ha,hd,hprice⟩ := s.prices hs
  have hw' : (0:ℝ) < w := Nat.cast_pos.mpr hw
  have hj0 : 0 ≤ J := by unfold J; positivity
  obtain ⟨X,R,e,r,he,her,h⟩ := hv
  have bad : ∀ i ∈ S, ¬P i → z.avg i ≤ 101611/10000+s.extra+s.penalty*e i+J*r i := by
    intro i hi hp
    let m := lifts z.q
    let B := (range m).filter (fun v => ¬Calendar.Pass (site i+3^z.q*v))
    have hbad : w*m < 8192*B.card := lt_of_not_ge hp
    have hn : 0 < B.card := by omega
    have hbad' : (w:ℝ)*m < 8192*B.card := by exact_mod_cast hbad
    have hJ : (m:ℝ) ≤ J*B.card := by
      rw [show J = 8192/(w:ℝ) from rfl,div_mul_eq_mul_div, le_div_iff₀ hw',mul_comm]
      exact hbad'.le
    obtain ⟨_,_,hx,hx2,hr0,hpnt⟩ := h i hi
    refine cell_bound (m:=m) (B:=B) (μ:=z.avg i) (X:=X i) (R:=R i) (by unfold m lifts; positivity)
      (filter_subset _ _) hn hJ hl hd hx hx2 (fun v hv => (hpnt v hv).1) hr0 ?_
    intro v hv
    obtain ⟨hv,hfail⟩ := mem_filter.mp hv
    exact (hpnt v hv).2.trans (hfail0 _ hfail)
  have hc := coarse_bound (S:=S) (P:=P) (e:=e) (r:=r)
    hj0 hl ha (fun i hi => (h i hi).1) (fun i hi => (h i hi).2.1) he her bad
    (hu _ (filter_subset _ _)) hm hprice
  refine ⟨(S.filter P).image site,?_,?_⟩
  · rw [card_image_of_injective _ site_inj]
    rw [← mul_div_assoc,div_le_iff₀ (by norm_num),show (10:ℝ)^6 = 1000000 by norm_num,
      mul_comm _ (1000000:ℝ)] at hc
    have hnat : S.card*p ≤ 1000000*(S.filter P).card := by exact_mod_cast hc
    simpa only [S,indices,card_range] using hnat
  intro y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  obtain ⟨hi,hp⟩ := mem_filter.mp hi
  exact ⟨(site_mem hq hi).1,(site_mem hq hi).2,hp⟩

theorem offer {j w p : ℕ} {s : Bid} (hj : j < 38)
    (hq : 37 ≤ (datum j).q) (hr : (datum j).q ≤ 1560)
    (hs : s.sound (datum j) w p) (hu : Upper (datum j) s)
    (hm : (datum j).initial) (hv : Noise (datum j)) :
    let q := (datum j).q
    ∃ A : Finset ℕ, 3^(q-37)*p ≤ 1000000*A.card ∧
      ∀ z ∈ A, z < 3^q ∧ z % 3^37 = Opening.address ∧ Opening.toll Calendar.Pass q w z := by
  apply project hq hs hu (averaged_lower j hj hq hr hm) hv
  intro y hy
  exact le_of_not_ge fun hpass => hy (datum_pass j hj (z:=y) hpass)

def Three (good : ℕ → Prop) : Prop :=
  ∀ i : ℕ, i = 50 ∨ i = 53 ∨ i = 61 →
    ∃ A : Finset ℕ, 3^(qOf i - 37) * ppm i ≤ 1000000 * A.card ∧
      ∀ z ∈ A, z < 3^(qOf i) ∧ z % 3^37 = Opening.address ∧
        Opening.toll good (qOf i) (wOf i) z

def TrioRows : Prop :=
  ∀ j : ℕ, j = 20 ∨ j = 21 → (datum j).initial ∧ Noise (datum j)

theorem trio (h : TrioRows)
    (u : ∀ i : ℕ, i = 50 ∨ i = 53 ∨ i = 61 → Upper (datum (bid i).row) (bid i)) :
    Three Calendar.Pass := by
  intro i hi
  have hs : (bid i).row = 20 ∨ (bid i).row = 21 := by
    rcases hi with h|h|h <;> rw [h] <;> decide +kernel
  have hk : i < 77 := by omega
  obtain ⟨_,hj,hq,hp⟩ := bids_correct i hk
  obtain ⟨hl,hr,_⟩ := fee_spec hk
  rw [← hq] at hl hr ⊢
  exact offer hj hl hr hp (u i hi) (h _ hs).1 (h _ hs).2

#print axioms trio

theorem bank_feed (h : Compact) : Feed Calendar.Pass := by
  intro i hi
  obtain ⟨hu,hj,hq,hs⟩ := bids_correct i hi
  obtain ⟨hl,hr,_⟩ := fee_spec hi
  rw [← hq] at hl hr ⊢
  exact offer hj hl hr hs (h.2 i hi) (h.1 _ hu).1 (h.1 _ hu).2

#print axioms offer
#print axioms bank_feed

end
end CollatzLocal.Narrow.DensityRoute.Port.Seed
end
