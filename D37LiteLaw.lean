module
public import D37LiteProfile
public import D37LiteSeed

/-! Reflecting the deficit mesh exactly at the central quantile. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Lite

open Finset _root_.CollatzLocal.Narrow.LiftReplay Gauss

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

variable {i q R C : ℕ} {G : Finset ℕ}

private theorem mirror_cdf (hi : i ≤ 6144) :
    cdf (6 - ((6144-i:ℕ) : ℝ)/512) = 1 - cdf (6 - (i:ℝ)/512) := by
  rw [← cdf_neg,Nat.cast_sub hi]
  congr 1
  push_cast
  ring

private theorem compare_pow {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 < c)
    (h : a^65536*c ≤ b^65536*c) : a ≤ b :=
  le_of_pow_le_pow_left₀ (by decide : 65536 ≠ (0:ℕ)) hb ((mul_le_mul_iff_left₀ hc).mp h)

theorem reflect_up (hi : i ≤ 6144) (h : Deficit G q R C (Normal.upper i)) :
    Success G q R C (Normal.upper (6144-i)) := by
  intro a ha
  let x := bad G q R C a
  let n : ℕ := 3^(q+R-1)
  have hs : x ≤ n := bad_le ..
  have hx : (x:ℝ)^65536 * 2^(Normal.upper i) ≤ (n:ℝ)^65536 := by exact_mod_cast h a ha
  have hn : (x:ℝ) ≤ (n:ℝ)*cdf (6 - (i:ℝ)/512) := by
    refine compare_pow (mul_nonneg (by positivity) (cdf_pos _).le)
      (by positivity : (0:ℝ) < 2^(Normal.upper i)) (hx.trans ?_)
    rw [mul_pow,mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (Normal.normal_table (by omega : i < 15325)).2
  have hh : (n:ℝ)*cdf (6 - ((6144-i:ℕ):ℝ)/512) ≤ ((n-x:ℕ):ℝ) := by
    rw [mirror_cdf hi,Nat.cast_sub hs,mul_sub,mul_one]
    exact sub_le_sub_left hn _
  have hfinal : (n:ℝ)^65536 ≤ ((n-x:ℕ):ℝ)^65536 * 2^(Normal.upper (6144-i)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg (by positivity) (cdf_pos _).le) hh 65536) (by positivity))
    rw [mul_pow,mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (Normal.normal_table (by omega : 6144-i < 15325)).2
  change n^65536 ≤ (n-x)^65536 * 2^(Normal.upper (6144-i))
  exact_mod_cast hfinal

theorem reflect_down (hi : i ≤ 6144) (h : Success G q R C (Normal.lower i)) :
    Deficit G q R C (Normal.lower (6144-i)) := by
  intro a ha
  let x := bad G q R C a
  let n : ℕ := 3^(q+R-1)
  have hs : x ≤ n := bad_le ..
  have hx : (n:ℝ)^65536 ≤ ((n-x:ℕ):ℝ)^65536 * 2^(Normal.lower i) := by
    have h₀ : n^65536 ≤ (n-x)^65536 * 2^(Normal.lower i) := h a ha
    exact_mod_cast h₀
  have hn : (n:ℝ)*cdf (6 - (i:ℝ)/512) ≤ ((n-x:ℕ):ℝ) := by
    refine compare_pow (by positivity)
      (by positivity : (0:ℝ) < 2^(Normal.lower i)) (le_trans ?_ hx)
    rw [mul_pow,mul_assoc]
    exact mul_le_of_le_one_right (by positivity) (Normal.normal_table (by omega : i < 15325)).1
  have hh : (x:ℝ) ≤ (n:ℝ)*cdf (6 - ((6144-i:ℕ):ℝ)/512) := by
    rw [mirror_cdf hi,mul_sub,mul_one]
    rw [Nat.cast_sub hs] at hn
    linarith only [hn]
  have hfinal : (x:ℝ)^65536 * 2^(Normal.lower (6144-i)) ≤ (n:ℝ)^65536 := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hh 65536) (by positivity)) ?_
    rw [mul_pow,mul_assoc]
    exact mul_le_of_le_one_right (by positivity) (Normal.normal_table (by omega : 6144-i < 15325)).1
  change x^65536 * 2^(Normal.lower (6144-i)) ≤ n^65536
  exact_mod_cast hfinal

private theorem transfer_low {X M w P T A g : ℕ} (hX : X ≤ M) (hM : 0 < M)
    (hw : 0 < w) (hp : P * 2 ^ T ≤ M ^ w)
    (h : X ^ (w - 1) * M * 2 ^ g ≤ P * 2 ^ A) :
    X ^ (w - 1) * 2 ^ (T + g - A) ≤ M ^ (w - 1) := by
  rcases le_total (T + g) A with hlt | hle
  · rw [Nat.sub_eq_zero_of_le hlt, pow_zero, mul_one]
    exact Nat.pow_le_pow_left hX _
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < M * 2 ^ A)
  calc
    _ = X ^ (w - 1) * M * 2 ^ (T + g - A + A) := by rw [pow_add]; ring
    _ = X ^ (w - 1) * M * 2 ^ g * 2 ^ T := by
      rw [Nat.sub_add_cancel hle, add_comm T g, pow_add, ← mul_assoc]
    _ ≤ P * 2 ^ A * 2 ^ T := Nat.mul_le_mul_right _ h
    _ = P * 2 ^ T * 2 ^ A := by rw [mul_right_comm]
    _ ≤ M ^ w * 2 ^ A := Nat.mul_le_mul_right _ hp
    _ = _ := by rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hw]

private theorem transport {X Y x y m w e f : ℕ}
    (hx : X ≤ m * x) (hy : m * y ≤ Y) (h : x ^ w * 2 ^ e ≤ y ^ w * 2 ^ f) :
    X ^ w * 2 ^ e ≤ Y ^ w * 2 ^ f := by
  calc
    _ ≤ (m * x) ^ w * 2 ^ e := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hx _)
    _ = m ^ w * (x ^ w * 2 ^ e) := by rw [mul_pow, mul_assoc]
    _ ≤ m ^ w * (y ^ w * 2 ^ f) := Nat.mul_le_mul_left _ h
    _ = (m * y) ^ w * 2 ^ f := by rw [mul_pow, mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hy _)

private theorem transport_one {X Y x y m w e : ℕ} (hx : X ≤ m * x)
    (hy : m * y ≤ Y) (h : x ^ w * 2 ^ e ≤ y ^ w) :
    X ^ w * 2 ^ e ≤ Y ^ w := by
  simpa only [pow_zero, mul_one] using
    transport (f := 0) hx hy (show x ^ w * 2 ^ e ≤ y ^ w * 2 ^ 0 by simpa using h)

private theorem trit_split {q R r : ℕ} (hq : 0 < q) :
    3 ^ (q + (R + r) - 1) = 3 ^ r * 3 ^ (q + R - 1) := by
  rw [show q + (R + r) - 1 = r + (q + R - 1) by omega, pow_add]

private theorem into_success {M U Y g V A w : ℕ} (hM : M ≤ U * 2 ^ V)
    (hw : 0 < w) (ha : A ≤ V)
    (h : U ^ w * 2 ^ g ≤ Y ^ w ∨ U ^ (w - 1) * M * 2 ^ g ≤ Y ^ w * 2 ^ A) :
    M ^ w * 2 ^ g ≤ Y ^ w * 2 ^ (V * w) := by
  rcases h with h₁ | h₂
  · calc
      _ ≤ (U * 2 ^ V) ^ w * 2 ^ g := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hM _)
      _ = U ^ w * 2 ^ g * 2 ^ (V * w) := by rw [mul_pow, ← pow_mul (2 : ℕ), mul_right_comm]
      _ ≤ _ := Nat.mul_le_mul_right _ h₁
  calc
    _ = M ^ (w - 1) * M * 2 ^ g := by rw [← pow_succ, Nat.sub_add_cancel hw]
    _ ≤ (U * 2 ^ V) ^ (w - 1) * M * 2 ^ g :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hM _))
    _ = U ^ (w - 1) * M * 2 ^ g * 2 ^ (V * (w - 1)) := by
      rw [mul_pow, ← pow_mul (2 : ℕ)]
      ring
    _ ≤ Y ^ w * 2 ^ A * 2 ^ (V * (w - 1)) := Nat.mul_le_mul_right _ h₂
    _ = Y ^ w * 2 ^ (A + V * (w - 1)) := by rw [pow_add, mul_assoc]
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_right (by decide)
      have he : V * (w - 1) + V = V * w := by
        rw [← Nat.mul_succ, show (w - 1).succ = w by omega]
      omega


open scoped Pointwise

variable {p k b d x j h : ℕ} {v : ℕ → ℕ}

private theorem outward {idx : ℕ} (geo : Encoded p) (hp : Proper p) (hq : 0 < q)
    (ho : q + R = old p) (hi : idx < 8192)
    (prev : ∀ t, clock p t ≤ C ∧ Deficit G q R (C - clock p t) (v (slot p t))) :
    Growth G q (R+degree p) C (model p).mass
      ((model p).total (fun t => v (slot p t)) + meshData.gain (model p) idx)
      (Normal.lower idx) := by
  intro i hi'
  let n := q + R
  let r := degree p
  let M := (3 ^ (n - 1)) ^ 65536
  obtain ⟨z,hz,hbad⟩ := worst_slice G hq R C r i
  let U := slice G q R C r i z
  let f (j : ℕ) := outCount n r (clock p j) i z U ^ 65536
  have hv (j : ℕ) (_hj : j < 5) : f j * 2 ^ v (slot p j) ≤ M := by
    obtain ⟨hcost,hold⟩ := prev j
    have hg := out_small hold r (clock p j) i z
    rw [Nat.sub_add_cancel hcost] at hg
    exact hg
  have hprod := (model p).product_le (v:=fun t => v (slot p t)) hv
  have hsub : U ⊆ range (3 ^ (n - 1)) := slice_subset G q R C r i z
  have hu : U.card ^ 65536 ≤ M :=
    Nat.pow_le_pow_left ((card_le_card hsub).trans_eq (card_range _)) _
  have hd : bad G q (R+r) C i ^ 65536 ≤ (3 ^ r) ^ 65536 * U.card ^ 65536 := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left hbad _
  have ht : (3 ^ r) ^ 65536 * M ≤ (3 ^ (q + (R+r) - 1)) ^ 65536 := by
    rw [trit_split hq,mul_pow]
  obtain ⟨y,hy,hs⟩ := single geo ho hi' hz
  let T (j : ℕ) := masks n r (clock p j) i z (y j)
  have hlen : 0 < ((model p).copies T).length := by
    rw [Profile.copies_length]; exact mass_pos hp
  have he := Single.many (s:=meshData) (p:=model p) (n:=n)
    (B:=(model p).copies T) hs hlen (embedded n U) (i:=idx) hi
  dsimp only at he
  rw [Profile.copies_product, Profile.copies_length, embedded_card (n:=n) hsub] at he
  have hc := (model p).product_mono (fun t => Nat.pow_le_pow_left
    (out_translate (r:=r) (L:=clock p t) (i:=i) (a:=z)
      (by unfold n; omega : 0 < n) (hy t) U) 65536)
  rcases he.imp (fun h₁ => h₁.trans hc) (fun h₂ => h₂.trans (Nat.mul_le_mul_right _ hc))
      with hlo | hlo
  · left
    apply transport_one hd ht
    rw [pow_add, mul_comm (2 ^ (model p).total _), ← mul_assoc]
    exact (Nat.mul_le_mul_right _ hlo).trans hprod
  · right
    exact transport_one hd ht (transfer_low hu (by unfold M; positivity) (mass_pos hp) hprod hlo)


private theorem pile_one {i n z : ℕ} {y : ℕ → ℕ} (hs : terms p = 1) :
    pile p n i z y = (model p).mass • masks n (degree p) (clock p 0) i z (y 0) := by
  unfold pile
  simp [Profile.copies,Profile.mass,Profile.total,model,num,hs,List.sum_replicate]

private theorem opposite {n i z V : ℕ} (geo : Encoded p)
    (ho : n = old p) (hn : 0 < n) (hp : Proper p) (ht : terms p = 1)
    (hi : i=1 ∨ i=2) (hz : z < 3^(degree p)) (hj : j < 8192)
    (hg : Normal.upper j + 1 < V) :
    ∃ y, (y = 1 ∨ y = 2) ∧ ∀ Y ⊆ range (3^(n-1)),
      (3^(n-1))^65536 ≤ Y.card^65536 * 2^V →
      ((3^(n-1))^65536)^(model p).mass * 2^meshData.gain (model p) j ≤
      ((inSet n (degree p) (clock p 0) i z y Y).card^65536)^(model p).mass *
        2^(V*(model p).mass) := by
  obtain ⟨y,hy,hs⟩ := single geo ho hi hz
  rw [pile_one ht] at hs
  refine ⟨y 0,hy 0,?_⟩
  intro Y hY hbound
  let T := masks n (degree p) (clock p 0) i z (y 0)
  let Z := normalized n (clock p 0) Y
  let L := List.replicate (model p).mass (-T)
  have he : Single meshData (model p) n L.sum := by
    unfold L
    have neg_eq (k : ℕ) : k • (-T) = -(k • T) := by
      induction k with
      | zero =>
        rw [zero_smul,zero_smul]
        ext t
        simp [mem_zero]
      | succ k ih => rw [succ_nsmul,succ_nsmul,ih,neg_add]
    rw [List.sum_replicate,neg_eq]
    exact hs.neg
  have hr := he.many (show 0 < L.length by
    simpa only [L,List.length_replicate] using mass_pos hp) Z (i:=j) hj
  simp only [L, List.map_replicate, List.prod_replicate, List.length_replicate,
    pow_swap, Z, normalized_card (n:=n) hY] at hr
  have hb := into_success hbound (mass_pos hp)
    ((ordered j hj).trans (by omega : Normal.upper j ≤ V)) hr
  exact hb.trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (Nat.pow_le_pow_left (in_translate hn
      (degree p) (clock p 0) i z (y 0) Y) _) _))

private theorem inward {V : ℕ} (geo : Encoded p) (hp : Proper p)
    (ht : terms p = 1) (hq : 0 < q) (ho : q + R = old p)
    (hj : j < 8192) (hg : Normal.upper j + 1 < V)
    (hc : clock p 0 ≤ C) (hs : Success G q R (C-clock p 0) V) :
    Boost G q (R + degree p) C (model p).mass (meshData.gain (model p) j) V := by
  classical
  intro i hi
  let n := q+R
  let r := degree p
  let c := C-clock p 0
  let N := 3^(n-1)
  obtain ⟨z,hz,hbad⟩ := worst_slice G hq R C r i
  obtain ⟨y,hy,hstep⟩ := opposite geo ho (by omega) hp ht hi hz hj hg
  let Y := range N \ LiftReplay.failures G q R c y
  have hfail : LiftReplay.failures G q R c y ⊆ range N :=
    by unfold LiftReplay.failures; exact filter_subset _ _
  have hcard := card_sdiff_of_subset hfail
  rw [card_range] at hcard
  have hsize : N^65536 ≤ Y.card^65536 * 2^V := by
    unfold Y
    rw [hcard]
    exact hs y hy
  have hn := hstep Y sdiff_subset hsize
  have h₁ := old_success G q R c r (clock p 0) i z y
  rw [show c+clock p 0 = C from Nat.sub_add_cancel hc] at h₁
  have h₂ : 3^r * (inSet n r (clock p 0) i z y Y).card ≤
      LiftReplay.success G q (R+r) C i := by
    unfold LiftReplay.success
    rw [trit_split hq]
    refine (Nat.mul_le_mul_left _ h₁).trans ?_
    rw [Nat.mul_sub]
    exact Nat.sub_le_sub_left hbad _
  have hlo : (3^(q+(R+r)-1))^65536 ≤ (3^r)^65536 * N^65536 := by
    rw [trit_split hq,mul_pow]
  have hhi := Nat.pow_le_pow_left h₂ 65536
  rw [mul_pow] at hhi
  exact transport (w:=(model p).mass) (e:=meshData.gain (model p) j)
    (f:=V * (model p).mass) hlo hhi hn

theorem law (geo : Encoded p) (hp : Proper p) (G : Finset ℕ) (q : ℕ) :
    Law (Opening.Cell G q) q p := by
  intro k b d x i j v ho hk hx _hi hj prev test
  let R := 13 * (k-rank p)
  let L := 78*k+12*b
  have hr : 13*k = R + degree p := by unfold R degree; omega
  have before (t : ℕ) : clock p t ≤ L ∧
      Deficit G (q+50) R (L - clock p t) (v (slot p t)) := by
    obtain ⟨h1,h2⟩ := prev (slot p t) (component hp _)
    have h₁ : clock p t ≤ L := by unfold clock L; omega
    have h₂ : L - clock p t = 78*(k-rank p) + 12*(b-lag p (slot p t)) := by
      unfold clock L
      omega
    rw [h₂]
    exact ⟨h₁,h2⟩
  change Deficit G (q+50) (13*k) L d
  rw [hr]
  have hq : 0 < q+50 := by omega
  split at test
  · rename_i ht
    simp only [reflected,Bool.and_eq_true,decide_eq_true_eq] at test
    obtain ⟨⟨⟨⟨⟨⟨hx',hi⟩,hv⟩,_⟩,hgap⟩,hpay⟩,hd⟩ := test
    obtain ⟨hc,hprev⟩ := before 0
    rw [show slot p 0 = 0 by simp [slot]] at hprev
    have hs := reflect_up hi (hprev.weaken hv.le)
    have hb := inward geo hp ht hq ho.symm hj hgap hc hs
    refine Deficit.weaken (reflect_down hx' (hb.apply (mass_pos hp) ?_)) hd
    rw [mass_eq hp]
    change Normal.upper (6144-i) * mass p ≤
      Normal.lower x * mass p + (Normal.lower j - Normal.upper (j-shift p) - 2)
    omega
  · simp only [price,Bool.and_eq_true,decide_eq_true_eq] at test
    have hg := outward geo hp hq ho.symm hx before
    refine hg.apply (by rw [mass_eq hp]; exact hp.2.2.1) test.1 ?_
    rw [mass_eq hp,weighted hp v]
    change mass p * d ≤ wsum p v (terms p) +
      (Normal.lower x - Normal.upper (x-shift p) - 2)
    omega

def Geometry : Prop := ∀ i : ℕ, 1 ≤ i → i ≤ 133 → Encoded (profile i)

theorem laws (geo : Geometry) (G : Finset ℕ) (q : ℕ) :
    ∀ t < 512, Law (Opening.Cell G q) q (profile t) := by
  intro t ht
  refine law ?_ (proper_of_legal (legal_profile ht)) G q
  obtain ⟨i,hi,hi',he⟩ := profile_range t
  rw [he]
  exact geo i hi hi'

#print axioms reflect_up
#print axioms reflect_down
#print axioms outward
#print axioms inward
#print axioms law
#print axioms laws

end CollatzLocal.Narrow.DensityRoute.Port.Lite
end
