module

public import D37SeedPrice
public import D37SeedTiny
public import D37SeedWordAll
public import D37SeedLane

/-! Every valid numerator clears in its own packed lane. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Peel
open Finset FourRoute CollatzPosDens CollatzPosDens.Level.FixedTime

set_option maxHeartbeats 2800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 5000

def trailing (r n : ℕ) := n &&& (2^r - n)

theorem odd_tag {r n : ℕ} (ho : n%2 = 1) (hn : n < 2^r) : trailing r n = 1 := by
  have hr : 0 < r := by
    by_contra! h
    rw [show r=0 from by omega,pow_zero] at hn
    omega
  obtain ⟨m,rfl⟩ : ∃ m, n=m+1 := ⟨n-1,by omega⟩
  have hm : m%2=0 := by omega
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [trailing,Nat.testBit_and,Nat.testBit_two_pow_sub_succ (by omega : m < 2^r)]
  cases i with
  | zero => simp only [Nat.testBit_zero,ho,hm,decide_eq_true hr]; decide
  | succ i =>
    rw [Nat.testBit_succ,Nat.testBit_succ,Nat.testBit_succ,show (m+1)/2 = m/2 by omega]
    simp only [show (1:ℕ)/2=0 from rfl,Nat.zero_testBit]
    cases (m/2).testBit i <;> simp

theorem even_tag (r n : ℕ) : trailing (r+1) (n*2) = trailing r n * 2 := by
  have e : (n &&& (2^r-n)) <<< 1 = n <<< 1 &&& ((2^r-n) <<< 1) :=
    Nat.shiftLeft_and_distrib
  simp only [Nat.shiftLeft_eq,pow_one,Nat.sub_mul] at e
  rw [trailing,trailing,pow_succ,e]

theorem num_pos (v : BWord) (h : 0 < ones v) : 0 < classNum v := by
  induction v with
  | nil => simp [ones] at h
  | cons b v ih =>
    cases b
    · exact ih (by simpa [ones] using h)
    rw [classNum]
    positivity

theorem remove_last {j r : ℕ} (v : BWord) (ho : ones v = j+1)
    (hm : classNum v < 2^r) :
    ∃ w : BWord, ones w = j ∧
      classNum v = classNum w + 3^j*trailing r (classNum v) := by
  induction v using List.reverseRecOn generalizing r with
  | nil => simp [ones] at ho
  | append_singleton v b ih =>
    cases b
    · have hv : ones v = j+1 := by simpa [ones] using ho
      have hv' := num_pos v (by omega)
      simp only [classNum_snoc,Bool.false_eq_true,ite_false,Nat.add_zero] at hm
      cases r with
      | zero => rw [pow_zero] at hm; omega
      | succ r =>
        rw [pow_succ] at hm
        obtain ⟨w,hw,he⟩ := ih hv (by omega : classNum v < 2^r)
        refine ⟨w++[false],by simpa [ones] using hw,?_⟩
        simp only [classNum_snoc,Bool.false_eq_true,ite_false,Nat.add_zero,even_tag]
        linarith only [he]
    have hv : ones v = j := by simpa [ones] using ho
    have hodd : classNum (v++[true]) % 2 = 1 := by
      rw [classNum_snoc,ite_eq_left rfl,Nat.add_mod,Nat.mul_mod_left,Nat.pow_mod]
      simp
    refine ⟨v++[false],by simpa [ones] using hv,?_⟩
    rw [odd_tag hodd hm,classNum_snoc,classNum_snoc]
    unfold ones at hv
    simp [hv]

theorem erases {j : ℕ} {v : BWord} (ho : ones v = j) (ht : classNum v < L) :
    erase j (classNum v) = 0 := by
  induction j generalizing v with
  | zero =>
    have h := Tiny.max_gain ho.le
    simp only [pow_zero,mul_one] at h
    rw [erase]
    omega
  | succ j ih =>
    obtain ⟨w,hw,he⟩ := remove_last (r:=195) v ho (ht.trans LH)
    have hlt : classNum w < L := by omega
    have hh : shrink j (classNum v) = classNum w := by
      have e : H+classNum v-3^j*(classNum v &&& (H-classNum v)) = H+classNum w := by
        change H+classNum v-3^j*trailing 195 (classNum v) = _
        omega
      rw [shrink,e,L,Nat.and_two_pow_sub_one_eq_mod,Nat.add_mod,
        show H%2^132 = 0 by decide +kernel,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (show classNum w < 2^132 from hlt)]
    rw [erase,hh]
    exact ih hw hlt

#print axioms remove_last
#print axioms erases

def step (j : ℕ) := 3^min j 37
def M : ℕ := 3^37

structure Span (j n a d s p : ℕ) : Prop where
  unit : 0 < d
  residue : a % d = Tiny.T % d
  left : a+8192*3^j ≤ Tiny.X+d
  right : Tiny.X+Tiny.R < a+d*n
  size : a+d*(n-1) < L
  stride : d*s=M
  limit : p ≤ 41
  ceiling : p=mask j

def Listed (j : ℕ) : Prop :=
  Span j (cfg j).n (cfg j).a (step j) (cfg j).s (cfg j).p

theorem registered {j : ℕ} (hj : 30 ≤ j) (hu : j < 39) :
    Listed j ∧ works j = true := by
  have ready : ∀ j < 39, 30 ≤ j →
      let c := cfg j
      0 < step j ∧ c.a % step j = Tiny.T % step j ∧
      c.a+8192*3^j ≤ Tiny.X+step j ∧ Tiny.X+Tiny.R < c.a+step j*c.n ∧
      c.a+step j*(c.n-1) < L ∧ step j*c.s=M ∧ c.p ≤ 41 ∧ c.p=mask j := by
    decide +kernel
  obtain ⟨hu0,hr,ha,hb,hc,hs,hp,hp'⟩ := ready j hu hj
  refine ⟨⟨hu0,hr,ha,hb,hc,hs,hp,hp'⟩,?_⟩
  have cases : j=30 ∨ j=31 ∨ j=32 ∨ j=33 ∨ j=34 ∨ j=35 ∨ j=36 ∨ j=37 ∨ j=38 := by omega
  rcases cases with h|h|h|h|h|h|h|h|h <;> rw [h]
  · exact rank30
  · exact rank31
  · exact rank32
  · exact rank33
  · exact rank34
  · exact rank35
  · exact rank36
  · exact rank37
  exact rank38

variable {j n a d s p i : ℕ}

theorem Span.each (q : Span j n a d s p) (hi : i < n) : a+d*i < L :=
  lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left d (show i ≤ n-1 by omega)) a) q.size

theorem Span.starts (q : Span j n a d s p) {c : ℕ}
    (hm : c ≡ Tiny.T [MOD d]) (hl : Tiny.X < c+8192*3^j) :
    ∃ i, c = a+d*i := by
  have h : c ≡ a [MOD d] := hm.trans (show a ≡ Tiny.T [MOD d] from q.residue).symm
  have hle : a ≤ c := by
    by_contra! hlt
    have hd := Nat.le_of_dvd (by omega : 0 < a-c) h.dvd'
    have := q.left
    omega
  obtain ⟨i,hi⟩ := h.symm.dvd'
  exact ⟨i,by omega⟩

theorem Span.within (q : Span j n a d s p) (hi : a+d*i ≤ Tiny.X+Tiny.R) : i < n := by
  by_contra! h
  exact (not_lt.mpr ((Nat.add_le_add_left (Nat.mul_le_mul_left d h) a).trans hi)) q.right

def tick (v u : BWord) := (classNum u-classNum v)/M

theorem tick_ok {u v : BWord}
    (hu : u.length = 131) (hv : v.length = 131) (hle : classNum v ≤ classNum u)
    (hres : (classNum u:ResidueGroup 37) = ↑(classNum v))
    (hdiam : (boff u:ℝ) < (boff v:ℝ) + 1/2^67) :
    tick v u < 41 ∧ classNum u = classNum v + M*tick v u := by
  have hm : classNum v ≡ classNum u [MOD M] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp hres.symm
  have he : M*tick v u = classNum u-classNum v := Nat.mul_div_cancel' hm.dvd'
  have h : (classNum u:ℝ) < (classNum v:ℝ) + 2^64 := by
    rw [Tiny.class_real,Tiny.class_real,hu,hv]
    linarith only [hdiam]
  have hh : classNum u < classNum v + 2^64 := by exact_mod_cast h
  constructor
  · by_contra! hlt
    have hlow := Nat.mul_le_mul_left M hlt
    have ht : 2^64 < M*41 := by decide +kernel
    omega
  omega

theorem Span.live (q : Span j n a d s p) (t : test n j a d s p = true)
    (hj : j ≤ 38) (hi : i < n) {A : Finset BWord} {v : BWord}
    (ha : ∀ u ∈ A, u.length = 131 ∧ ones u = j ∧
      classNum u ≤ Tiny.X+Tiny.R ∧ tick v u < 41 ∧
      classNum u = a+d*(s*tick v u+i)) :
    A.card ≤ p := by
  let C := A.image (tick v)
  have hinj : Set.InjOn (tick v) ↑A := by
    intro u hu w hw he
    obtain ⟨h1,h2,_,_,h3⟩ := ha u hu
    obtain ⟨k1,k2,_,_,k3⟩ := ha w hw
    rw [he] at h3
    exact classNum_inj (h1.trans k1.symm) (h2.trans k2.symm) (h3.trans k3.symm)
  have hs : C ⊆ range 41 := by
    intro r hr
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hr
    exact mem_range.mpr (ha u hu).2.2.2.1
  have he (r : ℕ) (hr : r ∈ C) : L = shift n (s*r) (mark j a d) i := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hr
    obtain ⟨_,ho,hh,_,hc⟩ := ha u hu
    have hl := q.within (hc.symm.le.trans hh)
    rw [shift,ite_eq_left hl,mark,← hc,erases ho (hc.trans_lt (q.each hl)),Nat.sub_zero,Nat.and_self]
  have hb : (∑ _r ∈ C, L) ≤ p*L := by
    rw [sum_congr rfl he]
    exact (sum_le_sum_of_subset hs).trans (test_bound hj q.limit (fun _ h => q.each h) t hi)
  rw [sum_const,smul_eq_mul,show C.card=A.card from card_image_of_injOn hinj] at hb
  exact le_of_mul_le_mul_right hb (by decide +kernel : 0 < L)

theorem complete : ShortMask := by
  intro j hj y A hA hpos hsmall
  have hb (u : BWord) (hu : u ∈ A) :
      u.length=131 ∧ ones u=j ∧ Tiny.X < classNum u+8192*3^j ∧
      classNum u ≤ Tiny.X+Tiny.R ∧ classNum u ≡ Tiny.T [MOD step j] ∧
      (classNum u:ResidueGroup 37) = 2^131*(↑address - 3^j*y) := by
    have hl := mem_allWords.mp (hA hu)
    obtain ⟨ho,h1,h2,hy⟩ := hpos u hu
    obtain ⟨h3,h4⟩ := Tiny.integer_bounds hl h1 h2
    exact ⟨hl,ho,h3,h4,Tiny.residue hl hy⟩
  rcases A.eq_empty_or_nonempty with h|h
  · rw [h,card_empty]
    exact Nat.zero_le _
  obtain ⟨v,hv,hle⟩ := exists_min_image A classNum h
  obtain ⟨hv1,hv2,hv3,_,hv5,hv6⟩ := hb v hv
  by_cases hc : j ≤ 29
  · have he : step j = 3^j := by rw [step,min_eq_left (by omega : j≤37)]
    rw [he] at hv5
    obtain ⟨hq,hv'⟩ := Tiny.tiny hv1 hv2 hc hv5 hv3 (hb v hv).2.2.2.1
    have ha : A ⊆ {v} := by
      intro u hu
      obtain ⟨hu1,hu2,hu3,hu4,hu5,hu6⟩ := hb u hu
      rw [he] at hu5
      obtain ⟨_,hu'⟩ := Tiny.tiny hu1 hu2 hc hu5 hu3 hu4
      exact mem_singleton.mpr (Tiny.singleton hu1 hv1 hu2 hv2 hu' hv' (hu6.trans hv6.symm))
    exact (card_le_card ha).trans (by rw [card_singleton,hq]; decide +kernel)
  obtain ⟨q,ht⟩ := registered (by omega : 30 ≤ j) hj
  unfold Listed at q
  obtain ⟨i,hi⟩ := q.starts hv5 hv3
  have hv4 := (hb v hv).2.2.2.1
  have hi' := q.within (hi.symm.le.trans hv4)
  rw [← q.ceiling]
  refine q.live ht (by omega) hi' (v:=v) ?_
  intro u hu
  obtain ⟨hu1,hu2,_,hu4,_,hu6⟩ := hb u hu
  obtain ⟨h1,h2⟩ := tick_ok hu1 hv1 (hle u hu) (hu6.trans hv6.symm) (hsmall u hu v hv)
  refine ⟨hu1,hu2,hu4,h1,?_⟩
  rw [h2,hi,Nat.mul_add,← Nat.mul_assoc,q.stride]
  ring

theorem three (h : TrioRows) : Three Calendar.Pass :=
  Price.three h complete

#print axioms registered
#print axioms Span.live
#print axioms complete
#print axioms three
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Peel
end
