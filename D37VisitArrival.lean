module

public import D37VisitCore
public import Level.Dyadic.Bin
public import D37Restart
public import D37MixedScalar
public import D37VisitDigits
public import D37Variation

/- D37VisitCover -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Calendar
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime

set_option exponentiation.threshold 25000
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

structure Test where
  date : ℕ
  need : ℕ
  early : Bool

def misses (g : Test) (i : ℕ) : Prop := if g.early then g.need ≤ i else i < g.need
instance (g : Test) (i : ℕ) : Decidable (misses g i) := by
  unfold misses; split <;> infer_instance

def tests : Fin 6 → Test
  | 0 => ⟨12868,6776,true⟩
  | 1 => ⟨14606,6776,false⟩
  | 2 => ⟨13438,7080,true⟩
  | 3 => ⟨15232,7080,false⟩
  | 4 => ⟨14037,7399,true⟩
  | 5 => ⟨15922,7399,false⟩

theorem test_bounds : ∀ k, 12345 ≤ (tests k).date ∧ (tests k).date ≤ 15922 := by
  decide +kernel

def bad (E : Finset BWord) (g : Test) : Finset BWord :=
  (Renew.complete E g.date).filter fun w => misses g (ones w)

noncomputable def failCost (S i : ℕ) (g : Test) : ℝ :=
  ∑ j ∈ range (g.date-S+1), (Nat.choose (g.date-S) j : ℝ) *
    if misses g (i+j) then ((2:ℝ)^(g.date-S))⁻¹ else 0

noncomputable def seam (C : ℝ) : ℝ :=
  ∑ k : Fin 6, ∑ i ∈ Icc w41.low w41.high, C * failCost w41.date i (tests k)

variable {S i D t : ℕ} {E : Finset BWord} {ξ a C : ℝ} {g : Test} {w : BWord}

theorem sum_count (l : ℕ) (f : ℕ → ℝ) :
    ∑ v ∈ allWords l, f (ones v) =
      ∑ j ∈ range (l+1), (l.choose j : ℝ) * f j := by
  have h (v : BWord) (hv : v ∈ allWords l) : ones v ∈ range (l+1) :=
    mem_range.mpr (Nat.lt_succ_of_le ((ones_le_length v).trans_eq (mem_allWords.mp hv)))
  rw [←sum_fiberwise_of_maps_to (s:=allWords l) (t:=range (l+1)) (g:=ones) h]
  refine sum_congr rfl fun j _ => ?_
  rw [← Binary.bin_card,← nsmul_eq_mul,←sum_const]
  exact sum_congr rfl fun _ hv => congrArg f (mem_filter.mp hv).2

theorem complete_eq (hE : ∀ u ∈ E, u.length = S) (hd : S ≤ g.date) :
    Renew.complete E g.date =
      E.biUnion (fun u => (allWords (g.date-S)).image (fun v => u ++ v)) := by
  ext w
  rw [Renew.complete,mem_filter,mem_allWords,mem_biUnion]
  constructor
  · rintro ⟨hl,u,hu,v,rfl⟩
    rw [List.length_append,hE _ hu] at hl
    exact ⟨u,hu,mem_image.mpr ⟨v,mem_allWords.mpr (by omega),rfl⟩⟩
  · rintro ⟨u,hu,hw⟩
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    exact ⟨by rw [List.length_append,hE _ hu,mem_allWords.mp hv]; omega,u,hu,v,rfl⟩

theorem mem_complete {H : ℕ} :
    w ∈ Renew.complete E H ↔ w.length = H ∧ ∃ u ∈ E, u <+: w := by
  rw [Renew.complete,mem_filter,mem_allWords]


theorem bad_slice (hE : Slice i S ξ a E) (ht : 1 ≤ t)
    (hp : Packed 7740 S C) (hi : i ≤ 7740) (hs : i ≤ S)
    (hd : 7740 ≤ D) (hg : g.date ≤ D) :
    ∑ u ∈ E, ∑ v ∈ allWords (g.date-S),
      (if misses g (ones (u ++ v)) then score D 7740 t (u ++ v) else 0)
      ≤ C * failCost S i g := by
  have h : ∑ v ∈ allWords (g.date-S), (if misses g (i + ones v)
      then ((2:ℝ)^(g.date-S))⁻¹ else 0) = failCost S i g :=
    sum_count _ (fun j => if misses g (i+j) then ((2:ℝ)^(g.date-S))⁻¹ else 0)
  rw [sum_comm,← h,mul_sum]
  refine sum_le_sum fun v hv => ?_
  have hv' := mem_allWords.mp hv
  have h' (u : BWord) (hu : u ∈ E) : ones (u ++ v) = i + ones v := by
    rw [ones_append,(hE.mem u hu).2.1]
  by_cases hy : misses g (i + ones v)
  · rw [ite_eq_left hy, ←hv']
    refine le_trans (le_of_eq ?_) (packet_cap hE ht hp hi le_rfl hd v
      (by have := ones_le_length v; omega))
    exact sum_congr rfl fun u hu => by rw [h' _ hu,ite_eq_left hy]
  · rw [ite_eq_right hy,mul_zero]
    exact le_of_eq (sum_eq_zero fun u hu => by rw [h' _ hu,ite_eq_right hy])


theorem bad_cost (hE : Frame w41 ξ a E) (ht : 1 ≤ t)
    (hp : Packed 7740 w41.date C) (hd : 15922 ≤ D) (k : Fin 6) :
    mass D 7740 t (bad E (tests k)) ≤
      ∑ i ∈ Icc w41.low w41.high, C * failCost w41.date i (tests k) := by
  have hl (u : BWord) (hu : u ∈ E) := (hE.mem _ hu).1
  rw [mass,bad,sum_filter,complete_eq hl (test_bounds k).1,
    seed_prefix_sum hE.prefixFree (fun _ => allWords ((tests k).date-w41.date)),
    ←sum_fiberwise_of_maps_to (s:=E) (t:=Icc w41.low w41.high) (g:=ones)
      (fun u hu => mem_Icc.mpr (hE.mem u hu).2.1)]
  refine sum_le_sum fun i hi => ?_
  have h : i ≤ 6491 := (mem_Icc.mp hi).2
  exact bad_slice (hE.slice i) ht hp (by omega)
    (h.trans (by decide)) (by omega) ((test_bounds k).2.trans hd)

theorem bad_length (hw : w ∈ bad E g) : w.length = g.date :=
  mem_allWords.mp (mem_filter.mp (mem_filter.mp hw).1).1

theorem bad_cover (hw : w ∈ Renew.complete E D)
    (hE : Frame w41 ξ a E) (hd : 15922 ≤ D) (k : Fin 6)
    (h : misses (tests k) (ones (w.take (tests k).date))) :
    ∃ v ∈ bad E (tests k), v <+: w := by
  refine ⟨_,mem_filter.mpr ⟨?_,h⟩,List.take_prefix _ _⟩
  obtain ⟨hlen,x,hx,hxw⟩ := (mem_complete (E:=E) (w:=w) (H:=D)).mp hw
  have hl : (w.take (tests k).date).length = (tests k).date := by
    rw [List.length_take,hlen,min_eq_left ((test_bounds k).2.trans hd)]
  refine mem_filter.mpr ⟨mem_allWords.mpr hl,x,hx,?_⟩
  refine List.prefix_of_prefix_length_le hxw (List.take_prefix _ _) ?_
  rw [hl]
  exact (hE.mem _ hx).1.trans_le (test_bounds k).1


def below (U A : Finset BWord) : Finset BWord :=
  U.filter fun w => ∃ u ∈ A, u <+: w

theorem union_charge {U A : Finset BWord} {Z : Fin 6 → Finset BWord}
    (h : ∀ w ∈ U, (∃ u ∈ A, u <+: w) ∨ ∃ k, ∃ v ∈ Z k, v <+: w)
    (D n t : ℕ) :
    mass D n t U ≤ mass D n t (below U A) +
      ∑ k, mass D n t (below U (Z k)) := by
  unfold mass below
  simp only [sum_filter]
  rw [sum_comm,←sum_add_distrib]
  refine sum_le_sum fun w hw => ?_
  have hp : ∀ k, 0 ≤ (if ∃ v ∈ Z k, v <+: w then score D n t w else 0) :=
    fun _ => by split <;> first | exact score_nonneg _ _ _ _ | exact le_rfl
  rcases h w hw with h|⟨k,hk⟩
  · rw [ite_eq_left h]
    exact le_add_of_nonneg_right (sum_nonneg fun k _ => hp k)
  · have hh := single_le_sum (s:=univ) (f:=fun k =>
        if ∃ v ∈ Z k, v <+: w then score D n t w else 0)
        (fun k _ => hp k) (mem_univ k)
    rw [ite_eq_left hk] at hh
    refine hh.trans (le_add_of_nonneg_left ?_)
    split
    · exact score_nonneg _ _ _ _
    · exact le_rfl


#print axioms bad_cost
#print axioms bad_cover
#print axioms union_charge

end CollatzLocal.Narrow.DensityRoute.Port.Calendar
end

/- D37VisitJoin -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Calendar
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime

set_option exponentiation.threshold 25000
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {A E : Finset BWord} {ξ a : ℝ} {j D n t : ℕ} {u v w : BWord}

theorem gate_exists (E : Finset BWord) :
    ∃ G : Finset BWord, ∀ u : BWord, u ∈ G ↔
      ones u = Active.d 25 ∧ u.getLast? = some true ∧ u.length ∈ Restart.span 25 ∧
        ∃ x ∈ E, x <+: u := by
  refine ⟨(wordsUpTo 14606).filter (fun u =>
    ones u = Active.d 25 ∧ u.getLast? = some true ∧ u.length ∈ Restart.span 25 ∧
      ∃ x ∈ E, x <+: u),fun u => ?_⟩
  rw [mem_filter,mem_wordsUpTo]
  refine and_iff_right_of_imp (fun h => ?_)
  have hh := h.2.2.1
  rw [Restart.span_start] at hh
  exact (mem_Icc.mp hh).2

noncomputable def gate (E : Finset BWord) : Finset BWord := (gate_exists E).choose

theorem grid_facts :
    Active.d 25 = 6776 ∧ Active.d 26 = 7080 ∧ Active.d 27 = 7399 ∧
    Active.look 25 = 2 ∧ Active.curQ 25 = 964 ∧
    Active.lo 25 = 683 ∧ Active.lo 26 = 721 ∧ Active.lo 27 = 760 ∧
    Active.hi 25 = 1022 ∧ Active.hi 26 = 1072 ∧ Active.hi 27 = 1124 := by
  decide +kernel

theorem mem_gate :
    u ∈ gate E ↔ ones u = Active.d 25 ∧ u.getLast? = some true ∧
      u.length ∈ Restart.span 25 ∧ ∃ x ∈ E, x <+: u := by
  exact (gate_exists E).choose_spec u

theorem gate_seed (hE : Frame w41 ξ a E) : Restart.SeedAt ξ (gate E) := by
  intro u hu
  obtain ⟨ho,he,hl,x,hx,v,rfl⟩ := mem_gate.mp hu
  refine ⟨ho,he,hl,?_⟩
  obtain ⟨hL,hi,hξ,ha⟩ := hE.mem _ hx
  have hspace : Offset w41 6776 := by unfold Offset; decide
  have hh := hspace.step (v:=v) hL hi.2 ((ho.trans grid_facts.1).le)
  rw [boff_append,Rat.cast_add,Rat.cast_mul]
  have hp : 0 ≤ (bwt x : ℝ) * (boff v : ℝ) :=
    mul_nonneg (by simp only [bwt,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat]; positivity)
      (Rat.cast_nonneg.mpr (boff_nonneg v))
  constructor <;> linarith only [ha,hξ,hE.width,hp,hh]

theorem mass_le (hA : BPrefixFree A) (hE : BPrefixFree E)
    (hD : ∀ w ∈ E, ones w ≤ D) (h : ∀ w ∈ E, ∃ u ∈ A, u <+: w) (n t : ℕ) :
    mass D n t E ≤ mass D n t A := by
  rw [mass,mass,sum_score,sum_score]
  exact mul_le_mul_of_nonneg_left (proj_mono n (refHead_mono hA hE hD h) _) Active.scale_pos.le

theorem mass_complete (hE : BPrefixFree E) {H : ℕ}
    (he : ∀ u ∈ E, u.length ≤ H) (hd : H ≤ D) (n t : ℕ) :
    mass D n t (Renew.complete E H) = mass D n t E := by
  rw [mass,mass,sum_score,sum_score,Renew.refHead_complete hE he hd]


theorem mass_gate_le (hE : Frame w41 ξ a E)
    (hj : 25 ≤ j) (hj' : j ≤ 27) (hd : Active.d j ≤ D) (n t : ℕ) :
    mass D n t (Restart.family (gate E) j) ≤ mass D n t E := by
  have hs : Restart.Seed (gate E) := ⟨_,gate_seed hE⟩
  refine mass_le hE.prefixFree (Restart.family_prefix hs (by omega)) ?_ ?_ n t
  · intro w hw
    exact (Restart.family_shape hs (by omega) hw).1.trans_le hd
  intro w hw
  obtain ⟨v,hv,hvw⟩ := Restart.family_head hs le_rfl hj hw
  rw [Restart.family_start] at hv
  obtain ⟨u,hu,huv⟩ := (mem_gate.mp hv).2.2.2
  exact ⟨u,hu,huv.trans hvw⟩

theorem B_gate_le (hE : Frame w41 ξ a E)
    (hj : 25 ≤ j) (hj' : j ≤ 27) (hd : Active.d j ≤ D) (t : ℕ)
    {β : BWord → ℝ} (hβ : Restart.Weighted (gate E) β) :
    Restart.B (gate E) β t j ≤ mass D (Active.d j) t E := by
  have hs : Restart.Seed (gate E) := ⟨_,gate_seed hE⟩
  refine le_trans ?_ (mass_gate_le hE hj hj' hd _ _)
  unfold Restart.B mass
  refine sum_le_sum fun u hu => ?_
  rw [score_raw hd (Restart.family_shape hs (by omega) hu).1]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right Active.scale_pos.le (hβ j (by omega) u hu).2)
    (rawTerm_nonneg _ _)


theorem sum_score_tails {j n q d : ℕ} (hj : j+n ≤ 259)
    (hq : Active.d (j+n) - Active.d j ≤ q) (hd : d+q ≤ D)
    (t : ℕ) (u : BWord) (hu : ones u = d) :
    Active.scale * Active.value t j n q u =
      ∑ v ∈ Active.tails j n u.length, score D (d+q) t (u++v) := by
  rw [Active.value_expand hj hq,mul_sum]
  refine sum_congr rfl fun v hv => ?_
  have hc := (Active.tails_count hj hv).trans_le hq
  have hle : ones (u ++ v) ≤ d+q := by rw [ones_append,hu]; omega
  rw [score_continuation hd hle,ones_append,hu,Nat.add_sub_add_left]

theorem total_gate (hE : Frame w41 ξ a E) (hd : 7740 ≤ D) (t : ℕ)
    {β : BWord → ℝ} (hβ : ∀ u ∈ gate E, β u = 1) :
    Restart.total (gate E) β t 25 =
      mass D 7740 t (Restart.family (gate E) 27) := by
  have hs : Restart.Seed (gate E) := ⟨_,gate_seed hE⟩
  obtain ⟨h25,_,h27,hlo,hq,_⟩ := grid_facts
  have hh : Active.d (25 + 2) - Active.d 25 ≤ 964 := by
    change Active.d 27 - Active.d 25 ≤ 964
    omega
  rw [Restart.total_start,mass,
    Restart.family_sum_add hs (j:=25) (n:=2) le_rfl (by decide),Restart.family_start,hlo,hq]
  refine sum_congr rfl fun u hu => ?_
  rw [hβ _ hu,mul_one]
  exact sum_score_tails (j:=25) (n:=2) (q:=964) (d:=6776)
    (by decide) hh hd t u ((mem_gate.mp hu).1.trans h25)


theorem pick {k : ℕ} (hp : 0 < k) (h : k ≤ ones w) :
    ∃ v : BWord, v <+: w ∧ ones v = k ∧ v.getLast? = some true := by
  induction w using List.reverseRecOn with
  | nil => rw [ones_nil] at h; omega
  | append_singleton u b ih =>
    by_cases he : k ≤ ones u
    · obtain ⟨v,hv,ha,hb⟩ := ih he
      exact ⟨v,hv.trans (List.prefix_append _ _),ha,hb⟩
    cases b
    · rw [ones_append,show ones [false] = 0 by rfl] at h
      omega
    rw [ones_append,show ones [true] = 1 by rfl] at h
    exact ⟨u ++ [true],List.prefix_rfl,by
      rw [ones_append,show ones [true] = 1 by rfl]; omega, by simp⟩

theorem mark_good {L U k : ℕ} (hp : 0 < k)
    (hl : ones (w.take L) < k) (hu : k ≤ ones (w.take U)) :
    ∃ v : BWord, v <+: w ∧ ones v = k ∧ v.getLast? = some true ∧
      L < v.length ∧ v.length ≤ U := by
  obtain ⟨v,hv,hk,he⟩ := pick hp hu
  have hvw := hv.trans (List.take_prefix U w)
  refine ⟨v,hvw,hk,he,?_,?_⟩
  · by_contra! hx
    obtain ⟨r,rfl⟩ := hvw
    rw [List.take_append,List.take_of_length_le hx,ones_append,hk] at hl
    omega
  · have hl := hv.length_le
    rw [List.length_take] at hl
    exact hl.trans (min_le_left _ _)

theorem prefix_of_count (hu : u <+: w) (hv : v <+: w) (h : ones u < ones v) :
    u <+: v := by
  rcases List.prefix_or_prefix_of_prefix hu hv with h|h'
  · exact h
  · obtain ⟨x,rfl⟩ := h'
    rw [ones_append] at h
    omega


theorem family_of_marks (hs : 25 ≤ j)
    (hu : u ∈ Restart.family A j) (hc : ones u = Active.d j)
    (hp : u <+: v) (hv : ones v = Active.d (j+1))
    (hh : ones u < ones v) (he : v.getLast? = some true)
    (hl : v.length ∈ Active.window (j+1)) : v ∈ Restart.family A (j+1) := by
  obtain ⟨r,rfl⟩ := hp
  have hr : r ≠ [] := by
    rintro rfl
    simp only [List.append_nil] at hh
    exact lt_irrefl _ hh
  rw [List.length_append] at hl
  rw [List.getLast?_append_of_ne_nil u hr] at he
  rw [ones_append,hc] at hv
  refine (Restart.mem_family hs).mpr ⟨u,hu,r,Active.mem_block.mpr ⟨?_,he,hl⟩,rfl⟩
  omega


theorem good_cover (hw : w ∈ Renew.complete E D) (hE : Frame w41 ξ a E)
    (hg : ∀ k, ¬misses (tests k) (ones (w.take (tests k).date))) :
    ∃ v ∈ Restart.family (gate E) 27, v <+: w := by
  have h₁ : ones (w.take 12868) < 6776 := lt_of_not_ge (hg 0)
  have h₂ : 6776 ≤ ones (w.take 14606) := le_of_not_gt (hg 1)
  have h₃ : ones (w.take 13438) < 7080 := lt_of_not_ge (hg 2)
  have h₄ : 7080 ≤ ones (w.take 15232) := le_of_not_gt (hg 3)
  have h₅ : ones (w.take 14037) < 7399 := lt_of_not_ge (hg 4)
  have h₆ : 7399 ≤ ones (w.take 15922) := le_of_not_gt (hg 5)
  obtain ⟨u,hu,cu,eu,Lu,Uu⟩ := mark_good (by decide) h₁ h₂
  obtain ⟨v,hv,cv,ev,Lv,Uv⟩ := mark_good (by decide) h₃ h₄
  obtain ⟨z,hz,cz,ez,Lz,Uz⟩ := mark_good (by decide) h₅ h₆
  obtain ⟨d25,d26,d27,_,_,_,l26,l27,_,r26,r27⟩ := grid_facts
  have h25 : u ∈ Restart.family (gate E) 25 := by
    rw [Restart.family_start,mem_gate,Restart.span_start]
    refine ⟨cu.trans d25.symm,eu,mem_Icc.mpr ⟨Lu,Uu⟩,?_⟩
    obtain ⟨x,hx,hxw⟩ := ((mem_complete (E:=E) (w:=w) (H:=D)).mp hw).2
    refine ⟨x,hx,List.prefix_of_prefix_length_le hxw hu ?_⟩
    exact (hE.mem _ hx).1.trans_le ((by decide : w41.date ≤ 12868).trans Lu.le)
  have huv : ones u < ones v := by rw [cu,cv]; decide
  have hvz : ones v < ones z := by rw [cv,cz]; decide
  have h26 : v ∈ Restart.family (gate E) 26 := by
    refine family_of_marks (by decide : 25 ≤ 25) h25 (cu.trans d25.symm)
      (prefix_of_count hu hv huv) (cv.trans d26.symm) huv ev ?_
    change v.length ∈ Active.window 26
    rw [Active.window,d26,l26,r26]
    exact mem_Icc.mpr ⟨Lv,Uv⟩
  refine ⟨z,?_,hz⟩
  refine family_of_marks (by decide : 25 ≤ 26) h26 (cv.trans d26.symm)
    (prefix_of_count hv hz hvz) (cz.trans d27.symm) hvz ez ?_
  change z.length ∈ Active.window 27
  rw [Active.window,d27,l27,r27]
  exact mem_Icc.mpr ⟨Lz,Uz⟩


theorem mass_below (A : Finset BWord) (hA : BPrefixFree A)
    (D n t : ℕ) : mass D n t (below (Renew.complete E D) A) ≤ mass D n t A := by
  have hl (x : BWord) (hx : x ∈ below (Renew.complete E D) A) : x.length = D :=
    ((mem_complete (E:=E) (w:=x) (H:=D)).mp
      (show x ∈ Renew.complete E D from (mem_filter.mp hx).1)).1
  exact mass_le hA (bPrefixFree_of_length hl)
    (fun u hu => (ones_le_length u).trans_eq (hl _ hu))
    (fun _ hw => (mem_filter.mp hw).2) n t

theorem seam_charge {C : ℝ} (hE : Frame w41 ξ a E) (hp : Packed 7740 w41.date C)
    (ht : 1 ≤ t) (hd : 15922 ≤ D) :
    mass D 7740 t E ≤ mass D 7740 t (Restart.family (gate E) 27) + seam C := by
  have h (w : BWord) (hw : w ∈ Renew.complete E D) :
      (∃ u ∈ Restart.family (gate E) 27, u <+: w) ∨
        ∃ k, ∃ v ∈ bad E (tests k), v <+: w := by
    by_cases hg : ∀ k, ¬misses (tests k) (ones (w.take (tests k).date))
    · exact Or.inl (good_cover (E:=E) (w:=w) hw hE hg)
    push Not at hg
    obtain ⟨k,hk⟩ := hg
    exact Or.inr ⟨k,bad_cover (E:=E) (w:=w) hw hE hd k hk⟩
  have he (w : BWord) (hw : w ∈ E) : w.length ≤ D :=
    (hE.mem _ hw).1.trans_le ((by decide : w41.date ≤ 15922).trans hd)
  rw [← mass_complete hE.prefixFree he le_rfl]
  refine (union_charge (Z:=fun k => bad E (tests k)) h D 7740 t).trans (add_le_add ?_ ?_)
  · exact mass_below _ (Restart.family_prefix ⟨_,gate_seed hE⟩ (by decide)) D _ _
  · refine sum_le_sum fun k _ => ?_
    exact (mass_below _ (bPrefixFree_of_length (fun _ hw => bad_length hw)) D _ _).trans
      (bad_cost hE ht hp hd k)


#print axioms gate_seed
#print axioms total_gate
#print axioms B_gate_le
#print axioms good_cover
#print axioms seam_charge

end CollatzLocal.Narrow.DensityRoute.Port.Calendar
end

/- D37VisitEntry -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Calendar
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime

set_option exponentiation.threshold 25000
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-- All finite assertions needed for the analytic implication. -/
def Costs (D : ℕ) : Prop :=
  15922 ≤ D ∧ ∃ a b c C : ℝ, Tail D a b c ∧ a+b+c ≤ 0.204 ∧
    Packed 7740 w41.date C ∧ seam C ≤ 0.161 ∧
    ∀ k : Fin 8, ∃ r, Height D k r ∧ r+a+b+c+0.774 ≤ (quote k : ℝ)/10000

variable {t D : ℕ}

theorem quote_upper : ∀ k : Fin 8, quote k ≤ 110000 := by decide +kernel

theorem entry (hp : Costs D) (ht : 1 ≤ t) (h : Pass (t % 3^1560)) :
    ∃ (A : Finset BWord) (ξ : ℝ), Restart.SeedAt ξ A ∧ 0 ≤ ξ ∧ ξ ≤ 3/4 ∧
      ∀ β : BWord → ℝ, Restart.Weighted A β → (∀ u ∈ A, β u = 1) →
        Mixed.Entry (Restart.total A β t) (Restart.B A β t) := by
  obtain ⟨hd,a,b,c,C,hx,hsum,hs,hfee,hrows⟩ := hp
  obtain ⟨k,ξ,U,hU,hq⟩ := h
  rw [initial_mod] at hq
  obtain ⟨r,hr,hpay⟩ := hrows k
  obtain ⟨E,e,hE,htr,hL,hU'⟩ := hr.apply hx ht (by omega) hU hq
  refine ⟨gate E,ξ,gate_seed hE,hU.1,hU.2.1,fun β hβ ho => ?_⟩
  have hm := total_gate hE (D:=D) (by omega) t ho
  have hl := seam_charge hE hs ht hd
  obtain ⟨h₁,h₂,h₃⟩ := htr
  obtain ⟨a₁,a₂⟩ := abs_le.mp h₁
  obtain ⟨b₁,b₂⟩ := abs_le.mp h₂
  obtain ⟨c₁,c₂⟩ := abs_le.mp h₃
  obtain ⟨h25,h26,h27,_⟩ := grid_facts
  have hv := mass_gate_le hE (j:=27) (by decide) le_rfl (D:=D) (by omega) 7740 t
  have hu : (quote k : ℝ) ≤ 110000 := by exact_mod_cast quote_upper k


  have g₁ := B_gate_le hE (j:=25) le_rfl (by decide) (D:=D) (by omega) t hβ
  have g₂ := B_gate_le hE (j:=26) (by decide) (by decide) (D:=D) (by omega) t hβ
  have g₃ := B_gate_le hE (j:=27) (by decide) le_rfl (D:=D) (by omega) t hβ
  rw [h25] at g₁
  rw [h26] at g₂
  rw [h27] at g₃
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith only [hm,hl,hfee,hpay,hL,a₁,b₁,c₁]
  · linarith only [hm,hv,hU',hu,hpay,a₂,b₂,c₂]
  · linarith only [hm,hl,hfee,hsum,g₁,a₁,b₁,c₁]
  · linarith only [hm,hl,hfee,hsum,g₂,a₁,a₂,b₁,c₁]
  · linarith only [hm,hl,hfee,hsum,g₃,a₁,a₂,b₁,b₂,c₁]


#print axioms entry

end CollatzLocal.Narrow.DensityRoute.Port.Calendar
end

/- D37VisitCash -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Calendar
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime

set_option exponentiation.threshold 25000
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace Digits

structure Tariff where
  m : ℕ
  q : ℕ
  L : ℕ
  T : ℕ
  fresh : ℕ
  S : ℕ
  B : ℕ
  N : ℕ

def Safe (r : Tariff) (p : ℕ → ℕ) : Prop :=
  1 < r.B ∧ 1 ≤ r.S ∧
    ∀ j ≤ r.N, p j ≤ r.S ∧ rho r.m r.q (r.L+j) * r.S ≤ p j

structure Fits {α : Type*} (r : Tariff) (t : ℕ) (A : Finset α) (d : α → ℕ) : Prop where
  space : A.card * 2^(r.T-t) * (r.N+1) * r.S < r.B
  index : ∀ x ∈ A, d x + (r.T-t) ≤ r.N

def Valid (r : Tariff) (t : ℕ) (ws : List Window) : Prop :=
  Ordered r.T ws t ∧ ∀ w ∈ ws, r.L ≤ w.low ∧ w.low ≤ w.high

def retain (r : Tariff) (w : Window) (P : ℕ) : ℕ :=
  band r.B (w.low-r.L) (w.high-r.L) P

def trace (r : Tariff) (R : ℕ) : List Window → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | w :: ws, t, P =>
    let Q := P*(r.B+1)^(w.date-t)
    let Y := retain r w Q
    let e := if ws.length < r.fresh then r.S * geo r.B (r.N+1) else R
    read r.B r.N ((Q-Y) * e) * 2^(r.T-w.date) + trace r R ws w.date Y

variable {α : Type*} {r : Tariff} {p : ℕ → ℕ}
  {A : Finset α} {d : α → ℕ} {t : ℕ} {w : Window} {ws : List Window}

theorem Fits.thin (h : Fits r t A d) (f : α → Prop) [DecidablePred f] :
    Fits r t (A.filter f) d := by
  refine ⟨?_,fun x hx => h.index x (mem_filter.mp hx).1⟩
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (card_filter_le A f)))) h.space

theorem Fits.move (h : Fits r t A d) {u : ℕ} (ht : t ≤ u) (hu : u ≤ r.T) :
    Fits r u (A ×ˢ allWords (u-t)) (fun z => d z.1 + ones z.2) := by
  constructor
  · rw [card_product,card_allWords,Nat.mul_assoc A.card,←pow_add,
      show u-t+(r.T-u) = r.T-t by omega]
    exact h.space
  · intro z hz
    obtain ⟨ha,hv⟩ := mem_product.mp hz
    have hx := h.index _ ha
    have hv' := (ones_le_length z.2).trans_eq (mem_allWords.mp hv)
    omega

theorem Fits.short (h : Fits r t A d) : A.card * (r.N+1) * r.S < r.B :=
  lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.le_mul_of_pos_right _ (by positivity)))) h.space

theorem Fits.card (h : Fits r t A d) (hs : 1 ≤ r.S) : A.card < r.B :=
  lt_of_le_of_lt ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
    (Nat.le_mul_of_pos_right _ hs)) h.short


theorem retain_code (h : Fits r t A d) (hp : Safe r p)
    (hw : r.L ≤ w.low ∧ w.low ≤ w.high) :
    retain r w (code r.B A d) =
      code r.B (A.filter fun x => ok w (r.L+d x)) d := by
  rw [retain,band_code hp.1.le (h.card hp.2.1) d
    (show w.low-r.L ≤ w.high-r.L+1 by omega)]
  refine congrArg (fun U => code r.B U d) ?_
  ext x
  rw [mem_filter,mem_filter]
  unfold ok
  apply and_congr_right
  intro _
  have hlo := hw.1
  have hhi := hw.2
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> omega

theorem missed_code (h : Fits r t A d) (hp : Safe r p)
    (hw : r.L ≤ w.low ∧ w.low ≤ w.high) :
    code r.B A d - retain r w (code r.B A d) =
      code r.B (A.filter fun x => ¬ok w (r.L+d x)) d := by
  rw [retain_code h hp hw,code,code,code,
    ←sum_filter_add_sum_filter_not A (fun x => ok w (r.L+d x)),Nat.add_sub_cancel_left]

noncomputable def toll (r : Tariff) (n j : ℕ) : ℝ :=
  if n < r.fresh then 1 else rho r.m r.q (r.L+j)

theorem paid (h : Fits r t A d) (hp : Safe r p) (n : ℕ) :
    (∑ x ∈ A, toll r n (d x)) * r.S ≤
    (read r.B r.N (code r.B A d *
      (if n < r.fresh then r.S * geo r.B (r.N+1) else reverse r.B r.N p)) : ℕ) := by
  let v (j : ℕ) := if n < r.fresh then r.S else p j
  have hv : ∀ j ≤ r.N, v j ≤ r.S ∧ toll r n j * r.S ≤ v j := by
    intro j hj
    unfold toll v
    split
    · simp
    · exact hp.2.2 j hj
  have he : (if n < r.fresh then r.S * geo r.B (r.N+1) else reverse r.B r.N p) =
      reverse r.B r.N v := by
    unfold v
    by_cases hn : n < r.fresh
    · simp only [ite_eq_left hn,geo_reverse hp.1]
    · simp only [ite_eq_right hn]
  have hd (x : α) (hx : x ∈ A) : d x ≤ r.N :=
    (Nat.le_add_right _ _).trans (h.index x hx)
  rw [he,dot hp.1.le h.short hd v (fun j hj => (hv j hj).1),Nat.cast_sum,sum_mul]
  exact sum_le_sum fun x hx => (hv _ (hd x hx)).2


noncomputable def due (r : Tariff) (ws : List Window) (t j : ℕ) : ℝ :=
  charge r.m r.q r.fresh ws t (r.L+j)

theorem due_cons (r : Tariff) (w : Window) (ws : List Window) (t j : ℕ) :
    due r (w::ws) t j =
      (∑ v ∈ allWords (w.date-t),
        if ok w (r.L+(j+ones v)) then due r ws w.date (j+ones v)
        else toll r ws.length (j+ones v)) / (2:ℝ)^(w.date-t) := by
  rw [due,charge,reject,div_eq_inv_mul,mul_sum]
  refine sum_congr rfl fun v hv => ?_
  rw [add_assoc]
  have hv' := mem_allWords.mp hv
  split
  · unfold due charge
    simp only [List.length_append,hv',pow_add,mul_inv,ones_append,add_assoc,mul_assoc]
    rw [← reject_mul]
  · rw [hv']
    rfl

theorem due_move (h : Valid r t (w::ws)) (A : Finset α) (d : α → ℕ) :
    (∑ x ∈ A, due r (w::ws) t (d x)) * 2^(r.T-t) =
    (∑ z ∈ A ×ˢ allWords (w.date-t),
      if ok w (r.L+(d z.1+ones z.2)) then due r ws w.date (d z.1+ones z.2)
      else toll r ws.length (d z.1+ones z.2)) * 2^(r.T-w.date) := by
  have ho := h.1
  rw [Ordered] at ho
  have h₁ := ho.1
  have h₂ := ho.2.le
  rw [show r.T-t = (w.date-t) + (r.T-w.date) by omega,pow_add,sum_product]
  simp only [due_cons,←sum_div]
  rw [←mul_assoc,div_mul_cancel₀ _ (by positivity)]


theorem split_sum (A : Finset α) (f g : α → ℝ) (P : α → Prop) [DecidablePred P] :
    ∑ x ∈ A, (if P x then f x else g x) =
      (∑ x ∈ A with ¬P x, g x) + (∑ x ∈ A with P x, f x) := by
  rw [sum_filter,sum_filter,←sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : P x <;> simp [hx]

theorem trace_sound (hp : Safe r p) (h : Fits r t A d) (ho : Valid r t ws) :
    (∑ x ∈ A, due r ws t (d x)) * 2^(r.T-t) * r.S ≤
      (trace r (reverse r.B r.N p) ws t (code r.B A d) : ℕ) := by
  induction ws generalizing α t with
  | nil => simp [trace,due,charge,reject]
  | cons w ws ih =>
    let U := A ×ˢ allWords (w.date-t)
    let e : α × BWord → ℕ := fun z => d z.1 + ones z.2
    let f := fun z => ok w (r.L+e z)
    have ht := ho.1
    rw [Ordered] at ht
    have hv : Valid r w.date ws :=
      ⟨ht.2,fun x hx => ho.2 x (List.mem_cons_of_mem _ hx)⟩
    have hw := ho.2 w List.mem_cons_self
    have hu : Fits r w.date U e := h.move ht.1 ht.2.le
    have ha := ih (hu.thin f) hv
    have hb := paid (hu.thin (fun z => ¬ f z)) hp ws.length
    rw [due_move ho,split_sum U (fun z => due r ws w.date (e z))
        (fun z => toll r ws.length (e z)) f,add_mul,add_mul]
    rw [trace,←move]
    change _ ≤ (((read r.B r.N ((code r.B U e - retain r w (code r.B U e)) *
        (if ws.length < r.fresh then r.S * geo r.B (r.N+1) else reverse r.B r.N p))) *
          2^(r.T-w.date) + trace r (reverse r.B r.N p) ws w.date
            (retain r w (code r.B U e)) : ℕ) : ℝ)
    rw [missed_code hu hp hw,retain_code hu hp hw,Nat.cast_add,Nat.cast_mul,
      Nat.cast_pow,Nat.cast_ofNat]
    refine add_le_add ?_ ha
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hb (by positivity)


def invoice (r : Tariff) (R : ℕ) (w : Window) (ws : List Window) : ℕ :=
  let P := geo r.B (w.high+1-r.L)
  read r.B r.N (P * R) * 2^(r.T-w.date) + trace r R ws w.date P

def denominator (r : Tariff) (w : Window) : ℕ := 2^(r.T-w.date) * r.S

theorem interval_fit (hw : w.low = r.L)
    (hs : (w.high+1-r.L) * 2^(r.T-w.date) * (r.N+1) * r.S < r.B)
    (hn : w.high-r.L+(r.T-w.date) ≤ r.N) :
    Fits r w.date (Icc w.low w.high) (fun i => i-r.L) := by
  constructor
  · rw [Nat.card_Icc,hw]
    exact hs
  · intro i hi
    exact (Nat.add_le_add_right (Nat.sub_le_sub_right (mem_Icc.mp hi).2 _) _).trans hn

theorem initial_fee (hp : Safe r p) (hw : w.low = r.L)
    (h : Fits r w.date (Icc w.low w.high) (fun i => i-r.L)) :
    (∑ i ∈ Icc w.low w.high, rho r.m r.q i) * r.S ≤
      (read r.B r.N (geo r.B (w.high+1-r.L) * reverse r.B r.N p) : ℕ) := by
  have hv := paid h hp r.fresh
  have hsum : ∑ i ∈ Icc w.low w.high, toll r r.fresh (i-r.L) =
      ∑ i ∈ Icc w.low w.high, rho r.m r.q i := by
    refine sum_congr rfl fun i hi => ?_
    rw [toll,ite_eq_right (lt_irrefl _),Nat.add_sub_of_le (hw ▸ (mem_Icc.mp hi).1)]
  rw [hsum,ite_eq_right (lt_irrefl _)] at hv
  rw [geo_code hp.1]
  rw [hw] at hv ⊢
  exact hv


theorem fee_sound {held fresh : List Window} {C : ℝ} (hc : 0 ≤ C)
    (hp : Safe r p) (hw : w.low = r.L) (hf : fresh.length = r.fresh)
    (h : Fits r w.date (Icc w.low w.high) (fun i => i-r.L))
    (ho : Valid r w.date (held ++ fresh)) :
    fee w r.m r.q C held fresh ≤
      C * invoice r (reverse r.B r.N p) w (held ++ fresh) / denominator r w := by
  have ht := trace_sound hp h ho
  have hr := initial_fee hp hw h
  have he : ∑ i ∈ Icc w.low w.high, due r (held ++ fresh) w.date (i-r.L) =
      ∑ i ∈ Icc w.low w.high, charge r.m r.q fresh.length (held ++ fresh) w.date i := by
    refine sum_congr rfl fun i hi => ?_
    rw [due,hf,Nat.add_sub_of_le (hw ▸ (mem_Icc.mp hi).1)]
  rw [he] at ht
  have hg : code r.B (Icc w.low w.high) (fun i => i-r.L) =
      geo r.B (w.high+1-r.L) := by
    rw [hw,geo_code hp.1]
  rw [hg] at ht
  have hd : 0 < (denominator r w : ℝ) := by
    have hs : 0 < r.S := hp.2.1
    unfold denominator
    positivity
  rw [le_div_iff₀ hd,fee,←mul_sum,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc
  rw [invoice,denominator,Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
  simp only [Nat.cast_pow,Nat.cast_ofNat,sum_add_distrib,add_mul]
  refine add_le_add ?_ ((mul_assoc _ _ _).ge.trans ht)
  rw [mul_comm ((2:ℝ)^(r.T-w.date)) (r.S:ℝ),←mul_assoc]
  exact mul_le_mul_of_nonneg_right hr (by positivity)

end Digits


#print axioms Digits.trace_sound
#print axioms Digits.fee_sound

end CollatzLocal.Narrow.DensityRoute.Port.Calendar
end

/- D37VisitRead -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Calendar
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime

set_option exponentiation.threshold 25000
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace Digits

def build (B : ℕ) (p : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, j => p j
  | k+1, j => build B p k j * B^(2^k) + build B p k (j+2^k)

theorem build_eq (B : ℕ) (p : ℕ → ℕ) (k j : ℕ) :
    build B p k j = ∑ i ∈ range (2^k), p (j+i) * B^(2^k-1-i) := by
  induction k generalizing j with
  | zero => simp [build]
  | succ k ih =>
    have hp : 0 < (2:ℕ)^k := by positivity
    rw [build,ih,ih,sum_mul,pow_succ (2:ℕ) k,mul_two,sum_range_add]
    refine congrArg₂ (· + ·) (sum_congr rfl fun i hi => ?_) (sum_congr rfl fun i hi => ?_)
    · have hh := mem_range.mp hi
      rw [mul_assoc,←pow_add,show 2^k-1-i+2^k = 2^k+2^k-1-i by omega]
    · rw [Nat.add_assoc,show 2^k+2^k-1-(2^k+i) = 2^k-1-i by omega]

theorem reverse_build (B : ℕ) (p : ℕ → ℕ) (k : ℕ) :
    reverse B (2^k-1) p = build B p k 0 := by
  have hp : 0 < (2:ℕ)^k := by positivity
  rw [build_eq,reverse,Nat.sub_add_cancel hp]
  simp only [zero_add]

def readPrice (stop data j : ℕ) : ℕ :=
  if stop ≤ j then 2^58 else min (2^58) ((data >>> (59*(stop-j-1))) % (2^59))

def Reliable (m q L data : ℕ) : Prop :=
  ∀ j < m-L, rho m q (L+j) * 2^58 ≤ readPrice (m-L) data j

def PriceRow (h height data : ℕ) : Prop :=
  ∀ y, 1 ≤ y → y ≤ height → Variation.V (y+h) h * 2^58 ≤
    (((data >>> (59*(y-1))) % 2^59 : ℕ):ℝ)

theorem PriceRow.reliable {m q L h height data : ℕ}
    (hp : PriceRow h height data) (hq : m+h = q) (hy : m-L ≤ height) :
    Reliable m q L data := by
  intro j hj
  have h₁ : ¬ m ≤ L+j := by omega
  have h₂ : m-(L+j) = m-L-j := by omega
  have h₃ : q-(L+j) = m-L-j+h := by omega
  have he : rho m q (L+j) = Variation.V (m-L-j+h) h := by
    rw [rho,ite_eq_right h₁,h₂,h₃,Variation.V,Nat.add_sub_cancel]
  rw [he,readPrice,ite_eq_right (not_le.mpr hj),Nat.cast_min,Nat.cast_pow,Nat.cast_ofNat]
  refine le_min ?_ (hp _ (by omega) (by omega))
  exact mul_le_of_le_one_left (by positivity) (Variation.V_le_one _ _)

theorem safe_read {r : Tariff} {data : ℕ}
    (hs : r.S = 2^58) (hb : 1 < r.B) (h : Reliable r.m r.q r.L data) :
    Safe r (readPrice (r.m-r.L) data) := by
  refine ⟨hb,by rw [hs]; decide,fun j _ => ?_⟩
  rw [hs,Nat.cast_pow,Nat.cast_ofNat]
  by_cases hj : r.m-r.L ≤ j
  · have hl : r.m ≤ r.L+j := by omega
    norm_num [readPrice,hj,rho,hl]
  · exact ⟨by rw [readPrice,ite_eq_right hj]; exact min_le_left _ _,h _ (lt_of_not_ge hj)⟩


def make (m q : ℕ) (w : Window) (T fresh k : ℕ) : Tariff :=
  ⟨m,q,w.low,T,fresh,2^58,2^(T-w.date+84),2^k-1⟩

structure Record where
  T : ℕ
  k : ℕ
  data : ℕ
  count : ℕ
  cap : ℕ
  fee : ℕ

def packed_price (w : Window) (q count cap : ℕ) : Prop :=
  4097 * 2^w.date ≤ count * 3^q * 2^79 ∧
  3 * 2^65 * (count * 3^q) * 100000000 ≤ cap * 2^w.date

theorem packing {w : Window} {q count cap : ℕ} (h : packed_price w q count cap) :
    Packed q w.date (cap/100000000 : ℝ) := by
  obtain ⟨hl,hu⟩ := h
  have h₁ : (4097:ℝ) * 2^w.date ≤ count * 3^q * 2^79 := by exact_mod_cast hl
  have h₂ : (3:ℝ) * 2^65 * (count * 3^q) * 100000000 ≤ cap * 2^w.date := by exact_mod_cast hu
  refine ⟨count,?_,?_⟩
  · rw [show (1:ℝ)/2^67 + 1/2^79 = 4097/2^79 by norm_num,←mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by positivity)]
    exact h₁
  · rw [Active.scale,←mul_div_assoc,←mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by positivity)]
    exact h₂

def checks (r : Tariff) (k : ℕ) (w : Window) (ws : List Window)
    (data cap b : ℕ) : Prop :=
  (w.high+1-r.L) * 2^(r.T-w.date) * (r.N+1) * r.S < r.B ∧
  w.high-r.L+(r.T-w.date) ≤ r.N ∧
  cap * invoice r (build r.B (readPrice (r.m-r.L) data) k 0) w ws ≤ b * denominator r w

def good (w : Window) (m q : ℕ) (held fresh : List Window) (z : Record) : Prop :=
  let r := make m q w z.T fresh.length z.k
  Valid r w.date (held ++ fresh) ∧ packed_price w q z.count z.cap ∧
    checks r z.k w (held ++ fresh) z.data z.cap z.fee


theorem record_cost {w : Window} {m q : ℕ} {held fresh : List Window} {z : Record}
    (hp : Reliable m q w.low z.data)
    (hg : good w m q held fresh z) : Cost w m q held fresh (z.fee / 100000000 : ℝ) := by
  let r := make m q w z.T fresh.length z.k
  let p := readPrice (r.m-r.L) z.data
  obtain ⟨hv,hcap,hs,hn,hcheck⟩ := hg
  have h₁ : r.S = 2^58 := rfl
  have h₂ : 1 < r.B := by
    change 1 < (2:ℕ)^(z.T-w.date+84)
    exact one_lt_pow₀ (by decide) (by omega)
  have hsafe : Safe r p := safe_read h₁ h₂ hp
  have hp' := packing hcap
  refine ⟨_,hp',?_⟩
  have hfit : Fits r w.date (Icc w.low w.high) (fun i => i-r.L) :=
    interval_fit rfl hs hn
  refine (fee_sound hp'.nonneg hsafe rfl (fresh:=fresh) (held:=held) rfl hfit hv).trans ?_
  have he : reverse r.B r.N p = build r.B p z.k 0 := reverse_build r.B p z.k
  rw [he]
  have hD : 0 < (denominator r w : ℝ) := by
    unfold denominator
    rw [h₁]
    positivity
  have hh : (z.cap : ℝ) * (invoice r (build r.B p z.k 0) w (held ++ fresh) : ℝ) ≤
      (z.fee:ℝ) * denominator r w := by
    exact_mod_cast (show z.cap * invoice r (build r.B p z.k 0) w (held ++ fresh) ≤
      z.fee * denominator r w from hcheck)
  rw [div_le_iff₀ hD,div_mul_eq_mul_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hh (by positivity)

end Digits


#print axioms Digits.reverse_build
#print axioms Digits.packing
#print axioms Digits.record_cost

end CollatzLocal.Narrow.DensityRoute.Port.Calendar
end

/- D37VisitSeam -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Calendar
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime

set_option exponentiation.threshold 25000
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace Digits

variable {α : Type*} {A : Finset α} {B : ℕ}

theorem low_card (hB : 1 < B) (hA : A.card < B-1) (d : α → ℕ) (l : ℕ) :
    (code B A d % B^l) % (B-1) = (A.filter fun x => d x < l).card := by
  have h := low (A:=A) (f:=fun _ => 1) hB.le
    (by simpa using (lt_of_lt_of_le hA (Nat.sub_le B 1))) d l
  simp only [one_mul] at h
  unfold code
  rw [h]
  exact mass_code hB (lt_of_le_of_lt (card_filter_le _ _) hA) d

def countBad (B l P : ℕ) (early : Bool) : ℕ :=
  let z := P % B^l % (B-1)
  if early then P % (B-1) - z else z

theorem countBad_eq (hB : 1 < B) (hA : A.card < B-1) (d : α → ℕ)
    {L : ℕ} (g : Test) (hL : L ≤ g.need) :
    countBad B (g.need-L) (code B A d) g.early =
      (A.filter fun x => misses g (L + d x)).card := by
  simp only [countBad,low_card hB hA,mass_code hB hA]
  by_cases he : g.early = true
  · rw [ite_eq_left he]
    have h := card_filter_add_card_filter_not (s:=A) (fun x => d x < g.need-L)
    rw [show A.card - (A.filter fun x => d x < g.need-L).card =
         (A.filter fun x => ¬d x < g.need-L).card by omega]
    refine congrArg Finset.card ?_
    ext x
    simp only [mem_filter,misses,ite_eq_left he]
    apply and_congr_right
    intro _
    rw [not_lt,Nat.sub_le_iff_le_add,Nat.add_comm]
  · rw [ite_eq_right he]
    refine congrArg Finset.card ?_
    ext x
    simp only [mem_filter,misses,ite_eq_right he]
    apply and_congr_right
    intro _
    constructor <;> intro hj <;> omega

def countTest (B L U S : ℕ) (g : Test) : ℕ :=
  countBad B (g.need-L)
    (geo B (U+1-L) * (B+1)^(g.date-S)) g.early

theorem countTest_eq (hB : 1 < B) {L U S : ℕ} (g : Test) (hL : L ≤ g.need)
    (hA : (U+1-L) * 2^(g.date-S) < B-1) :
    countTest B L U S g =
      (((Icc L U) ×ˢ allWords (g.date-S)).filter fun x => misses g (x.1 + ones x.2)).card := by
  let R := (Icc L U) ×ˢ allWords (g.date-S)
  have hR : R.card < B-1 := by
    simpa only [R,card_product,Nat.card_Icc,card_allWords] using hA
  rw [countTest,geo_code hB,← move,countBad_eq hB hR _ g hL]
  refine congrArg Finset.card ?_
  ext x
  simp only [mem_filter,R]
  apply and_congr_right
  intro hx
  have hl := (mem_Icc.mp (mem_product.mp hx).1).1
  rw [← Nat.add_assoc,Nat.add_sub_of_le hl]


theorem failCost_words (S i : ℕ) (g : Test) :
    failCost S i g =
      ∑ v ∈ allWords (g.date-S), if misses g (i+ones v)
        then ((2:ℝ)^(g.date-S))⁻¹ else 0 := by
  exact (sum_count _ (fun j => if misses g (i+j) then ((2:ℝ)^(g.date-S))⁻¹ else 0)).symm

theorem sum_failCost (hB : 1 < B) {L U S : ℕ} (g : Test) (hL : L ≤ g.need)
    (hA : (U+1-L) * 2^(g.date-S) < B-1) :
    ∑ i ∈ Icc L U, failCost S i g =
      (countTest B L U S g : ℝ) / 2^(g.date-S) := by
  rw [countTest_eq hB g hL hA,div_eq_mul_inv,← nsmul_eq_mul,←sum_const,sum_filter,sum_product]
  exact sum_congr rfl fun _ _ => failCost_words _ _ _

def seamBound (k : Fin 6) (z : ℕ) : Prop :=
  let g := tests k
  let B := 2^(g.date-12345+12)
  countTest B 5708 6491 12345 g * 751 * 100000 ≤ z * 2^(g.date-12345)

theorem piece_bound (k : Fin 6) {z : ℕ} (h : seamBound k z) :
    ∑ i ∈ Icc w41.low w41.high, (751/1000:ℝ) * failCost w41.date i (tests k) ≤
      (z:ℝ)/100000000 := by
  let g := tests k
  let B : ℕ := 2^(g.date-12345+12)
  have hh : 1 < B ∧ (6491+1-5708)*2^(g.date-12345) < B-1 := by
    unfold B
    rw [pow_add]
    have hp : 0 < (2:ℕ)^(g.date-12345) := by positivity
    norm_num
    omega
  have hn : ∀ i, 5708 ≤ (tests i).need := by decide +kernel
  change ∑ i ∈ Icc 5708 6491, (751/1000:ℝ) * failCost 12345 i g ≤ _
  rw [←mul_sum,sum_failCost hh.1 g (hn k) hh.2]
  have hc : (countTest B 5708 6491 12345 g : ℝ) * 751 * 100000 ≤
      (z:ℝ)*2^(g.date-12345) := by
    exact_mod_cast (show countTest B 5708 6491 12345 g * 751 * 100000 ≤
      z * 2^(g.date-12345) from h)
  have hp : 0 < (2:ℝ)^(g.date-12345) := by positivity
  rw [← mul_div_assoc,div_le_iff₀ hp]
  linarith only [hc]


def bill : Fin 6 → ℕ
  | 0 => 7892622
  | 1 => 2375568
  | 2 => 2392868
  | 3 => 2418181
  | 4 => 661037
  | 5 => 330545

theorem bill_total : (∑ k : Fin 6, bill k) = 16070821 := by decide +kernel

theorem seam_price_of (h : ∀ k, seamBound k (bill k)) : seam (751/1000) ≤ 0.161 := by
  calc
    _ ≤ ∑ k : Fin 6, (bill k:ℝ)/100000000 := sum_le_sum fun k _ => piece_bound k (h k)
    _ ≤ _ := by rw [←sum_div,←Nat.cast_sum,bill_total]; norm_num

theorem bill_exact (k : Fin 6) : seamBound k (bill k) := by
  fin_cases k <;> unfold seamBound <;> decide +kernel

theorem seam_price : seam (751/1000) ≤ 0.161 := seam_price_of bill_exact

end Digits


#print axioms Digits.countTest_eq
#print axioms Digits.sum_failCost
#print axioms Digits.seam_price

end CollatzLocal.Narrow.DensityRoute.Port.Calendar
end

/- D37VisitBook -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Calendar
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime

set_option exponentiation.threshold 25000
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace Digits

instance decPackedPrice (w : Window) (q count cap : ℕ) :
    Decidable (packed_price w q count cap) := by unfold packed_price; infer_instance

instance decChecks (r : Tariff) (k : ℕ) (w : Window) (ws : List Window) (data cap b : ℕ) :
    Decidable (checks r k w ws data cap b) := by unfold checks; infer_instance

def legal (r : Tariff) : List Window → ℕ → Bool
  | [], t => decide (t ≤ r.T)
  | w :: ws, t => decide (t ≤ w.date ∧ r.L ≤ w.low ∧ w.low ≤ w.high) && legal r ws w.date

theorem valid_legal (r : Tariff) (ws : List Window) (t : ℕ) :
    Valid r t ws ↔ legal r ws t = true := by
  induction ws generalizing t with
  | nil => simp [Valid,Ordered,legal]
  | cons w ws ih =>
    simp only [legal,Bool.and_eq_true,decide_eq_true_eq,←ih,Valid,Ordered,List.forall_mem_cons]
    tauto

instance decValid (r : Tariff) (t : ℕ) (ws : List Window) : Decidable (Valid r t ws) :=
  decidable_of_iff' _ (valid_legal r ws t)

instance decGood (w : Window) (m q : ℕ) (held fresh : List Window) (z : Record) :
    Decidable (good w m q held fresh z) := by unfold good; dsimp only; infer_instance

def adjacent (x y : Stage) (fresh : List Window) (T : ℕ) : Prop :=
  x.window.high ≤ x.n ∧ y.window.high ≤ y.n ∧ x.n ≤ y.n ∧ y.n ≤ 15922 ∧
    T ≤ 15922 ∧ Offset x.window y.n ∧ x.held.length + fresh.length = y.held.length + 1

instance decAdjacent (x y : Stage) (fresh : List Window) (T : ℕ) :
    Decidable (adjacent x y fresh T) := by unfold adjacent Offset; infer_instance

theorem ordered_lift {T D S : ℕ} {ws : List Window} (h : Ordered T ws S)
    (hd : T ≤ D) : Ordered D ws S := by
  induction ws generalizing S with
  | nil => exact Nat.le_trans h hd
  | cons w ws ih =>
    rw [Ordered] at h ⊢
    exact ⟨h.1,ih h.2⟩

theorem make_step (x y : Stage) (fresh : List Window) (z : Record)
    (hp : Reliable x.n y.n x.window.low z.data) (h : good x.window x.n y.n x.held fresh z)
    (he : x.held ++ fresh = y.window :: y.held) (ha : adjacent x y fresh z.T) :
    Step 15922 x y (z.fee / 100000000 : ℝ) := by
  obtain ⟨hx,hy,hm,hq,ht,ho,_⟩ := ha
  have hw : Ordered z.T (x.held ++ fresh) x.window.date := h.1.1
  rw [he] at hw
  exact ⟨hx,hy,hm,hq,ordered_lift hw ht,ho,fresh,he,record_cost hp h⟩

def Walk (x y : Stage) (n cost : ℕ) : Prop := Run 15922 x y n (cost/100000000 : ℝ)

theorem Walk.start (x : Stage) : Walk x x 0 0 := by
  unfold Walk
  rw [Nat.cast_zero,zero_div]
  exact Run.stay _

theorem Walk.advance {x y z : Stage} {n a b : ℕ} (h : Walk x y n a)
    (hs : Step 15922 y z (b/100000000 : ℝ)) : Walk x z (n+1) (a+b) := by
  unfold Walk
  rw [Nat.cast_add,add_div]
  exact Run.step h hs

end Digits


#print axioms Digits.make_step
#print axioms Digits.Walk.advance

end CollatzLocal.Narrow.DensityRoute.Port.Calendar
end
