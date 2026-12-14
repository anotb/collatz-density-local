module

public import Level.Count.Lift.LiftPrefix
public import Level.Count.Comparison.CompactFamily

/-!
# Closing the lower window

The angular case closes early rows before spending the suffix reserve.
The fixed carry from those completed rows is an output permutation of
the suffix. The unassigned slots are kept for the upper window.
-/

@[expose] public section
namespace CollatzLocal.Narrow.LiftReplay

open Gauss Finset

variable {p : Profile} {a : Layout} {late : ℕ → ℕ} {w W : ℕ → ℝ}
  {u : ℤ} {x y e j X Y A B : ℕ} {v c : ℝ}

theorem Assignment.closed (h : Assignment p j a late)
    (ha : Readings p.steps x y (p.width + e) p.duration
      (labels a.groups (earlyRows a late)) A)
    (hb : Readings p.steps x y (p.width + e) p.duration (labels a.groups late) B)
    (ha' : A ≤ (labels a.groups (earlyRows a late)).length * (period p * lowAllowance p))
    (hb' : B ≤ (labels a.groups late).length * (period p * lowAllowance p))
    (he : (X : ℤ) + (u * A + u * B) ≡ Y [ZMOD 2 ^ lowWidth p]) :
    LowMove p x y (p.width + e) j u X Y := by
  obtain ⟨high, hh, hperm⟩ := labels_split h.regular h.layout h.order.1
  let low := labels a.groups (earlyRows a late) ++ labels a.groups late
  have hl : low.length + j = lowTotal p := by
    have hlen : (low ++ high).length = ((p.copies id).drop 2).length := hperm.length_eq
    rw [List.length_append, List.length_drop, Profile.copies_length, hh] at hlen
    simp only [Profile.mass, Profile.total, mul_one, h.regular.fourth, highCount] at hlen
    have hs := h.regular.short
    unfold lowTotal
    omega
  refine ⟨low,high,A+B,hl,hh,hperm,ha.append hb,?_,?_⟩
  · rwa [Nat.cast_add,mul_add]
  unfold low
  rw [List.length_append,add_mul]
  exact Nat.add_le_add ha' hb'

private theorem rescale {M a b : ℕ} (h : a ≡ b [MOD 2 ^ M]) (u : ℤ) :
    u * a ≡ u * b [ZMOD (2 : ℤ) ^ M] := by
  have he : (a : ℤ) ≡ b [ZMOD (2 : ℤ) ^ M] := by exact_mod_cast h
  exact he.mul_left _

theorem Assignment.finish_plain (h : Assignment p j a late)
    (hx : ¬3 ∣ x) (he : if p.wide = 0 then 91 ≤ e ∧ e ≤ 123 else e = 289)
    (ha : a.cap = 0) (hl : Layer p a late u W a.groups X Y) :
    LowMove p x y (p.width + e) j u X Y := by
  obtain ⟨s,K,L,hK,hL,_,hmod⟩ := hl
  have ht : a.x a.groups = lowWidth p := by
    simpa [Layout.suffix,ha] using h.layout.finish
  have hc : Closing p (initialCap p a) (a.x a.groups) := by
    rw [ht,initialCap,ite_eq_left ha]
    exact .ordinary _
  have hc' : Closing p (ordinary p) (a.x a.groups) := ht.symm ▸ Closing.ordinary p
  obtain ⟨A,hA,hmA,hbA⟩ := hK.close (y:=y) h.regular h.layout hx he hc le_rfl
  obtain ⟨B,hB,hmB,hbB⟩ := hL.close (y:=y) h.regular h.layout hx he hc' le_rfl
  refine h.closed hA hB hbA hbB ?_
  rw [← ht]
  exact (((rescale hmA u).add (rescale hmB u)).add_left _).trans hmod

theorem Assignment.finish_suffix (h : Assignment p j a late)
    (hu : u % 2 = 1) (hx : ¬3 ∣ x)
    (he : if p.wide = 0 then 91 ≤ e ∧ e ≤ 123 else e = 289)
    (hcap : a.cap ≠ 0) (hv : 0 ≤ v)
    (hr : 1000 * (v * sigma a.suffix) ≤ (a.reserve p late : ℝ))
    (hfull : (∑ i ∈ range a.groups, W (i+1)) + 1000 * (v * sigma a.suffix) +
      (↑(1414*a.groups : ℕ) : ℝ) ≤ (a.budget p late a.groups : ℝ))
    (hl : Layer p a late u W a.groups X Y) :
    Expands (shift v) (range (2 ^ a.suffix))
      (fun s t => LowMove p x y (p.width+e) j u
        (pack (a.x a.groups) (X,s)) (pack (a.x a.groups) (Y,t))) := by
  obtain ⟨s,K,L,hK,hL,hs,hmod⟩ := hl
  have hc : Closing p (initialCap p a) (a.x a.groups) := by
    rw [initialCap,ite_eq_right hcap]
    exact .ofFits h.layout hcap
  obtain ⟨A,hA,hmA,hbA⟩ := hK.close (y:=y) h.regular h.layout hx he hc le_rfl
  have hmod' := (((rescale hmA u).add_right (u*L)).add_left (X:ℤ)).trans hmod
  obtain ⟨f,hf,hoff⟩ := lift_offset a.suffix hmod'
  have hspend := hs.reserve h.order hr hfull
  have hex := (h.later hu).expand hv hspend
  apply hex.transport id f (Set.bijOn_id _) hf
  intro i _ q _ hq
  obtain ⟨t,z,hpath,_,hz⟩ := hq
  obtain ⟨B,hB,hB'⟩ := hL.advance (fun i hi => h.mono hi.le le_rfl) hpath h.cap.2.2.2
  have hwidth := h.layout.finish
  rw [hwidth] at hB
  obtain ⟨C,hC,hmC,hbC⟩ := hB.close (y:=y) h.regular h.layout hx he
    (.ordinary p) (by omega)
  refine h.closed hA hC hbA hbC ?_
  have hf' := hoff i q z hz
  rw [hwidth, add_assoc (u * (A:ℤ)), ← hB'] at hf'
  exact (((rescale hmC u).add_left (u*A)).add_left _).trans hf'

private theorem lower_none (hr : Regular p) (hx : ¬3 ∣ x)
    (he : if p.wide = 0 then 91 ≤ e ∧ e ≤ 123 else e = 289)
    (hj : j ≤ lowTotal p) (u : ℤ) (y : ℕ) :
    Expands (shift 0) (range (2 ^ lowWidth p)) (LowMove p x y (p.width + e) j u) := by
  obtain ⟨low,high,hl,hh,hperm⟩ := labels_zero hr hj
  have hb (k : ℕ) (_ : k ∈ low) : p.width+e ≤ p.duration k + lowWidth p := by
    have := hr.width
    unfold Profile.duration lowWidth highWidth
    unfold highWidth at this
    split_ifs at * <;> omega
  obtain ⟨K,hK,hm,hc⟩ := close_low (y:=y) hr hx he (.ordinary p) (Nat.zero_add _)
    low rfl hb (fun _ => Nat.zero_le _) (Block.Payload.empty p.steps low.length)
  rw [mul_zero] at hm
  intro U hU V hV huv
  rw [zero_shift]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro a ha
  apply huv a ha a (hU ha)
  refine ⟨low,high,K,hl,hh,List.Perm.of_eq hperm,hK,?_,hc⟩
  simpa using (rescale hm u).add_left (a : ℤ)

private theorem lower_plain (hr : Regular p) (hx : ¬3 ∣ x)
    (he : if p.wide = 0 then 91 ≤ e ∧ e ≤ 123 else e = 289)
    (hu : u % 2 = 1) (ha : Gauss.Fits p j a) (hc : 0 ≤ c)
    (hplain : Plain p a c) (y : ℕ) :
    Expands (shift c) (range (2 ^ lowWidth p)) (LowMove p x y (p.width + e) j u) := by
  have ho : a.ordered a.keep := ⟨fun _ _ _ => le_rfl, fun _ _ _ _ _ _ => rfl⟩
  have h : Assignment p j a a.keep := ⟨hr,ha,ho,fun _ => rfl⟩
  have ht : a.x a.groups = lowWidth p := by
    simpa [Layout.suffix,hplain.1] using ha.finish
  suffices hex : Expands (shift c) (range (2 ^ a.x a.groups))
      (LowMove p x y (p.width + e) j u) by rwa [ht] at hex
  apply nested_disk ha.start (fun _ hi hi' => h.nondecr hi hi') hc
  intro w hw hw'
  have hb (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ a.groups) :
      (∑ k ∈ range i, windowPrice a.x w (k+1)) + (↑(1414*(i-1) : ℕ) : ℝ)
        ≤ (a.budget p a.keep i : ℝ) := by
    simpa only [Layout.budget,Nat.sub_self,radius_zero,add_zero] using
      hplain.prices ha hr hc hw hw' hi hi'
  exact (h.nested hu hw hb le_rfl).mono
    (fun _ _ _ _ hxy => h.finish_plain hx he hplain.1 hxy)
    (fun _ hi hi' => h.nondecr hi hi')

private theorem lower_angled (hr : Regular p) (hx : ¬3 ∣ x)
    (he : if p.wide = 0 then 91 ≤ e ∧ e ≤ 123 else e = 289)
    (hu : u % 2 = 1) (ha : Gauss.Fits p j a) (hc : 0 ≤ c)
    (ha' : Angled p a c) (y : ℕ) :
    Expands (shift c) (range (2 ^ lowWidth p)) (LowMove p x y (p.width + e) j u) := by
  suffices hex : Expands (shift c) (range (2 ^ (a.x a.groups + a.suffix)))
      (LowMove p x y (p.width + e) j u) by rwa [ha.finish] at hex
  apply nested_suffix ha.start (fun _ hi hi' => (ha.group _ hi hi').1.le) hc
  intro b v hb hv hd w hw hw'
  obtain ⟨late,ho,hreserve,hprice⟩ := ha'.prices ha hr hb hv hd
  have h : Assignment p j a late :=
    ⟨hr,ha,ho,fun hz => (ha'.1 hz).elim⟩
  have hfull := hprice w hw hw' a.groups ha.groups.1 le_rfl
  rw [ite_eq_left rfl] at hfull
  have hp (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ a.groups) :
      (∑ k ∈ range i, windowPrice a.x w (k+1)) + (↑(1414*(i-1) : ℕ) : ℝ)
        ≤ (a.budget p late i : ℝ) := by
    refine le_trans ?_ (hprice w hw hw' i hi hi')
    exact add_le_add (le_add_of_nonneg_right (by
        split
        · exact mul_nonneg (by norm_num) (mul_nonneg hv (sigma_pos _).le)
        exact le_rfl))
      (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
  exact (h.nested hu hw hp le_rfl).mono
    (fun _ _ _ _ hxy => h.finish_suffix hu hx he ha'.1 hv hreserve hfull hxy)
    (fun _ hi hi' => h.nondecr hi hi')

theorem low_shape {p : Profile} (hr : Regular p) (x y e : ℕ)
    (hx : ¬3 ∣ x) (he : if p.wide = 0 then 91 ≤ e ∧ e ≤ 123 else e = 289)
    {u : ℤ} (hu : u%2 = 1) : LowShape p x y (p.width + e) u := by
  intro j hj c hc h
  rcases h with rfl | ⟨a,ha,hplain | hangled⟩
  · exact lower_none hr hx he hj u y
  · exact lower_plain hr hx he hu ha hc hplain y
  exact lower_angled hr hx he hu ha hc hangled y

end CollatzLocal.Narrow.LiftReplay
end
