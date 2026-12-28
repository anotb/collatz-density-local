module
public import D37OpenLiteResolve
public import D37PassLiteFrames
public import D37CurvatureLiteMachine

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Opening
open _root_.CollatzLocal.Fold CollatzPosDens.Level.FixedTime LiftReplay Bellman
set_option maxHeartbeats 1500000

structure Physical where
  x : ℕ
  y : ℕ
  m : ℕ
  e : ℕ
  U : ℕ
  cost : ℕ → ℕ

namespace Physical
def volume (a : Physical) := 2^a.m*3^14*a.U
def Closed (a : Physical) (j H : ℕ) :=
  Slot 13 a.x a.y (a.m+a.e) (a.cost j) H ∧ H ≤ a.volume

def Row (a : Physical) (t v j u H : ℕ) : Prop :=
  (u=v ∧ a.Closed j H) ∨
  ∃ b : ℕ, ∃ w : BWord, b+w.length=t ∧ a.m+a.e ≤ a.cost j+b ∧
    u ≤ v ∧ ones w = u ∧ H=2^b*(3^(13-u)*numerator w)

def Rows (a : Physical) (t v : ℕ) : List ℕ → (ℕ → ℕ) → ℕ → Prop
  | [], _, H => H=0
  | j::s, f, H =>
    ∃ A B : ℕ, H=A+B ∧ a.Row t v j (f 0) A ∧ a.Rows t v s (fun i => f (i+1)) B

def Closing (a : Physical) (t v : ℕ) : Prop :=
  ∃ T ≥ t, CanClose a.x a.y a.m a.e T v a.U a.cost

variable {a : Physical} {t v j u H i k : ℕ} {s : List ℕ} {f g : ℕ → ℕ}

theorem Row.empty (h : a.m+a.e ≤ a.cost j+t) : a.Row t v j 0 0 :=
  .inr ⟨t,[],rfl,h,Nat.zero_le _,rfl,by simp [numerator]⟩

theorem Row.quiet (h : a.Row t v j u H) : a.Row (t+1) v j u H := by
  rcases h with h|⟨b,w,ht,hc,hv,ho,rfl⟩
  · exact .inl h
  exact .inr ⟨b,false::w,by simp [← ht,Nat.add_assoc],hc,hv,by simpa [ones] using ho,rfl⟩

theorem Row.mark (h : a.Row t v j u H) (hu : u < v) (hv : v ≤ 13) :
    a.Row (t+1) v j (u+1) (H + 2^t*3^(12-u)) := by
  rcases h with ⟨he,_⟩|⟨b,w,ht,hc,_,ho,rfl⟩
  · omega
  refine .inr ⟨b,true::w,by simp [← ht,Nat.add_assoc],hc,hu,?_,?_⟩
  · simpa [ones] using ho
  · rw [numerator,← ht,pow_add,show 13-(u+1) = 12-u by omega,
      show 13-u=12-u+1 by omega,pow_succ]
    ring

theorem Row.finish (h : a.Row t v j u H) (hc : a.Closing t v) :
    ∃ K, a.Closed j K ∧ K ≡ H [MOD 2^t] := by
  rcases h with ⟨_,h⟩|⟨b,w,ht,hl,hv,ho,rfl⟩
  · exact ⟨H,h,Nat.ModEq.refl _⟩
  obtain ⟨T,hT,ok⟩ := hc
  obtain ⟨p,hp,he,hm⟩ := Block.pad_word w (T-b) (by omega)
  obtain ⟨K,hs,hK,hb⟩ := ok j b hl p (by omega) (by omega)
  rw [he,ho,hm] at hK
  exact ⟨K,⟨hs,hb⟩,hK.of_dvd (pow_dvd_pow 2 hT)⟩

theorem Row.clip (h : a.Row t v j u H) (hc : a.Closing t v) (hk : k ≤ v) :
    ∃ K, a.Row t k j (min k u) K ∧ K ≡ H [MOD 2^t] := by
  rcases le_or_gt k u with hu|hu
  · obtain ⟨K,hK,hm⟩ := h.finish hc
    exact ⟨K,.inl ⟨min_eq_left hu,hK⟩,hm⟩
  rw [min_eq_right hu.le]
  rcases h with ⟨he,_⟩|⟨b,w,ht,hl,_,ho,he⟩
  · omega
  exact ⟨H,.inr ⟨b,w,ht,hl,hu.le,ho,he⟩,Nat.ModEq.refl _⟩

theorem Rows.change (h : a.Rows t v s f H) (he : ∀ i < s.length, f i = g i) :
    a.Rows t v s g H := by
  induction s generalizing f g H with
  | nil => exact h
  | cons j s ih =>
    rw [Rows] at h ⊢
    obtain ⟨A,B,rfl,ha,hb⟩ := h
    rw [he 0 (by simp)] at ha
    exact ⟨A,B,rfl,ha,ih hb (fun i hi => he (i+1) (by simpa using hi))⟩

theorem Rows.quiet (h : a.Rows t v s f H) : a.Rows (t+1) v s f H := by
  induction s generalizing f H with
  | nil => exact h
  | cons j s ih =>
    rw [Rows] at h ⊢
    obtain ⟨A,B,rfl,ha,hb⟩ := h
    exact ⟨A,B,rfl,ha.quiet,ih hb⟩

theorem Rows.mark (h : a.Rows t v s f H) (hv : v ≤ 13)
    (hi : i < s.length) (hu : f i < v)
    (he : ∀ j < s.length, g j = f j + if i=j then 1 else 0) :
    a.Rows (t+1) v s g (H + 2^t*3^(12-f i)) := by
  induction s generalizing f g H i with
  | nil => simp at hi
  | cons j s ih =>
    rw [Rows] at h ⊢
    obtain ⟨A,B,rfl,ha,hb⟩ := h
    cases i with
    | zero =>
      have hg : g 0 = f 0 + 1 := by simpa using he 0 (by simp)
      rw [hg]
      refine ⟨_,B,?_,ha.mark hu hv,hb.quiet.change ?_⟩
      · omega
      · intro l hl
        simpa using (he (l+1) (by simpa using hl)).symm
    | succ i =>
      have hg : g 0 = f 0 := by simpa using he 0 (by simp)
      rw [hg,add_assoc]
      refine ⟨A,_,rfl,ha.quiet,ih (i:=i) (f:=fun k => f (k+1)) hb (by simpa using hi) hu ?_⟩
      intro l hl
      simpa using he (l+1) (by simpa using hl)

theorem Rows.clip (h : a.Rows t v s f H) (hc : a.Closing t v) (hk : k ≤ v) :
    ∃ K, a.Rows t k s (fun i => min k (f i)) K ∧ K ≡ H [MOD 2^t] := by
  induction s generalizing f H with
  | nil => exact ⟨H,h,Nat.ModEq.refl _⟩
  | cons j s ih =>
    rw [Rows] at h
    obtain ⟨A,B,rfl,ha,hb⟩ := h
    obtain ⟨C,hc',he⟩ := ha.clip hc hk
    obtain ⟨D,hd,hf⟩ := ih hb
    exact ⟨C+D,by rw [Rows]; exact ⟨C,D,rfl,hc',hd⟩,he.add hf⟩

theorem Rows.finish (h : a.Rows t v s f H) (hc : a.Closing t v) :
    ∃ K, Readings 13 a.x a.y (a.m+a.e) a.cost s K ∧
      K ≤ s.length * a.volume ∧ K ≡ H [MOD 2^t] := by
  induction s generalizing H f with
  | nil =>
    rw [Rows] at h
    subst H
    exact ⟨0,.nil,Nat.zero_le _,Nat.ModEq.refl _⟩
  | cons j s ih =>
    rw [Rows] at h
    obtain ⟨A,B,rfl,ha,hb⟩ := h
    obtain ⟨C,⟨hc',hu⟩,he⟩ := ha.finish hc
    obtain ⟨D,hd,hv,hf⟩ := ih hb
    exact ⟨C+D,.cons hc' hd,by rw [List.length_cons,Nat.succ_mul]; omega,he.add hf⟩

theorem Rows.add (h : a.Rows t v s f H) {ls : List ℕ}
    (hc : ∀ j ∈ ls, a.m+a.e ≤ a.cost j+t)
    (he : ∀ i < ls.length+s.length,
      g i = if i < ls.length then 0 else f (i-ls.length)) :
    a.Rows t v (ls++s) g H := by
  induction ls generalizing g with
  | nil =>
    simp only [List.nil_append]
    apply h.change
    simpa using fun i hi => (he i hi).symm
  | cons j ls ih =>
    have hg : g 0 = 0 := by simpa using he 0 (by simp)
    rw [List.cons_append,Rows,hg]
    refine ⟨0,H,(zero_add H).symm,Row.empty (hc j (by simp)),ih
      (fun l hl => hc l (List.mem_cons_of_mem _ hl)) ?_⟩
    intro i hi
    simpa using he (i+1) (by simp only [List.length_cons]; omega)

#print axioms Rows.mark
#print axioms Rows.clip
#print axioms Rows.finish
#print axioms Rows.add


theorem used_eq (s i : ℕ) : used s i = s / 16^i % 16 := by
  unfold used
  rw [Nat.shiftRight_eq_div_pow,pow_mul]
  rfl

private theorem used_higher {i j s k : ℕ} (h : i < j) :
    used (s+k*16^j) i = used s i := by
  rw [used_eq,used_eq,show j=i+(1+(j-i-1)) by omega,pow_add,pow_add (16:ℕ) 1,pow_one,
    show k*(16^i*(16*16^(j-i-1))) = 16^i*(16*(k*16^(j-i-1))) by ring,
    Nat.add_mul_div_left _ _ (by positivity),Nat.add_mul_mod_self_left]

theorem used_bump {s i j : ℕ} (h : used s i < 15) :
    used (bump s i) j = used s j + if i=j then 1 else 0 := by
  unfold bump
  rcases lt_trichotomy j i with h₀|h₀|h₀
  · simpa [ne_of_gt h₀] using (used_higher (s:=s) (k:=1) h₀)
  · subst j
    rw [ite_eq_left rfl,used_eq,used_eq,
      show s+16^i=s+16^i*1 by simp,Nat.add_mul_div_left _ _ (by positivity)]
    rw [used_eq] at h
    omega
  · rw [ite_eq_right h₀.ne,add_zero,used_eq,used_eq]
    have he : (s+16^i)/16^(i+1)=s/16^(i+1) := by
      rw [used_eq] at h
      rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,
        show s+16^i=s+16^i*1 by simp,Nat.add_mul_div_left _ _ (by positivity)]
      omega
    rw [show j=(i+1)+(j-(i+1)) by omega,pow_add,← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul,he]

private theorem trim_lt (s v n : ℕ) : trim s v n < 16^n := by
  induction n with
  | zero => simp [trim]
  | succ n ih =>
    have h : min v (used s n) ≤ 15 := (min_le_right ..).trans (by unfold used; omega)
    have h' := Nat.mul_le_mul_right (16^n) h
    rw [trim,pow_succ]
    omega

private theorem used_trim {s v n i : ℕ} (hi : i < n) :
    used (trim s v n) i = min v (used s i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [trim]
    by_cases h : i < n
    · rw [used_higher h,ih h]
    have he : i=n := by omega
    subst i
    rw [used_eq,Nat.add_mul_div_right _ _ (by positivity),Nat.div_eq_of_lt (trim_lt ..),zero_add]
    exact Nat.mod_eq_of_lt ((min_le_right ..).trans_lt (by unfold used; omega))

theorem used_carry {b c : Frame} {s i : ℕ} (hn : b.n ≤ c.n) (hi : i < c.n) :
    used (carry b c s) i =
      if i < c.n-b.n then 0 else min c.v (used s (i-(c.n-b.n))) := by
  unfold carry
  split
  · rename_i h
    simpa [used] using (used_higher (s:=0) (k:=trim s c.v b.n) h)
  · rename_i h
    let d := c.n-b.n
    let k := i-d
    have hk : k < b.n := by unfold k d; omega
    trans used (trim s c.v b.n) k
    · rw [used_eq,used_eq,show i=k+d by unfold k d; omega,pow_add]
      rw [Nat.mul_div_mul_right _ _ (by positivity)]
    exact used_trim hk

#print axioms used_bump
#print axioms used_carry

end Physical

end CollatzLocal.Narrow.DensityRoute.Port.Opening
end

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Opening
open Finset _root_.CollatzLocal.Fold CollatzPosDens.Level.FixedTime LiftReplay Bellman

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

namespace Physical

def active (p k : ℕ) := ((Pass.motion p).take k).reverse

theorem active_len {p k : ℕ} (h : k ≤ (Pass.motion p).length) : (active p k).length = k := by
  simp [active,min_eq_left h]

def live (a : Physical) (p : ℕ) : Live
  | [], _, _, H => Readings 13 a.x a.y (a.m+a.e) a.cost (Pass.motion p) H ∧ H ≤ 6*a.volume
  | b::bs, t, s, H =>
    b.f.n ≤ (Pass.motion p).length ∧ b.f.v ≤ 10 ∧
    a.Closing b.e b.f.v ∧ Pass.Ordered p a.m b.f.n b.e b.f.v bs ∧
    a.Rows t b.f.v (active p b.f.n) (used s) H

variable {p : ℕ} {a : Physical} {bs : List Part}

theorem close (av : Available a.x a.y a.m a.e a.U a.cost)
    {v t : ℕ} (hv : v=10 ∨ v=9 ∨ v=8 ∨ v=5)
    (hm : t + Pass.gap v ≤ a.m) : a.Closing t v := by
  rcases hv with rfl|rfl|rfl|rfl
  · exact ⟨_,by norm_num [Pass.gap] at hm; omega,av.short⟩
  · exact ⟨_,by norm_num [Pass.gap] at hm; omega,av.middle⟩
  · exact ⟨_,by norm_num [Pass.gap] at hm; omega,av.long⟩
  · exact ⟨_,by norm_num [Pass.gap] at hm; omega,av.top⟩

theorem machine (av : Available a.x a.y a.m a.e a.U a.cost)
    (hcost : a.cost = Lite.clock p) (he : a.e ≤ 57)
    (hlen : (Pass.motion p).length ≤ 6) : Machine (a.live p) := by
  constructor
  · intro b bs t s H h _
    rw [live] at h ⊢
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.quiet⟩
  · intro b bs t s H i h _ hi hu
    rw [live] at h ⊢
    obtain ⟨hn,hv,hc,ho,hr⟩ := h
    have hi' : i < (active p b.f.n).length := by rwa [active_len hn]
    exact ⟨hn,hv,hc,ho,hr.mark (by omega) hi' hu
      (fun _ _ => used_bump (by omega : used s i < 15))⟩
  · intro b bs s H h
    rw [live] at h
    obtain ⟨hn,hv,hc,ho,hr⟩ := h
    cases bs with
    | nil =>
      rw [Pass.Ordered] at ho
      obtain ⟨K,hk,hb,hm⟩ := hr.finish hc
      unfold active at hk hb
      rw [ho.1,List.take_length] at hk hb
      rw [List.length_reverse] at hb
      refine ⟨K,?_,hm⟩
      rw [live]
      exact ⟨hk.perm (List.reverse_perm _),hb.trans (Nat.mul_le_mul_right _ hlen)⟩
    | cons c cs =>
      rw [Pass.Ordered] at ho
      obtain ⟨h₁,h₂,h₃,h₄,h₅,_,h₆,h₇⟩ := ho
      obtain ⟨K,hk,hm⟩ := hr.clip hc h₃
      refine ⟨K,?_,hm⟩
      rw [live]
      refine ⟨h₂,by omega,close av h₄ h₅,h₇,?_⟩
      let ls := (((Pass.motion p).take c.f.n).drop b.f.n).reverse
      have heq : active p c.f.n = ls ++ active p b.f.n := by
        unfold active ls
        rw [← List.reverse_append,← show ((Pass.motion p).take c.f.n).take b.f.n =
            (Pass.motion p).take b.f.n by rw [List.take_take,min_eq_left h₁],
          List.take_append_drop]
      rw [heq]
      apply hk.add
      · intro j hj
        have := h₆ j (List.mem_reverse.mp hj)
        rw [hcost]
        omega
      · intro i hi
        have hl : ls.length = c.f.n-b.f.n := by
          simp [ls,min_eq_left h₂]
        rw [hl,active_len hn] at hi
        rw [hl]
        exact used_carry h₁ (by omega : i < c.f.n)

theorem start (av : Available a.x a.y a.m a.e a.U a.cost)
    (hcost : a.cost = Lite.clock p) (he : a.e ≤ 57)
    (order : Pass.Ordered p a.m 0 0 10 bs) : a.live p bs 0 0 0 := by
  cases bs with
  | nil =>
    rw [Pass.Ordered] at order
    have hl : (Pass.motion p) = [] := List.length_eq_zero_iff.mp order.1.symm
    rw [live,hl]
    exact ⟨.nil,Nat.zero_le _⟩
  | cons b bs =>
    rw [Pass.Ordered] at order
    obtain ⟨_,hn,hv,ht,hb,_,hs,ho⟩ := order
    rw [live]
    refine ⟨hn,hv,close av ht hb,ho,?_⟩
    have hz : a.Rows 0 b.f.v [] (fun _ => 0) 0 := by rw [Rows]
    have ha : ∀ j ∈ active p b.f.n, a.m+a.e ≤ a.cost j+0 := by
      intro j hj
      have h := hs j (by rw [List.drop_zero]; exact List.mem_reverse.mp hj)
      rw [hcost]
      omega
    simpa only [List.append_nil] using hz.add (g:=used 0) ha (by simp [used])

#print axioms machine
#print axioms start
end Physical

def Angular : Prop :=
  ∀ {M : Live} {m c p : ℕ} {bs : List Part},
    Machine M → M bs 0 0 0 → Bellman.Fits m c p 0 bs → 0 < p →
    Game (frames bs) 0 p →
    Gauss.Expands (Gauss.shift ((c:ℝ)/512)) (range (2^m))
      (fun i j => ∃ H, M [] m 0 H ∧ j ≡ i+H [MOD 2^m])

theorem realizes {p c : ℕ} {bs : List Part}
    (angular : Angular) (hl : (Pass.motion p).length ≤ 6)
    (order : Pass.Ordered p (Lite.mWidth (Lite.old p)) 0 0 10 bs)
    (fit : Bellman.Fits (Lite.mWidth (Lite.old p)) (Lite.shift p) c 0 bs)
    (hc : 0 < c) (game : Game (frames bs) 0 c) :
    Resolves p (Pass.motion p) := by
  intro x y e U _ _ he _ _ av
  let a : Physical := ⟨x,y,Lite.mWidth (Lite.old p),e,U,Lite.clock p⟩
  have h := angular (Physical.machine (a:=a) av rfl he hl)
    (Physical.start av rfl he order) fit hc game
  have eq :
      (fun i j : ℕ => ∃ H, a.live p [] a.m 0 H ∧ j ≡ i+H [MOD 2^a.m]) =
      Displaced x y a.m e U (Lite.clock p) (Pass.motion p) := by
    funext i j
    apply propext
    simp only [Physical.live,Displaced,Physical.volume, a, ← and_assoc]
    rw [show 6 * (2^Lite.mWidth (Lite.old p)*3^14*U) =
      2^Lite.mWidth (Lite.old p)*3^14*(6*U) by ring]
  rw [← eq]
  exact h

def Won (i : ℕ) : Prop := Game (frames (Strategy.parts i)) 0 (Strategy.target i)

theorem physical_profile (avail : Header.Terminal) (angular : Angular)
    (i : ℕ) (hl : 1 ≤ i) (hu : i ≤ 133) (won : Won i) : Lite.Encoded (Lite.profile i) := by
  obtain ⟨ho,hm,ht,hf,hs⟩ := Pass.frozen i hl hu
  obtain ⟨hp,hc,hL,_⟩ := Pass.copies_split_motion i
  exact Pass.measured_encoded ho (physical_lite _ (scene avail hm) hp hc
    (realizes angular hL hs hf ht won))

theorem all_profiles (avail : Header.Terminal) (angular : Angular)
    (won : ∀ i : ℕ, 1 ≤ i → i ≤ 133 → Won i) :
    ∀ i : ℕ, 1 ≤ i → i ≤ 133 → Lite.Encoded (Lite.profile i) :=
  fun i hl hu => physical_profile avail angular i hl hu (won i hl hu)

#print axioms realizes
#print axioms physical_profile
#print axioms all_profiles

end CollatzLocal.Narrow.DensityRoute.Port.Opening
end
