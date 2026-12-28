module
public import D37CurvatureLiteTape
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Bellman.Tape

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {B L : Nat → Nat} {fs : List Frame} {f : Frame}
  {s p q a r j k t i u v z g : Nat}

def Step : List Frame → Nat → Nat → Nat → Prop
  | [], _, _, _ => False
  | b::bs, s, y, r => Epoch b (fun w => Game bs (next b bs w) y) s r

def Frag : List Frame → Nat → Nat → Nat → Prop
  | [], _, _, _ => False
  | b::bs, s, p, a =>
    ∀ u : Nat, a^2 ≤ u → u ≤ p^2 →
      ∃ y r : Nat, min (u+1) (p^2) ≤ y^2 ∧
        p^2*den b ≤ u*den b + 4*r^2 ∧
        Epoch b (fun w => Game bs (next b bs w) y) s r

theorem thin (h : Game fs s q) (le : p ≤ q) : Game fs s p := by
  cases fs with
  | nil => exact h
  | cons b bs =>
    rw [Game] at h ⊢
    intro u hu
    have sq := Nat.pow_le_pow_left le 2
    obtain ⟨y,r,h₁,h₂,h₃⟩ := h u (Nat.le_trans hu sq)
    exact ⟨y,r,by omega,
      Nat.le_trans (Nat.mul_le_mul_right _ sq) h₂,h₃⟩

theorem Step.thin (h : Step fs s q r) (le : p ≤ q) : Step fs s p r := by
  cases fs with
  | nil => exact h
  | cons b bs =>
    rw [Step] at h ⊢
    induction h with
    | stop h => exact .stop (Tape.thin h le)
    | mono h hi hc _ hr ih => exact .mono (Tape.thin h le) hi hc ih hr
    | pair h hi hc hj hd he _ _ hl hr ih ig =>
      exact .pair (Tape.thin h le) hi hc hj hd he ih ig hl hr

theorem Frag.thin (h : Frag fs s q a) (le : p ≤ q) : Frag fs s p a := by
  cases fs with
  | nil => exact h
  | cons b bs =>
    rw [Frag] at h ⊢
    intro u ha hu
    have sq := Nat.pow_le_pow_left le 2
    obtain ⟨y,r,h₁,h₂,h₃⟩ := h u ha (Nat.le_trans hu sq)
    exact ⟨y,r,by omega,
      Nat.le_trans (Nat.mul_le_mul_right _ sq) h₂,h₃⟩

theorem Frag.full (h : Frag fs s p 0) : Game fs s p := by
  cases fs with
  | nil => trivial
  | cons b bs =>
    rw [Game]
    rw [Frag] at h
    exact fun u hu => h u (by simp) hu

def Good (B : Nat → Nat) (z : Nat) : Prop :=
  if kind z = 0 then Step (layers B (ix z)) (state z) (level z) (weight z)
  else Frag (layers B (ix z)) (state z) (level z) (weight z)

def Prior (B L : Nat → Nat) (t : Nat) :=
  ∀ k, 0 < k → k < t → Good B (L k)

theorem Prior.step (h : Prior B L t)
    (l : link L t k 0 i s p = true) :
    Step (layers B i) s (level (L k)) (weight (L k)) ∧ p ≤ level (L k) := by
  simp only [link,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at l
  obtain ⟨hk,kt,tag,ixk,sk,pk⟩ := l
  have v := h k hk kt
  rw [Good,ite_eq_left tag,ixk,sk] at v
  exact ⟨v,pk⟩

theorem Prior.frag (h : Prior B L t)
    (l : link L t k 1 i s p = true) : Frag (layers B i) s p (weight (L k)) := by
  simp only [link,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at l
  obtain ⟨hk,kt,tag,ixk,sk,pk⟩ := l
  have v := h k hk kt
  rw [Good,ite_eq_right (by omega),ixk,sk] at v
  exact v.thin pk

theorem layout (hg : down (B i) < i) :
    layers B i = frame (B i) :: layers B (down (B i)) := by
  rw [layers]
  simp [hg]

theorem Prior.out (h : Prior B L t)
    (e : exit B L f t z g = true) :
    Game (layers B g) (next f (layers B g) (state z)) (level z) := by
  unfold exit at e
  split at e
  · subst g
    have he : layers B 0 = [] := by rw [layers]; simp
    rw [he,Game]; trivial
  simp only [Bool.and_eq_true,decide_eq_true_eq,and_assoc] at e
  obtain ⟨hg,l,hz⟩ := e
  have w := h.frag l
  rw [hz] at w
  have r := w.full
  rw [layout hg] at r ⊢
  exact r

theorem Prior.marked (h : Prior B L t) (hs : layers B (ix z) = f::fs)
    (l : mark L f t z k i = true) :
    i < f.n ∧ used (state z) i < f.v ∧
      Epoch f (fun w => Game fs (next f fs w) (level z))
        (bump (state z) i) (weight (L k)) := by
  simp only [mark,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at l
  obtain ⟨hi,hc,link⟩ := l
  obtain ⟨hw,hle⟩ := h.step link
  have hm := hw.thin hle
  rw [hs,Step] at hm
  exact ⟨hi,hc,hm⟩

theorem Prior.moves (h : Prior B L t) (hs : layers B (ix z) = f::fs)
    (l : branches L f t z = true)
    (out : Game fs (next f fs (state z)) (level z)) :
    Step (f::fs) (state z) (level z) (weight z) := by
  rw [Step]
  unfold branches at l
  split at l
  · rename_i e
    rw [e]
    exact .stop out
  rw [Bool.and_eq_true] at l
  obtain ⟨l₁,l₂⟩ := l
  obtain ⟨hi,hc,ha⟩ := h.marked hs l₁
  split at l₂
  · exact .mono out hi hc ha (of_decide_eq_true l₂)
  simp only [Bool.and_eq_true,decide_eq_true_eq,and_assoc] at l₂
  obtain ⟨l,ne,le⟩ := l₂
  obtain ⟨hj,hd,hb⟩ := h.marked hs l
  unfold fare at le
  split at le
  · exact .pair out hi hc hj hd ne ha hb (by assumption) le
  exact .pair out hj hd hi hc (Ne.symm ne) hb ha (by omega) le

theorem Prior.piece (h : Prior B L t) (hs : layers B (ix z) = f::fs)
    (l : piece L f t z = true) :
    Frag (f::fs) (state z) (level z) (weight z) := by
  rw [Frag]
  intro u hu hu'
  simp only [Tape.piece,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at l
  obtain ⟨l,d,rest⟩ := l
  obtain ⟨he,_⟩ := h.step l
  rw [hs,Step] at he
  have budget := Nat.le_trans d (Nat.add_le_add_right (Nat.mul_le_mul_right _ hu) _)
  by_cases e : level z ≤ level (L (x z))
  · exact ⟨_,_,Nat.le_trans (Nat.min_le_right _ _) (Nat.pow_le_pow_left e 2), budget,he⟩
  by_cases p : u+1 ≤ (level (L (x z)))^2
  · exact ⟨_,_,Nat.le_trans (Nat.min_le_left _ _) p,budget,he⟩
  rw [ite_eq_right e] at rest
  simp only [Bool.and_eq_true,decide_eq_true_eq] at rest
  have nx := h.frag rest.1
  rw [hs,Frag] at nx
  exact nx u (Nat.le_trans (Nat.pow_le_pow_left rest.2 2) (by omega)) hu'

theorem Prior.pass (h : Prior B L t) (l : check B L t = true) : Good B (L t) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at l
  obtain ⟨le,l⟩ := l
  have hs := layout le
  unfold Good
  rw [hs]
  split
  · rename_i e
    rw [ite_eq_left e,Bool.and_eq_true] at l
    exact h.moves hs l.2 (h.out l.1)
  rename_i e
  rw [ite_eq_right e] at l
  exact h.piece hs l

theorem sound {N : Nat} (h : Verified B L N) : Prior B L (N+1) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk hu
    have prior : Prior B L k := fun j hj hj' => ih j hj' hj (by omega)
    exact prior.pass (h k hk (by omega))

theorem game {N k f p : Nat} (h : Verified B L N) (g : reply L N k f p = true) :
    Game (layers B f) 0 p := by
  simp only [reply,Bool.and_eq_true,decide_eq_true_eq] at g
  have r := (sound h).frag g.1
  rw [g.2] at r
  exact r.full

#print axioms thin
#print axioms sound
#print axioms game
end CollatzLocal.Narrow.DensityRoute.Port.Bellman.Tape
end
