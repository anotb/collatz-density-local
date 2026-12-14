module

public import Level.Count.Shift.ShiftOffers
public import Level.Count.Comparison.CompactPayload
public import Level.Count.Selection.ProfileRecurrence
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.ModEq

/-!
# Balancing a group of equal-capacity rows

The remaining lengths of any two rows differ by at most two. A mark
always uses a longest row of the chosen parity. Hence parity and the
number of remaining slots are sufficient for the transition law.
-/

@[expose] public section
namespace CollatzLocal.Narrow.LiftReplay

open Finset Gauss

structure Group (n cap : ℕ) where
  left : Fin n → ℕ
  bounded : ∀ i, left i ≤ cap
  spread : ∀ i j, left i ≤ left j + 2

namespace Group
variable {n cap : ℕ} {g : Group n cap}

def start (n cap : ℕ) : Group n cap :=
  ⟨fun _ => cap,fun _ => le_rfl,fun _ _ => Nat.le_add_right _ _⟩

def slots (g : Group n cap) := ∑ i, g.left i

def odds (g : Group n cap) := ∑ i, g.left i % 2

def score (g : Group n cap) := potential n g.slots g.odds

theorem score_start (n cap : ℕ) : (start n cap).score = radius n cap := by
  simp [score, slots, odds, start, radius, smul_eq_mul]

theorem slots_le (g : Group n cap) : g.slots ≤ n * cap := by
  simpa [slots, smul_eq_mul] using sum_le_sum (s := (univ : Finset (Fin n)))
    (f := g.left) (g := fun _ => cap) (fun i _ => g.bounded i)

theorem odds_le (g : Group n cap) : g.odds ≤ n := by
  simpa [odds, smul_eq_mul] using sum_le_sum (s := (univ : Finset (Fin n)))
    (f := fun i => g.left i % 2) (g := fun _ => (1:ℕ)) (fun i _ => by omega)

structure Pick (g : Group n cap) (i : Fin n) : Prop where
  live : 0 < g.left i
  longest : ∀ j, g.left j % 2 = g.left i % 2 → g.left j ≤ g.left i

variable {i : Fin n}

def Pick.after (p : Pick g i) : Group n cap where
  left j := g.left j - if j = i then 1 else 0
  bounded j := (Nat.sub_le _ _).trans (g.bounded j)
  spread j k := by
    have h := g.spread j k
    by_cases hki : k = i
    · subst k
      have ht : g.left j ≤ g.left i + 1 := by
        by_contra! hn
        have he := p.longest j (by omega)
        omega
      have := p.live
      split_ifs <;> omega
    split_ifs <;> omega

theorem Pick.slots (p : Pick g i) : p.after.slots + 1 = g.slots := by
  have h : (∑ j : Fin n, if j = i then 1 else 0 : ℕ) = 1 := by simp
  unfold Group.slots
  rw [← h, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  unfold Pick.after
  have := p.live
  by_cases he : j = i
  · subst j
    simp [Nat.sub_add_cancel this]
  simp [he]

theorem Pick.odds (p : Pick g i) :
    p.after.odds + g.left i % 2 = g.odds + (1 - g.left i % 2) := by
  have h (k : ℕ) : (∑ j : Fin n, if j = i then k else 0) = k := by simp
  unfold Group.odds
  conv_lhs => rhs; rw [← h (g.left i % 2)]
  conv_rhs => rhs; rw [← h (1 - g.left i % 2)]
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  have := p.live
  by_cases he : j = i
  · subst j
    simp only [Pick.after,ite_true]
    omega
  simp [Pick.after,he]

private theorem pick (g : Group n cap) (p : ℕ)
    (h : ∃ i, 0 < g.left i ∧ g.left i % 2 = p) :
    ∃ i, Pick g i ∧ g.left i % 2 = p := by
  obtain ⟨j,hj,hp⟩ := h
  let S := univ.filter fun i => g.left i % 2 = p
  obtain ⟨i,hi,hm⟩ := exists_max_image S g.left ⟨j,mem_filter.mpr ⟨mem_univ _,hp⟩⟩
  have he := (mem_filter.mp hi).2
  exact ⟨i,⟨hj.trans_le (hm _ (mem_filter.mpr ⟨mem_univ _,hp⟩)),
    fun t ht => hm t (mem_filter.mpr ⟨mem_univ _,ht.trans he⟩)⟩,he⟩

theorem odd_available (g : Group n cap) (h : 0 < g.odds) :
    ∃ i, Pick g i ∧ g.left i % 2 = 1 := by
  apply pick
  by_contra! hn
  have he : g.odds = 0 := by
    apply sum_eq_zero
    intro i _
    have := hn i
    omega
  omega

theorem even_available (g : Group n cap) (h : g.odds < n) (hs : g.odds < g.slots) :
    ∃ i, Pick g i ∧ g.left i % 2 = 0 := by
  apply pick
  obtain ⟨i,hi⟩ : ∃ i, g.left i % 2 = 0 := by
    by_contra! hn
    have h₁ (j : Fin n) : g.left j % 2 = 1 := by have := hn j; omega
    have he : g.odds = n := by simp [odds,h₁]
    omega
  by_contra! hn
  have hz : g.left i = 0 := by have := hn i; omega
  have he : g.odds = g.slots := by
    apply sum_congr rfl
    intro j _
    have := hn j
    have := g.spread j i
    omega
  omega

/-- Multiplication by u represents the common odd scaling. The final
r-th digit has exponent zero. Each mark decreases that exponent by one. -/
def coeff (r cap : ℕ) (u : ℤ) (k : ℕ) : ℤ :=
  u * 3 ^ (r - 1 - (cap - k))

def step (r : ℕ) (u : ℤ) (g : Group n cap) (v : ℤ) (t : Group n cap) : Prop :=
  ∃ (i : Fin n) (p : Pick g i), v = coeff r cap u (g.left i) ∧ t = p.after

private theorem coeff_mod (r cap : ℕ) (u : ℤ) (k : ℕ) :
    coeff r cap u k ≡ u * (-1) ^ (r-1-(cap-k)) [ZMOD 4] :=
  ((show (3 : ℤ) ≡ -1 [ZMOD 4] by decide).pow _).mul_left _

private theorem coeff_odd (r cap : ℕ) {u : ℤ} (hu : u % 2 = 1) (k : ℕ) :
    coeff r cap u k % 2 = 1 := by
  have h := ((show (3 : ℤ) ≡ 1 [ZMOD 2] by decide).pow (r-1-(cap-k))).mul_left u
  rw [one_pow, mul_one] at h
  exact h.eq.trans hu

private theorem opposite {r a b : ℕ} (u : ℤ) (hr : cap ≤ r)
    (ha : 0 < a) (ha' : a ≤ cap) (hb : 0 < b) (hb' : b ≤ cap)
    (h : a%2 ≠ b%2) :
    (coeff r cap u a + coeff r cap u b) % 4 = 0 := by
  have e : (-1 : ℤ) ^ (r-1-(cap-a)) = -((-1 : ℤ) ^ (r-1-(cap-b))) := by
    have hp (d : ℕ) : (-1 : ℤ)^d = (-1 : ℤ)^(d%2) := by
      calc
        _ = (-1 : ℤ) ^ (d%2 + 2*(d/2)) := by rw [Nat.mod_add_div]
        _ = _ := by rw [pow_add, pow_mul]; norm_num
    rw [hp (r-1-(cap-a)), hp (r-1-(cap-b))]
    rcases (by omega : ((r-1-(cap-a))%2=0 ∧ (r-1-(cap-b))%2=1) ∨
       ((r-1-(cap-a))%2=1 ∧ (r-1-(cap-b))%2=0)) with ⟨e,f⟩ | ⟨e,f⟩ <;>
      rw [e,f] <;> norm_num
  have hc := (coeff_mod r cap u a).add (coeff_mod r cap u b)
  rw [e, mul_neg, neg_add_cancel] at hc
  exact hc.eq.trans (by decide)

private theorem score_odd (p : Pick g i) (h : g.left i % 2 = 1) :
    p.after.score = potential n (g.slots-1) (g.odds-1) := by
  unfold score
  rw [show p.after.slots = g.slots-1 by have := p.slots; omega,
      show p.after.odds = g.odds-1 by have := p.odds; omega]

private theorem score_even (p : Pick g i) (h : g.left i % 2 = 0) :
    p.after.score = potential n (g.slots-1) (g.odds+1) := by
  unfold score
  rw [show p.after.slots = g.slots-1 by have := p.slots; omega,
      show p.after.odds = g.odds+1 by have := p.odds; omega]

private theorem only {r : ℕ} {u : ℤ} (hu : u%2 = 1)
    (p : Pick g i) (h : g.score ≤ p.after.score + 1000) :
    Response (step r u) score g :=
  ⟨_,_,⟨i,p,rfl,rfl⟩,coeff_odd _ _ hu _, by omega, .inl h⟩

private theorem preferred {r : ℕ} {u : ℤ} (hu : u%2 = 1) (hr : cap ≤ r)
    {j : Fin n} (p : Pick g i) (q : Pick g j) (hpar : g.left i % 2 ≠ g.left j % 2)
    (hle : q.after.score ≤ p.after.score) (he : g.score = both q.after.score p.after.score) :
    Response (step r u) score g := by
  obtain ⟨hl,hh⟩ := both_bound hle
  rw [← he] at hl hh
  let d := min 661 (p.after.score-q.after.score)
  have hd : d ≤ 661 := min_le_left _ _
  have hlo : costLo d ≤ 1414 := by unfold costLo costHi; omega
  refine ⟨p.after,_,⟨i,p,rfl,rfl⟩,coeff_odd _ _ hu _,hl.trans (Nat.add_le_add_left hlo _),?_⟩
  rcases hh with h | h
  · exact .inl h
  exact .inr ⟨q.after,_,d,⟨j,q,rfl,rfl⟩,
    opposite u hr p.live (g.bounded i) q.live (g.bounded j) hpar,hd,hl,h⟩

theorem offers {r : ℕ} {u : ℤ} (hu : u % 2 = 1)
    (hn : n ≤ 18) (hcap : cap ≤ 18) (hr : cap ≤ r) :
    Offers (S := Group n cap) (step r u) score := by
  intro g hscore
  have hk : 0 < g.slots := by
    by_contra! h
    rw [score, Nat.eq_zero_of_le_zero h, potential_zero] at hscore
    omega
  have hslots := g.slots_le
  have hn' : 0 < n := Nat.pos_of_ne_zero (fun hz => (hk.trans_le hslots).ne' (by rw [hz,zero_mul]))
  have hk' : g.slots ≤ 18*n :=
    hslots.trans (by rw [mul_comm 18 n]; exact Nat.mul_le_mul_left _ hcap)
  have hs := potential_step hn' hn hk hk' g.odds_le
  change g.score = _ at hs
  unfold potentialNext at hs
  by_cases hj : g.odds = 0
  · obtain ⟨i,p,hi⟩ := g.even_available (by omega) (by omega)
    exact only hu p (by rw [score_even p hi,hs]; simp only [ite_eq_left hj, le_refl])
  obtain ⟨i,p,hi⟩ := g.odd_available (by omega)
  by_cases he : g.odds < n ∧ g.odds < g.slots
  · obtain ⟨j,q,hj'⟩ := g.even_available he.1 he.2
    have heq : g.score = both p.after.score q.after.score := by
      rw [score_odd p hi, score_even q hj']
      simpa only [ite_eq_right hj, ite_eq_left he] using hs
    rcases le_total p.after.score q.after.score with h | h
    · exact preferred hu hr q p (by omega) h heq
    exact preferred hu hr p q (by omega) h
      (by rw [heq]; unfold both; rw [max_comm p.after.score, min_comm p.after.score])
  exact only hu p (by rw [score_odd p hi,hs]; simp only [ite_eq_right hj,ite_eq_right he,le_refl])

variable {g' : Group n cap} {r d m x : ℕ} {u v : ℤ}

theorem step.decreases (h : step r u g v g') (hn : n ≤ 18) (hc : cap ≤ 18) :
    g'.score ≤ g.score := by
  obtain ⟨i,p,_,rfl⟩ := h
  have hk : 0 < g.slots := by have := p.slots; omega
  have hn' : 0 < n := (Nat.zero_le i.val).trans_lt i.isLt
  have hk' : g.slots ≤ 18 * n :=
    g.slots_le.trans (by rw [mul_comm 18 n]; exact Nat.mul_le_mul_left _ hc)
  have hs := potential_step hn' hn hk hk' g.odds_le
  change g.score = _ at hs
  rw [hs]
  rcases (show g.left i % 2 = 0 ∨ g.left i % 2 = 1 by omega) with he | ho
  · have h₁ : g.odds < n := by
      have hh := sum_lt_sum (s := (univ : Finset (Fin n)))
        (f := fun j => g.left j % 2) (g := fun _ => (1:ℕ))
        (fun j _ => by omega) ⟨i,mem_univ _, by omega⟩
      simpa [odds,smul_eq_mul] using hh
    have h₂ : g.odds < g.slots := by
      have := p.live
      exact sum_lt_sum (fun j _ => Nat.mod_le _ _) ⟨i,mem_univ _, by omega⟩
    rw [score_even p he]
    simp only [potentialNext,ite_eq_left (And.intro h₁ h₂),both]
    split <;> omega
  have hpos : 0 < g.odds := by have := p.odds; omega
  rw [score_odd p ho]
  simp only [potentialNext, ite_eq_right hpos.ne',both]
  split <;> omega

def Written (g : Group n cap) (r d x : ℕ) : Prop :=
  Block.Payload r d (fun i => cap - g.left i) x

theorem written_start (n cap r d : ℕ) : (start n cap).Written r d 0 := by
  simpa only [Written,start,Nat.sub_self] using Block.Payload.start r n d

theorem Written.step_at (h : g.Written r d x) (ht : step r u g v g') (hc : cap ≤ r) :
    ∃ y, g'.Written r (d+1) y ∧ u * y = u * x + 2 ^ d * v := by
  obtain ⟨i,p,rfl,rfl⟩ := ht
  have hi : cap - g.left i < r := by have := p.live; have := g.bounded i; omega
  have hw := Block.Payload.hit h i hi
  have he : (fun j => cap - p.after.left j) =
      (fun j => cap - g.left j + if j=i then 1 else 0) := by
    funext j
    have := p.live
    have := g.bounded i
    by_cases hj : j = i
    · subst j
      simp only [Pick.after, ite_true]
      omega
    simp [Pick.after,hj]
  unfold Written
  rw [he]
  refine ⟨_,hw,?_⟩
  unfold coeff
  push_cast
  ring

theorem Written.advance (h : g.Written r d x)
    (hp : Path (step r u) m g g' v) (hc : cap ≤ r) :
    ∃ y, g'.Written r (d+m) y ∧ u * y = u * x + 2 ^ d * v := by
  induction hp generalizing d x with
  | stop => exact ⟨x,h,by simp⟩
  | @skip m s t v _ ih =>
    obtain ⟨y,hy,he⟩ := ih (d := d+1) (Block.Payload.skip h)
    refine ⟨y,by rw [show d+(m+1) = d+1+m by omega]; exact hy,?_⟩
    rw [he,pow_succ]
    ring
  | @take m s t p v z a _ ih =>
    obtain ⟨z,hz,he⟩ := h.step_at a hc
    obtain ⟨y,hy,he'⟩ := ih hz
    refine ⟨y,by rw [show d+(m+1) = d+1+m by omega]; exact hy,?_⟩
    rw [he',he,pow_succ]
    ring

end Group

/-- Group number i+1 becomes available after the first x i positions. -/
abbrev Family (f : ℕ → ℕ) (cap : ℕ) := ∀ i : ℕ, Group (f (i+1)) cap

namespace Family

variable {f : ℕ → ℕ} {cap : ℕ}

def start (f : ℕ → ℕ) (cap : ℕ) : Family f cap := fun i => Group.start (f (i+1)) cap

abbrev score (g : ℕ) : Family f cap → ℕ :=
  parallelScore (S := fun i => Group (f (i+1)) cap) (range g) (fun _ => Group.score)

abbrev step (r : ℕ) (u : ℤ) (g : ℕ) : Family f cap → ℤ → Family f cap → Prop :=
  parallelEdge (S := fun i => Group (f (i+1)) cap) (range g) (fun _ => Group.step r u)

def Drew (r : ℕ) (x : ℕ → ℕ) (g t : ℕ) (s : Family f cap) (V : ℕ) : Prop :=
  (∀ i, g ≤ i → s i = Group.start (f (i+1)) cap) ∧
  ∃ Z : ℕ → ℕ, (∀ i, i < g → (s i).Written r (t - x i) (Z i)) ∧
    (∑ i ∈ range g, 2 ^ x i * Z i) = V

end Family

end CollatzLocal.Narrow.LiftReplay
end
