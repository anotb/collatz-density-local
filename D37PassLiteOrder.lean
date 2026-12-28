module
public import D37PassLiteCover
public import D37CurvatureLiteMachine

/-! Check the release condition and angular slack over the same list of parts. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Pass

def gap (v : ℕ) := if v=10 then 584 else if v=9 then 164 else if v=8 then 64 else 0

def Ordered (p m : ℕ) : ℕ → ℕ → ℕ → List Bellman.Part → Prop
  | k, t, _, [] => k=(motion p).length ∧ t=m
  | k, t, v, b::bs =>
    k ≤ b.f.n ∧ b.f.n ≤ (motion p).length ∧ b.f.v ≤ v ∧
    (b.f.v=10 ∨ b.f.v=9 ∨ b.f.v=8 ∨ b.f.v=5) ∧
    b.e + gap b.f.v ≤ m ∧ t ≤ b.e ∧
    (∀ j ∈ ((motion p).take b.f.n).drop k, m+57 ≤ Lite.clock p j+t) ∧
    Ordered p m b.f.n b.e b.f.v bs


def orderCheck (p m c r : ℕ) : ℕ → ℕ → ℕ → List Bellman.Part → Bool
  | k,t,_,[] => decide (k=(motion p).length ∧ t=m)
  | k,t,v,b::bs =>
    decide (k ≤ b.f.n ∧ b.f.n ≤ (motion p).length ∧ b.f.v ≤ v ∧
      (b.f.v=10 ∨ b.f.v=9 ∨ b.f.v=8 ∨ b.f.v=5) ∧
      b.e+gap b.f.v ≤ m ∧ t ≤ b.e ∧
      b.e ≤ m ∧ m ≤ 3400 ∧ b.f.v ≤ 13 ∧
      (b.f.v=5 → b.e-t=64) ∧
      (1000*c)^2 * Bellman.Slack b t ≤ (512*r)^2 * Bellman.den b.f) &&
    (((motion p).take b.f.n).drop k).all (fun j => decide (m+57 ≤ Lite.clock p j+t)) &&
    orderCheck p m c r b.f.n b.e b.f.v bs

theorem orderCheck_sound {p m c r k t v : ℕ} {bs : List Bellman.Part}
    (h : orderCheck p m c r k t v bs = true) :
    Bellman.Fits m c r t bs ∧ Ordered p m k t v bs := by
  induction bs generalizing k t v with
  | nil =>
    simp only [orderCheck,decide_eq_true_eq] at h
    exact ⟨by rw [Bellman.Fits]; exact h.2,by rw [Ordered]; exact h⟩
  | cons b bs ih =>
    simp only [orderCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
    obtain ⟨⟨⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩,ha⟩,tail⟩ := h
    obtain ⟨fit,order⟩ := ih tail
    rw [Bellman.Fits,Ordered]
    exact ⟨⟨h₆,h₇,h₈,h₉,h₁₀,h₁₁,fit⟩,⟨h₁,h₂,h₃,h₄,h₅,h₆,ha,order⟩⟩

#print axioms orderCheck_sound
end CollatzLocal.Narrow.DensityRoute.Port.Pass
end
