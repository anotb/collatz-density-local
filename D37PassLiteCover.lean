module
public import D37LiteBook
public import D37LiteGeom

/-! Slot order and measured lower-window releases for the selected calendar. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Pass
open _root_.CollatzLocal.Narrow.LiftReplay
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

def Fit (p : ℕ) := 2 ≤ Lite.num p 0 ∧ (Lite.model p).mass ≤ 8
def lead (p : ℕ) := if 3 ≤ Lite.num p 0 then 0 else 1
def lows (p : ℕ) := ((Lite.model p).copies id).drop 3
def motion (p : ℕ) := lows p ++ [lead p]

def fitsCode (p : ℕ) : Bool :=
  decide (2 ≤ Lite.num p 0 ∧ (Lite.model p).mass ≤ 8 ∧
    (3 ≤ Lite.num p 0 ∨ (Lite.num p 0 = 2 ∧ Lite.num p 1 = 1)) ∧
    121 ≤ Lite.clock p (lead p) ∧ 0 < Lite.old p)

theorem fit_table : Lite.pack (fun i => fitsCode (Lite.profile i)) 1 133 = true :=
  by decide +kernel

theorem fit_fields (i : ℕ) :
    let p := Lite.profile i
    2 ≤ Lite.num p 0 ∧ (Lite.model p).mass ≤ 8 ∧
    (3 ≤ Lite.num p 0 ∨ (Lite.num p 0 = 2 ∧ Lite.num p 1 = 1)) ∧
    121 ≤ Lite.clock p (lead p) ∧ 0 < Lite.old p := by
  obtain ⟨j,hj,hj',he⟩ := Lite.profile_range i
  rw [he]
  exact of_decide_eq_true (Lite.in_pack fit_table hj (by omega))

theorem fit (i : ℕ) : Fit (Lite.profile i) :=
  ⟨(fit_fields i).1,(fit_fields i).2.1⟩

theorem copies_split (p : ℕ) (h : Fit p) :
    let s := (Lite.model p).copies id
    s = 0::0::s.drop 2 ∧ 78 ≤ Lite.clock p 0 ∧ (s.drop 2).length ≤ 6 := by
  dsimp only
  refine ⟨?_,Nat.le_add_right _ _,?_⟩
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h.1
    rw [Nat.add_comm] at hk
    simp only [Profile.copies,Lite.model,hk,List.replicate_succ,id_eq,List.cons_append,
      List.drop_succ_cons,List.drop_zero]
  · rw [List.length_drop,Profile.copies_length]
    have := h.2
    omega

theorem head_row (p : ℕ)
    (h : 3 ≤ Lite.num p 0 ∨ (Lite.num p 0 = 2 ∧ Lite.num p 1 = 1)) :
    (Lite.model p).copies id = 0::0::lead p::lows p := by
  rcases h with h | ⟨h₀,h₁⟩
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm] at hk
    rw [lead,ite_eq_left h]
    simp only [lows,Profile.copies,Lite.model,hk,List.replicate_succ,id_eq,List.cons_append,
      List.drop_succ_cons,List.drop_zero]
  · simp [lows,Profile.copies,Lite.model,lead,h₀,h₁,List.replicate_succ]

theorem copies_split_motion (i : ℕ) :
    let p := Lite.profile i
    (0::0::motion p).Perm ((Lite.model p).copies id) ∧
      78 ≤ Lite.clock p 0 ∧ (motion p).length ≤ 6 ∧ 121 ≤ Lite.clock p (lead p) := by
  let p := Lite.profile i
  have hp : (0::0::motion p).Perm ((Lite.model p).copies id) := by
    rw [head_row p (fit_fields i).2.2.1]
    exact List.Perm.cons _ (List.Perm.cons _ (List.perm_append_comm (l₁:=lows p) (l₂:=[lead p])))
  refine ⟨hp,(copies_split _ (fit i)).2.1,?_,(fit_fields i).2.2.2.1⟩
  have hl := hp.length_eq
  rw [List.length_cons,List.length_cons,Profile.copies_length] at hl
  have hh : (Lite.model p).mass ≤ 8 := (fit i).2
  change (motion p).length ≤ 6
  omega

#print axioms fit_table
#print axioms fit
#print axioms copies_split
#print axioms copies_split_motion
end CollatzLocal.Narrow.DensityRoute.Port.Pass
end
