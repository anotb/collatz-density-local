module
public import FanDecodeDigit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Decoder normalization at one block

The common normalization pool sums the candidate weights times the
sizes of the next cohorts. At every occupied state, it is D for the
observed block times the current cohort size.
-/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset Predict
set_option maxHeartbeats 900000

namespace Prefix

def slots (A : Finset ℕ) (r : ℕ → ℕ) (i Z J : ℕ) : ℝ :=
  (cohort A r i (pin i Z J)).card

def pool (A : Finset ℕ) (r : ℕ → ℕ) (Q : Bool → ℝ) (i d k Z J : ℕ) : ℝ :=
  2^d * ∑ v ∈ words d, qprod Q v * slots A r (i+d) (nextZ i k Z v) J

def value (A : Finset ℕ) (r : ℕ → ℕ) (Q : Bool → ℝ) (i : ℕ) (ds : List ℕ)
    (a : Item) : ℝ :=
  2^ds.sum * qprod Q a.2 / denom A r Q a.1 i ds a.2

def block (n : ℕ) (a : Item) : List Bool := a.2.drop n
def cut (n : ℕ) (a : Item) : Item := (a.1,a.2.take n)

structure Node (A : Finset ℕ) (r : ℕ → ℕ) (i n k Z J : ℕ) (a : Item) : Prop where
  mem : a.1 ∈ A
  len : a.2.length = n
  weight : rank a.2 = k
  eqn : r a.1 + J = Z + 2^i*num a.2

variable {A : Finset ℕ} {r : ℕ → ℕ} {Q : Bool → ℝ}
  {i n d k Z J : ℕ} {a c : Item} {u : List Bool}

theorem slots_nonneg (A : Finset ℕ) (r : ℕ → ℕ) (i Z J : ℕ) : 0 ≤ slots A r i Z J :=
  Nat.cast_nonneg _

theorem Node.slots_pos (h : Node A r i n k Z J a) : 0 < slots A r i Z J := by
  rw [slots,pin_code h.eqn]
  exact cohort_pos r h.mem i

theorem recover (n : ℕ) (a : Item) : (cut n a).2 ++ block n a = a.2 :=
  List.take_append_drop _ _

theorem cut_inj (ha : block n a = u) (hc : block n c = u) (he : cut n a = cut n c) :
    a = c := by
  have h := congrArg Prod.fst he
  refine Prod.ext h ?_
  rw [← recover n a, ← recover n c, he, ha, hc]

theorem Node.length_block (h : Node A r i (d+n) k Z J a) : (block n a).length = d := by
  rw [block,List.length_drop,h.len,Nat.add_sub_cancel]

theorem Node.trim (h : Node A r i (d+n) k Z J a) (hu : block n a = u) :
    Node A r (i+d) n (k-rank u) (nextZ i k Z u) J (cut n a) := by
  subst u
  obtain ⟨hk,hz⟩ := peel (x:=r a.1) (i:=i) (Z:=Z) (J:=J) (k:=k) (w:=(cut n a).2) h.length_block (by rw [recover,h.weight])
    (by rw [recover]; exact h.eqn)
  exact ⟨h.mem,by rw [cut,List.length_take,h.len,Nat.min_eq_left (by omega)],hk,hz⟩

theorem Node.pool_eq (h : Node A r i (d+n) k Z J a) (hd : d ≤ 2) :
    pool A r Q i d k Z J = D A r Q a.1 i d k (block n a) * slots A r i Z J := by
  have hc := h.trim (u:=block n a) rfl
  rw [pool,D,mul_assoc,sum_mul]
  refine congrArg (fun x : ℝ => 2^d * x) (sum_congr rfl ?_)
  intro v _
  rw [theta,mul_assoc,slots,slots,pin_code h.eqn,
      pin_shift hd hc.eqn,div_mul_cancel₀ _ (cohort_pos r h.mem i).ne']
  rfl

theorem Node.pool_pos (h : Node A r i (d+n) k Z J a) (hd : d ≤ 2) (hQ : ∀ e, 0 < Q e) :
    0 < pool A r Q i d k Z J := by
  rw [h.pool_eq hd]
  exact mul_pos (D_pos hQ h.mem h.length_block) h.slots_pos

theorem reweight {ds : List ℕ} (h : Node A r i (d+ds.sum) k Z J a)
    (hd : d ≤ 2) (hQ : ∀ e, 0 < Q e) (hu : block ds.sum a = u) :
    value A r Q i (d::ds) a * pool A r Q i d k Z J =
      2^d * (qprod Q u * value A r Q (i+d) ds (cut ds.sum a)) * slots A r i Z J := by
  subst u
  have hq : qprod Q a.2 = qprod Q (cut ds.sum a).2 * qprod Q (block ds.sum a) := by
    rw [← append_qprod,recover]
  have hb := D_pos (r:=r) (i:=i) (k:=k) hQ h.mem h.length_block
  have ht := denom_pos (r:=r) (i:=i+d) (ds:=ds) hQ h.mem (h.trim (u:=block ds.sum a) rfl).len
  rw [h.pool_eq hd,value,value,List.sum_cons,pow_add,hq,denom,h.weight]
  change (2^d * 2^ds.sum * (qprod Q (cut ds.sum a).2 * qprod Q (block ds.sum a)) /
      (D A r Q a.1 i d k (block ds.sum a) *
        denom A r Q a.1 (i+d) ds (cut ds.sum a).2)) * _ = _
  change 0 < denom A r Q a.1 (i+d) ds (cut ds.sum a).2 at ht
  simp only [show (cut ds.sum a).1 = a.1 from rfl]
  field_simp

#print axioms Node.pool_eq
#print axioms reweight
end Prefix
end CollatzLocal.TritCube.Path.Fan
end
end
