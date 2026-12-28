module
public import D37MeanLink
public import D37MeanPrices
public import D37MeanLocations

/-! Prices from two cumulative ordinates. Early strips usually stay in one
cell. Only the last dates require a prefix table. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 6000

def readAt (F : Nat → Nat) (b c : Nat) := (F c >>> (64*b)) % 2^64
def rawUnit (c : Nat) := ordinate anchor (c+1)-ordinate anchor c

def direct (F : Nat → Nat) (b a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => direct F b a n + rawUnit (a+n)*readAt F b (a+n)

def span (F : Nat → Nat) (P : Nat → Nat → Nat) (t b a c : Nat) :=
  if t ≤ 123 then direct F b a (c-a) else P b c-P b a

def one (F : Nat → Nat) (P : Nat → Nat → Nat) (t b i : Nat) :=
  let l := leftKey (positions t i)
  let r := rightKey (positions t i)
  let x := cell l
  let y := cell r
  Z*span F P t b x y + localMass r * readAt F b y - localMass l * readAt F b x

def receiptsAt (F : Nat → Nat) (P : Nat → Nat → Nat) (t b o : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => receiptsAt F P t b o i + one F P t b (o+i)

def Advance (F : Nat → Nat) (P : Nat → Nat → Nat) (c : Nat) : Prop :=
  ∀ b < 2, P b (c+1) = P b c + rawUnit c * readAt F b c
instance (F : Nat → Nat) (P : Nat → Nat → Nat) (c : Nat) : Decidable (Advance F P c) := by
  unfold Advance; infer_instance

def Opening (F : Nat → Nat) (P : Nat → Nat → Nat) (t : Nat) : Prop :=
  t ≤ 123 ∨ ((∀ b<2, P b 0 = 0) ∧ ∀ c < M, Advance F P (0+c))

def Receivable (F : Nat → Nat) (P : Nat → Nat → Nat) (t b : Nat) : Prop :=
  due b t ≤ receiptsAt F P t b 0 (Intake.tape t).n
instance (F : Nat → Nat) (P : Nat → Nat → Nat) (t b : Nat) :
    Decidable (Receivable F P t b) := by unfold Receivable;infer_instance

def Sale (F : Nat → Nat) (t : Nat) : Prop :=
  ∃ P : Nat → Nat → Nat, Opening F P t ∧ ∀ b<2, Receivable F P t b

def nullBook (_ _ : Nat) : Nat := 0

def makeBook (F : Nat → Nat) : Bundle := Id.run do
  let mut a := #[0]
  let mut v := 0
  for c in [0:M] do
    v := v + rawUnit c*(readAt F 0 c + (readAt F 1 c <<< 128))
    a := a.push v
  return bundle 256 a 10 0 1

def openBook (book : Bundle) (b c : Nat) :=
  (book.page (c/16) >>> (256*(c%16)+128*b)) % 2^128

theorem accept {t : Nat} {F : Nat → Nat} (P : Nat → Nat → Nat) (h : Opening F P t)
    (h0 : Receivable F P t 0) (h1 : Receivable F P t 1) : Sale F t := by
  refine ⟨P,h,fun b hb => ?_⟩
  rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
  · exact h0
  exact h1

#print axioms accept
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
