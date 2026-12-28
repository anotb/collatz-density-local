module

/-! Integer payments for the common starting counts. -/
@[expose] public section
namespace CollatzLocal.NoiseRaw
set_option exponentiation.threshold 6000
def origin : Nat := 393728762852130825982260649648299990811557495202192659963038658466012835462552836393154550496628070668223460860582402793454143910648730056969726578515510144151325216289082078418370237952677705126095753684758019990386652911061196770334741722661222579103250674365698947929208741656211465750403702496083119537773346730067406610747709609897977317641882592205970050165167074081025819874159757602030140110860339942315931309532882701772953480433921661702194804089539757173495448829581779477519778737849994913677647624787511717952442081611623462179188381237274126954537834506001898194825176614372775931487821074760493056028063071321296228292624634892296491599033000235072797834216751347750092041806188410021320781764983134936614034426913777683195925105851810894481653235957
def value (i : Nat) := (origin >>> (20*i)) % 2^20
def base : Nat := 2^2304
def entry : Nat → Nat
  | 0 => 0
  | n+1 => entry n + value n * base^(188+n)
def poly (b : Nat) : Nat → Nat → Nat → Nat
  | 0, n, z => if n=0 then 0 else z%2^160
  | k+1, n, z =>
    if n ≤ 1 then if n=0 then 0 else z%2^160
    else
      let h := n/2
      poly b k h (z &&& (2^(160*h)-1)) +
        (poly b k (n-h) (z >>> (160*h)) <<< (b*h))

structure Row where
  delay : Nat
  offsets : Nat
  slopes : Nat
  cap : Nat

def sumRow (h : Nat) := poly 0 11 1392 h
def inner (n s z : Nat) :=
  ((poly 2304 11 1392 z * ((base+1)^s * entry n)) >>> (2304*1391)) % base
def Paid (n : Nat) (r : Row) : Prop :=
  10^24 * (sumRow r.offsets * (10^9 * 2^r.delay) + 751 * inner n r.delay r.slopes) ≤
    r.cap * 2^80 * (10^9 * 2^r.delay)

instance (n : Nat) (r : Row) : Decidable (Paid n r) := by unfold Paid; infer_instance

def All (n : Nat) : List Row → Prop
  | [] => True
  | r::rs => Paid n r ∧ All n rs

theorem merge (n : Nat) (a b : List Row) (ha : All n a) (hb : All n b) : All n (a++b) := by
  induction a with
  | nil => exact hb
  | cons x xs ih =>
    rw [All] at ha
    rw [List.cons_append,All]
    exact ⟨ha.1,ih ha.2⟩

#print axioms merge
end CollatzLocal.NoiseRaw
end
