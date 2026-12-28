module
public import D37PoolCoeffs
public import Level.Five.GateBatchBasic

/-! A backward scan of a fixed window needs only its mass and the
two adjacent binomial coefficients. An independent scan covers the
first date of the J-th mark. -/
@[expose] public section
namespace CollatzLocal.PoolRaw
open Batch
set_option maxRecDepth 22000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 600000

def C : Nat := 2^20
def L : Nat := 2^30
def read (x t : Nat) := x / base^t % base
def lower (r : Nat) := 340+10*r+72
def duration (r : Nat) := 616+([8,25,39,56,70,89,104,119,134,153,167,181,200,214,232,245,263,276,292,310] : List Nat)[r]?.getD 0
def whenAt (k : Nat) := ([2665,2679,2693,2704,2717,2736,2744,2763] : List Nat)[k]?.getD 0
def fromAt (k : Nat) := ([1253,1260,1267,1272,1279,1288,1292,1302] : List Nat)[k]?.getD 0
def minLen (r k : Nat) := whenAt k - (duration r+400)
def left (r k : Nat) := fromAt k - lower r

def fact : Nat → Nat
  | 0 => 1
  | i+1 => (i+1)*fact i
def falling (n : Nat) : Nat → Nat
  | 0 => 1
  | i+1 => (n-i)*falling n i
def bin (n k : Nat) := falling n k / fact k

def across (n j z : Nat) : Nat → Nat
  | 0 => 0
  | h+1 => z + across n (j+1) (z*(n-j)/(j+1)) h

def nextVal (n j z : Nat) := z*(n+1)/(n+1-j)
def portion (n y : Nat) := (2^17*y) / 2^n

def collect (n a lo hi y : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => collect (n+1) a (nextVal n (a-1) lo) (nextVal n (a+89) hi)
      (2*y+lo-hi) t + base^t * portion n y

def tape (n a : Nat) :=
  collect n a (bin n (a-1)) (bin n (a+89)) (across n a (bin n a) 90) 400

def sheet (r : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => sheet r k + tape (minLen r k) (left r k)

def up (z d : Nat) := z/d + 1
def excess (c b z : Nat) := (z+8-(c+b)) + (c-(z+b))
def term (n c b g x : Nat) := up (L*x) (2^(n+1)) * excess c b (read g n)

def timeCost (j c b g n x : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => term n c b g x + timeCost j c b g (n+1) (nextVal n j x) t

def payment (j c b g : Nat) :=
  timeCost j c b g j 1 (400-j) + 2*C*up (L*across 400 0 1 (j+1)) (2^400)

theorem sample : bin 30 7 = 2035800 := by decide +kernel
#print axioms sample
end CollatzLocal.PoolRaw
end
