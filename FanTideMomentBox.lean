module
public import FanTideMomentColdProof
public import FanTidePackPeaks
public import FanTideBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Moment prices at the selected entry class, then uniformly on all units.
    The only input is the high precision packed comparison. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack
set_option maxHeartbeats 1650000
set_option maxRecDepth 10000

class HighBounds : Prop where
  bound1 (up : Bool) (t : ℕ) (ht : t≤71) (x : ℕ) (hx : x%3≠0) :
    logical 16 (params 1 up) t x ≤ peak1 up t
  bound2 (t : ℕ) (ht : t≤71) (x : ℕ) (hx : x%3≠0) :
    logical 13 (params 2 false) t x ≤ peak2 t
  bound3 (up : Bool) (t : ℕ) (ht : t≤71) (x : ℕ) (hx : x%3≠0) :
    logical 13 (params 3 up) t x ≤ peak3 up t

def cap (k : ℕ) (up : Bool) (t : ℕ) :=
  if t<25 then coldCap k up t else if k=1 then peak1 up t else if k=2 then peak2 t else peak3 up t

theorem table_bound [HighBounds] (k : ℕ) (up : Bool) (hk : wanted k up)
    (t x : ℕ) (ht : t≤71) (hx : x%3≠0) (hr : t<25 → x%243=146) :
    orient up (moment k t x) ≤ 2*(cap k up t:ℝ)/1073741824-1 := by
  by_cases h : t<25
  · rw [cap,ite_eq_left h]
    exact cold_bound hk h (hr h)
  rw [cap,ite_eq_right h]
  rcases hk with rfl | ⟨rfl,rfl⟩ | rfl
  · exact moment_bound (by decide : 6≤16) (by omega) hx
      (HighBounds.bound1 up t ht _ (unit_mod (by decide : 6≤16) hx))
  · exact moment_bound (by decide : 6≤13) (by omega) hx
      (HighBounds.bound2 t ht _ (unit_mod (by decide : 6≤13) hx))
  · exact moment_bound (by decide : 6≤13) (by omega) hx
      (HighBounds.bound3 up t ht _ (unit_mod (by decide : 6≤13) hx))

private structure Ratio where
  neg : Bool
  p : ℕ
  q : ℕ

private def Ratio.val (r : Ratio) : ℝ := (if r.neg then -(r.p:ℝ) else r.p) / (r.q:ℝ)

private def Ratio.check (r : Ratio) (u : ℕ) : Bool :=
  (0 < r.q) && (if r.neg then decide (2*u*r.q+1073741824*r.p ≤ 1073741824*r.q)
    else decide (2*u*r.q ≤ 1073741824*r.q+1073741824*r.p))

private theorem Ratio.bound (r : Ratio) (u : ℕ) (h : r.check u) :
    2*(u:ℝ)/1073741824-1 ≤ r.val := by
  rw [Ratio.check,Bool.and_eq_true] at h
  have hd : 0<r.q := of_decide_eq_true h.1
  have hd' : 0<(r.q:ℝ) := by exact_mod_cast hd
  rw [Ratio.val,le_div_iff₀ hd']
  have hc := h.2
  by_cases hn : r.neg=true
  · rw [ite_eq_left hn] at hc ⊢
    have he := (Nat.cast_le (α:=ℝ)).mpr (of_decide_eq_true hc)
    push_cast at he
    linarith only [he]
  · rw [ite_eq_right hn] at hc ⊢
    have he := (Nat.cast_le (α:=ℝ)).mpr (of_decide_eq_true hc)
    push_cast at he
    linarith only [he]

private theorem priced [HighBounds] (t x : ℕ) (ht : t≤71) (hx : x%3≠0)
    (hr : t<25 → x%243=146) (a b c d e : Ratio)
    (h : a.check (cap 1 true t) ∧ b.check (cap 1 false t) ∧ c.check (cap 2 false t) ∧
         d.check (cap 3 true t) ∧ e.check (cap 3 false t)) :
    Box t x a.val b.val c.val d.val e.val := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact (table_bound 1 true (Or.inl rfl) t x ht hx hr).trans (a.bound _ h.1)
  · exact (table_bound 1 false (Or.inl rfl) t x ht hx hr).trans (b.bound _ h.2.1)
  · exact (table_bound 2 false (Or.inr (Or.inl ⟨rfl,rfl⟩)) t x ht hx hr).trans (c.bound _ h.2.2.1)
  · exact (table_bound 3 true (Or.inr (Or.inr rfl)) t x ht hx hr).trans (d.bound _ h.2.2.2.1)
  · exact (table_bound 3 false (Or.inr (Or.inr rfl)) t x ht hx hr).trans (e.bound _ h.2.2.2.2)

theorem box0 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 0 x (40290113/536870912) (-11034051/268435456) (-45293655/536870912) (5923963/536870912) (-573307/268435456) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 0 x (by decide) (by omega) (fun _ => hr)
      ⟨false,40290113,536870912⟩ ⟨true,11034051,268435456⟩ ⟨true,45293655,536870912⟩ ⟨false,5923963,536870912⟩ ⟨true,573307,268435456⟩ (by decide +kernel))

theorem box1 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 1 x (25177393/67108864) (-190058279/536870912) (-67659049/536870912) (14176115/268435456) (-24215277/536870912) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 1 x (by decide) (by omega) (fun _ => hr)
      ⟨false,25177393,67108864⟩ ⟨true,190058279,536870912⟩ ⟨true,67659049,536870912⟩ ⟨false,14176115,268435456⟩ ⟨true,24215277,536870912⟩ (by decide +kernel))

theorem box2 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 2 x (12365861/268435456) (-9148345/536870912) (-29126831/268435456) (3119593/268435456) (-616403/268435456) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 2 x (by decide) (by omega) (fun _ => hr)
      ⟨false,12365861,268435456⟩ ⟨true,9148345,536870912⟩ ⟨true,29126831,268435456⟩ ⟨false,3119593,268435456⟩ ⟨true,616403,268435456⟩ (by decide +kernel))

theorem box3 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 3 x (121170103/536870912) (-90548881/536870912) (-1744919/16777216) (2028267/67108864) (-2055289/134217728) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 3 x (by decide) (by omega) (fun _ => hr)
      ⟨false,121170103,536870912⟩ ⟨true,90548881,536870912⟩ ⟨true,1744919,16777216⟩ ⟨false,2028267,67108864⟩ ⟨true,2055289,134217728⟩ (by decide +kernel))

theorem box4 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 4 x (149311317/536870912) (-116474155/536870912) (-30620035/268435456) (24934719/536870912) (-15558485/536870912) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 4 x (by decide) (by omega) (fun _ => hr)
      ⟨false,149311317,536870912⟩ ⟨true,116474155,536870912⟩ ⟨true,30620035,268435456⟩ ⟨false,24934719,536870912⟩ ⟨true,15558485,536870912⟩ (by decide +kernel))

theorem box5 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 5 x (62886743/268435456) (-110639719/536870912) (-34309397/268435456) (21083451/536870912) (-14679369/536870912) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 5 x (by decide) (by omega) (fun _ => hr)
      ⟨false,62886743,268435456⟩ ⟨true,110639719,536870912⟩ ⟨true,34309397,268435456⟩ ⟨false,21083451,536870912⟩ ⟨true,14679369,536870912⟩ (by decide +kernel))

theorem box6 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 6 x (29257725/536870912) (8956845/536870912) (-1939203/16777216) (6325249/536870912) (3939537/536870912) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 6 x (by decide) (by omega) (fun _ => hr)
      ⟨false,29257725,536870912⟩ ⟨false,8956845,536870912⟩ ⟨true,1939203,16777216⟩ ⟨false,6325249,536870912⟩ ⟨false,3939537,536870912⟩ (by decide +kernel))

theorem box7 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 7 x (54685837/268435456) (-11783355/134217728) (-15572771/134217728) (9421821/268435456) (-862131/134217728) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 7 x (by decide) (by omega) (fun _ => hr)
      ⟨false,54685837,268435456⟩ ⟨true,11783355,134217728⟩ ⟨true,15572771,134217728⟩ ⟨false,9421821,268435456⟩ ⟨true,862131,134217728⟩ (by decide +kernel))

theorem box8 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 8 x (66193611/268435456) (-55746625/536870912) (-64081199/536870912) (21421325/536870912) (-2110997/268435456) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 8 x (by decide) (by omega) (fun _ => hr)
      ⟨false,66193611,268435456⟩ ⟨true,55746625,536870912⟩ ⟨true,64081199,536870912⟩ ⟨false,21421325,536870912⟩ ⟨true,2110997,268435456⟩ (by decide +kernel))

theorem box9 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 9 x (101630031/536870912) (-26596515/536870912) (-32233813/268435456) (17752691/536870912) (385943/536870912) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 9 x (by decide) (by omega) (fun _ => hr)
      ⟨false,101630031,536870912⟩ ⟨true,26596515,536870912⟩ ⟨true,32233813,268435456⟩ ⟨false,17752691,536870912⟩ ⟨false,385943,536870912⟩ (by decide +kernel))

theorem box10 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 10 x (105456645/536870912) (-12441417/268435456) (-62526989/536870912) (16750043/536870912) (-48273/268435456) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 10 x (by decide) (by omega) (fun _ => hr)
      ⟨false,105456645,536870912⟩ ⟨true,12441417,268435456⟩ ⟨true,62526989,536870912⟩ ⟨false,16750043,536870912⟩ ⟨true,48273,268435456⟩ (by decide +kernel))

theorem box11 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 11 x (123152051/536870912) (78109/268435456) (-32458281/268435456) (19885085/536870912) (3159769/536870912) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 11 x (by decide) (by omega) (fun _ => hr)
      ⟨false,123152051,536870912⟩ ⟨false,78109,268435456⟩ ⟨true,32458281,268435456⟩ ⟨false,19885085,536870912⟩ ⟨false,3159769,536870912⟩ (by decide +kernel))

theorem box12 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 12 x (27926237/134217728) (-3803379/268435456) (-63250939/536870912) (2186909/67108864) (1295945/268435456) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 12 x (by decide) (by omega) (fun _ => hr)
      ⟨false,27926237,134217728⟩ ⟨true,3803379,268435456⟩ ⟨true,63250939,536870912⟩ ⟨false,2186909,67108864⟩ ⟨false,1295945,268435456⟩ (by decide +kernel))

theorem box13 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 13 x (14430669/67108864) (-12568065/536870912) (-63440491/536870912) (17081705/536870912) (301733/134217728) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 13 x (by decide) (by omega) (fun _ => hr)
      ⟨false,14430669,67108864⟩ ⟨true,12568065,536870912⟩ ⟨true,63440491,536870912⟩ ⟨false,17081705,536870912⟩ ⟨false,301733,134217728⟩ (by decide +kernel))

theorem box14 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 14 x (122901209/536870912) (-11092575/268435456) (-4021231/33554432) (2406291/67108864) (313785/536870912) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 14 x (by decide) (by omega) (fun _ => hr)
      ⟨false,122901209,536870912⟩ ⟨true,11092575,268435456⟩ ⟨true,4021231,33554432⟩ ⟨false,2406291,67108864⟩ ⟨false,313785,536870912⟩ (by decide +kernel))

theorem box15 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 15 x (135164369/536870912) (-21188557/536870912) (-65446831/536870912) (21893025/536870912) (76185/536870912) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 15 x (by decide) (by omega) (fun _ => hr)
      ⟨false,135164369,536870912⟩ ⟨true,21188557,536870912⟩ ⟨true,65446831,536870912⟩ ⟨false,21893025,536870912⟩ ⟨false,76185,536870912⟩ (by decide +kernel))

theorem box16 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 16 x (3217807/16777216) (-3642157/67108864) (-64683833/536870912) (3938527/134217728) (-23379/8388608) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 16 x (by decide) (by omega) (fun _ => hr)
      ⟨false,3217807,16777216⟩ ⟨true,3642157,67108864⟩ ⟨true,64683833,536870912⟩ ⟨false,3938527,134217728⟩ ⟨true,23379,8388608⟩ (by decide +kernel))

theorem box17 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 17 x (109819101/536870912) (-1086341/33554432) (-16341953/134217728) (17112915/536870912) (204887/268435456) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 17 x (by decide) (by omega) (fun _ => hr)
      ⟨false,109819101,536870912⟩ ⟨true,1086341,33554432⟩ ⟨true,16341953,134217728⟩ ⟨false,17112915,536870912⟩ ⟨false,204887,268435456⟩ (by decide +kernel))

theorem box18 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 18 x (27286283/134217728) (-23881849/536870912) (-32515021/268435456) (8438147/268435456) (-60291/67108864) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 18 x (by decide) (by omega) (fun _ => hr)
      ⟨false,27286283,134217728⟩ ⟨true,23881849,536870912⟩ ⟨true,32515021,268435456⟩ ⟨false,8438147,268435456⟩ ⟨true,60291,67108864⟩ (by decide +kernel))

theorem box19 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 19 x (110568741/536870912) (-25935135/536870912) (-16288337/134217728) (4272509/134217728) (-979933/536870912) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 19 x (by decide) (by omega) (fun _ => hr)
      ⟨false,110568741,536870912⟩ ⟨true,25935135,536870912⟩ ⟨true,16288337,134217728⟩ ⟨false,4272509,134217728⟩ ⟨true,979933,536870912⟩ (by decide +kernel))

theorem box20 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 20 x (55158581/268435456) (-25822989/536870912) (-65515409/536870912) (1056731/33554432) (-131129/67108864) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 20 x (by decide) (by omega) (fun _ => hr)
      ⟨false,55158581,268435456⟩ ⟨true,25822989,536870912⟩ ⟨true,65515409,536870912⟩ ⟨false,1056731,33554432⟩ ⟨true,131129,67108864⟩ (by decide +kernel))

theorem box21 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 21 x (103469883/536870912) (-6585067/134217728) (-65521849/536870912) (16009947/536870912) (-123985/67108864) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 21 x (by decide) (by omega) (fun _ => hr)
      ⟨false,103469883,536870912⟩ ⟨true,6585067,134217728⟩ ⟨true,65521849,536870912⟩ ⟨false,16009947,536870912⟩ ⟨true,123985,67108864⟩ (by decide +kernel))

theorem box22 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 22 x (103064061/536870912) (-29551705/536870912) (-32590343/268435456) (7872393/268435456) (-924553/268435456) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 22 x (by decide) (by omega) (fun _ => hr)
      ⟨false,103064061,536870912⟩ ⟨true,29551705,536870912⟩ ⟨true,32590343,268435456⟩ ⟨false,7872393,268435456⟩ ⟨true,924553,268435456⟩ (by decide +kernel))

theorem box23 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 23 x (107772307/536870912) (-13582381/268435456) (-65549271/536870912) (16299015/536870912) (-118981/67108864) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 23 x (by decide) (by omega) (fun _ => hr)
      ⟨false,107772307,536870912⟩ ⟨true,13582381,268435456⟩ ⟨true,65549271,536870912⟩ ⟨false,16299015,536870912⟩ ⟨true,118981,67108864⟩ (by decide +kernel))

theorem box24 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 24 x (52991513/268435456) (-30386843/536870912) (-65668943/536870912) (8051079/268435456) (-1758049/536870912) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 24 x (by decide) (by omega) (fun _ => hr)
      ⟨false,52991513,268435456⟩ ⟨true,30386843,536870912⟩ ⟨true,65668943,536870912⟩ ⟨false,8051079,268435456⟩ ⟨true,1758049,536870912⟩ (by decide +kernel))

theorem box25 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 25 x (3241439/16777216) (-1043993/16777216) (-519351/4194304) (487419/16777216) (-42777/8388608) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 25 x (by decide) (by omega) (fun _ => hr)
      ⟨false,3241439,16777216⟩ ⟨true,1043993,16777216⟩ ⟨true,519351,4194304⟩ ⟨false,487419,16777216⟩ ⟨true,42777,8388608⟩ (by decide +kernel))

theorem box26 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 26 x (1560663/8388608) (-579733/8388608) (-1040409/8388608) (913/32768) (-27799/4194304) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 26 x (by decide) (by omega) (fun _ => hr)
      ⟨false,1560663,8388608⟩ ⟨true,579733,8388608⟩ ⟨true,1040409,8388608⟩ ⟨false,913,32768⟩ ⟨true,27799,4194304⟩ (by decide +kernel))

theorem box27 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 27 x (3018327/16777216) (-326137/4194304) (-2093093/16777216) (229805/8388608) (-58821/8388608) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 27 x (by decide) (by omega) (fun _ => hr)
      ⟨false,3018327,16777216⟩ ⟨true,326137,4194304⟩ ⟨true,2093093,16777216⟩ ⟨false,229805,8388608⟩ ⟨true,58821,8388608⟩ (by decide +kernel))

theorem box28 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 28 x (2994377/16777216) (-694075/8388608) (-2099665/16777216) (112007/4194304) (-129521/16777216) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 28 x (by decide) (by omega) (fun _ => hr)
      ⟨false,2994377,16777216⟩ ⟨true,694075,8388608⟩ ⟨true,2099665,16777216⟩ ⟨false,112007,4194304⟩ ⟨true,129521,16777216⟩ (by decide +kernel))

theorem box29 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 29 x (2873033/16777216) (-740579/8388608) (-131253/1048576) (1733/65536) (-34683/4194304) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 29 x (by decide) (by omega) (fun _ => hr)
      ⟨false,2873033,16777216⟩ ⟨true,740579,8388608⟩ ⟨true,131253,1048576⟩ ⟨false,1733,65536⟩ ⟨true,34683,4194304⟩ (by decide +kernel))

theorem box30 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 30 x (2824307/16777216) (-380751/4194304) (-1054925/8388608) (431205/16777216) (-74547/8388608) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 30 x (by decide) (by omega) (fun _ => hr)
      ⟨false,2824307,16777216⟩ ⟨true,380751,4194304⟩ ⟨true,1054925,8388608⟩ ⟨false,431205,16777216⟩ ⟨true,74547,8388608⟩ (by decide +kernel))

theorem box31 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 31 x (1374737/8388608) (-380751/4194304) (-1057563/8388608) (422761/16777216) (-1291/131072) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 31 x (by decide) (by omega) (fun _ => hr)
      ⟨false,1374737,8388608⟩ ⟨true,380751,4194304⟩ ⟨true,1057563,8388608⟩ ⟨false,422761,16777216⟩ ⟨true,1291,131072⟩ (by decide +kernel))

theorem box32 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 32 x (2699517/16777216) (-413665/4194304) (-2117333/16777216) (419189/16777216) (-173621/16777216) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 32 x (by decide) (by omega) (fun _ => hr)
      ⟨false,2699517,16777216⟩ ⟨true,413665,4194304⟩ ⟨true,2117333,16777216⟩ ⟨false,419189,16777216⟩ ⟨true,173621,16777216⟩ (by decide +kernel))

theorem box33 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 33 x (2699517/16777216) (-25915/262144) (-530441/4194304) (409237/16777216) (-173621/16777216) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 33 x (by decide) (by omega) (fun _ => hr)
      ⟨false,2699517,16777216⟩ ⟨true,25915,262144⟩ ⟨true,530441,4194304⟩ ⟨false,409237,16777216⟩ ⟨true,173621,16777216⟩ (by decide +kernel))

theorem box34 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 34 x (1312325/8388608) (-428265/4194304) (-2124161/16777216) (25359/1048576) (-180277/16777216) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 34 x (by decide) (by omega) (fun _ => hr)
      ⟨false,1312325,8388608⟩ ⟨true,428265,4194304⟩ ⟨true,2124161,16777216⟩ ⟨false,25359,1048576⟩ ⟨true,180277,16777216⟩ (by decide +kernel))

theorem box35 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 35 x (2598959/16777216) (-436889/4194304) (-265953/2097152) (405447/16777216) (-180277/16777216) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 35 x (by decide) (by omega) (fun _ => hr)
      ⟨false,2598959,16777216⟩ ⟨true,436889,4194304⟩ ⟨true,265953,2097152⟩ ⟨false,405447,16777216⟩ ⟨true,180277,16777216⟩ (by decide +kernel))

theorem box36 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 36 x (2574091/16777216) (-1797967/16777216) (-2128059/16777216) (399589/16777216) (-47677/4194304) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 36 x (by decide) (by omega) (fun _ => hr)
      ⟨false,2574091,16777216⟩ ⟨true,1797967,16777216⟩ ⟨true,2128059,16777216⟩ ⟨false,399589,16777216⟩ ⟨true,47677,4194304⟩ (by decide +kernel))

theorem box37 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 37 x (158109/1048576) (-460147/4194304) (-2130895/16777216) (196943/8388608) (-12209/1048576) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 37 x (by decide) (by omega) (fun _ => hr)
      ⟨false,158109,1048576⟩ ⟨true,460147,4194304⟩ ⟨true,2130895,16777216⟩ ⟨false,196943,8388608⟩ ⟨true,12209,1048576⟩ (by decide +kernel))

theorem box38 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 38 x (2526939/16777216) (-230475/2097152) (-2131039/16777216) (392645/16777216) (-99155/8388608) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 38 x (by decide) (by omega) (fun _ => hr)
      ⟨false,2526939,16777216⟩ ⟨true,230475,2097152⟩ ⟨true,2131039,16777216⟩ ⟨false,392645,16777216⟩ ⟨true,99155,8388608⟩ (by decide +kernel))

theorem box39 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 39 x (2499257/16777216) (-1880527/16777216) (-2132271/16777216) (390003/16777216) (-200209/16777216) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 39 x (by decide) (by omega) (fun _ => hr)
      ⟨false,2499257,16777216⟩ ⟨true,1880527,16777216⟩ ⟨true,2132271,16777216⟩ ⟨false,390003,16777216⟩ ⟨true,200209,16777216⟩ (by decide +kernel))

theorem box40 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 40 x (1240547/8388608) (-1882827/16777216) (-2133787/16777216) (12171/524288) (-202853/16777216) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 40 x (by decide) (by omega) (fun _ => hr)
      ⟨false,1240547,8388608⟩ ⟨true,1882827,16777216⟩ ⟨true,2133787,16777216⟩ ⟨false,12171,524288⟩ ⟨true,202853,16777216⟩ (by decide +kernel))

theorem box41 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 41 x (19309/131072) (-957881/8388608) (-266851/2097152) (96653/4194304) (-50957/4194304) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 41 x (by decide) (by omega) (fun _ => hr)
      ⟨false,19309,131072⟩ ⟨true,957881,8388608⟩ ⟨true,266851,2097152⟩ ⟨false,96653,4194304⟩ ⟨true,50957,4194304⟩ (by decide +kernel))

theorem box42 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 42 x (1230021/8388608) (-1933051/16777216) (-2135099/16777216) (384497/16777216) (-204931/16777216) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 42 x (by decide) (by omega) (fun _ => hr)
      ⟨false,1230021,8388608⟩ ⟨true,1933051,16777216⟩ ⟨true,2135099,16777216⟩ ⟨false,384497,16777216⟩ ⟨true,204931,16777216⟩ (by decide +kernel))

theorem box43 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 43 x (2436949/16777216) (-1939619/16777216) (-534063/4194304) (95917/4194304) (-103497/8388608) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 43 x (by decide) (by omega) (fun _ => hr)
      ⟨false,2436949,16777216⟩ ⟨true,1939619,16777216⟩ ⟨true,534063,4194304⟩ ⟨false,95917,4194304⟩ ⟨true,103497,8388608⟩ (by decide +kernel))

theorem box44 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 44 x (607317/4194304) (-486875/4194304) (-133535/1048576) (95917/4194304) (-103663/8388608) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 44 x (by decide) (by omega) (fun _ => hr)
      ⟨false,607317,4194304⟩ ⟨true,486875,4194304⟩ ⟨true,133535,1048576⟩ ⟨false,95917,4194304⟩ ⟨true,103663,8388608⟩ (by decide +kernel))

theorem box45 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 45 x (1208463/8388608) (-1960579/16777216) (-534291/4194304) (47863/2097152) (-208457/16777216) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 45 x (by decide) (by omega) (fun _ => hr)
      ⟨false,1208463,8388608⟩ ⟨true,1960579,16777216⟩ ⟨true,534291,4194304⟩ ⟨false,47863,2097152⟩ ⟨true,208457,16777216⟩ (by decide +kernel))

theorem box46 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 46 x (2409351/16777216) (-1961711/16777216) (-2137497/16777216) (381975/16777216) (-104589/8388608) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 46 x (by decide) (by omega) (fun _ => hr)
      ⟨false,2409351,16777216⟩ ⟨true,1961711,16777216⟩ ⟨true,2137497,16777216⟩ ⟨false,381975,16777216⟩ ⟨true,104589,8388608⟩ (by decide +kernel))

theorem box47 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 47 x (1200517/8388608) (-492913/4194304) (-2137647/16777216) (190601/8388608) (-209799/16777216) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 47 x (by decide) (by omega) (fun _ => hr)
      ⟨false,1200517,8388608⟩ ⟨true,492913,4194304⟩ ⟨true,2137647,16777216⟩ ⟨false,190601,8388608⟩ ⟨true,209799,16777216⟩ (by decide +kernel))

theorem box48 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 48 x (1197365/8388608) (-1979457/16777216) (-534481/4194304) (190601/8388608) (-210497/16777216) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 48 x (by decide) (by omega) (fun _ => hr)
      ⟨false,1197365,8388608⟩ ⟨true,1979457,16777216⟩ ⟨true,534481,4194304⟩ ⟨false,190601,8388608⟩ ⟨true,210497,16777216⟩ (by decide +kernel))

theorem box49 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 49 x (2391073/16777216) (-993021/8388608) (-2138195/16777216) (190189/8388608) (-210799/16777216) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 49 x (by decide) (by omega) (fun _ => hr)
      ⟨false,2391073,16777216⟩ ⟨true,993021,8388608⟩ ⟨true,2138195,16777216⟩ ⟨false,190189,8388608⟩ ⟨true,210799,16777216⟩ (by decide +kernel))

theorem box50 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 50 x (2386723/16777216) (-1989261/16777216) (-66825/524288) (94987/4194304) (-211171/16777216) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 50 x (by decide) (by omega) (fun _ => hr)
      ⟨false,2386723,16777216⟩ ⟨true,1989261,16777216⟩ ⟨true,66825,524288⟩ ⟨false,94987,4194304⟩ ⟨true,211171,16777216⟩ (by decide +kernel))

theorem box51 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 51 x (595885/4194304) (-996857/8388608) (-2138433/16777216) (379649/16777216) (-211171/16777216) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 51 x (by decide) (by omega) (fun _ => hr)
      ⟨false,595885,4194304⟩ ⟨true,996857,8388608⟩ ⟨true,2138433,16777216⟩ ⟨false,379649,16777216⟩ ⟨true,211171,16777216⟩ (by decide +kernel))

theorem box52 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 52 x (1190365/8388608) (-1998987/16777216) (-534657/4194304) (189691/8388608) (-211743/16777216) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 52 x (by decide) (by omega) (fun _ => hr)
      ⟨false,1190365,8388608⟩ ⟨true,1998987,16777216⟩ ⟨true,534657,4194304⟩ ⟨false,189691,8388608⟩ ⟨true,211743,16777216⟩ (by decide +kernel))

theorem box53 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 53 x (1189967/8388608) (-2001963/16777216) (-1069377/8388608) (379157/16777216) (-53009/4194304) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 53 x (by decide) (by omega) (fun _ => hr)
      ⟨false,1189967,8388608⟩ ⟨true,2001963,16777216⟩ ⟨true,1069377,8388608⟩ ⟨false,379157,16777216⟩ ⟨true,53009,4194304⟩ (by decide +kernel))

theorem box54 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 54 x (1187901/8388608) (-1001379/8388608) (-534697/4194304) (189515/8388608) (-53033/4194304) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 54 x (by decide) (by omega) (fun _ => hr)
      ⟨false,1187901,8388608⟩ ⟨true,1001379,8388608⟩ ⟨true,534697,4194304⟩ ⟨false,189515,8388608⟩ ⟨true,53033,4194304⟩ (by decide +kernel))

theorem box55 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 55 x (296831/2097152) (-2005575/16777216) (-2138799/16777216) (189411/8388608) (-212303/16777216) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 55 x (by decide) (by omega) (fun _ => hr)
      ⟨false,296831,2097152⟩ ⟨true,2005575,16777216⟩ ⟨true,2138799,16777216⟩ ⟨false,189411,8388608⟩ ⟨true,212303,16777216⟩ (by decide +kernel))

theorem box56 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 56 x (593311/4194304) (-2008709/16777216) (-66841/524288) (378801/16777216) (-26555/2097152) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 56 x (by decide) (by omega) (fun _ => hr)
      ⟨false,593311,4194304⟩ ⟨true,2008709,16777216⟩ ⟨true,66841,524288⟩ ⟨false,378801,16777216⟩ ⟨true,26555,2097152⟩ (by decide +kernel))

theorem box57 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 57 x (2372365/16777216) (-251157/2097152) (-2138999/16777216) (378659/16777216) (-212523/16777216) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 57 x (by decide) (by omega) (fun _ => hr)
      ⟨false,2372365,16777216⟩ ⟨true,251157,2097152⟩ ⟨true,2138999,16777216⟩ ⟨false,378659,16777216⟩ ⟨true,212523,16777216⟩ (by decide +kernel))

theorem box58 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 58 x (2370885/16777216) (-2010017/16777216) (-2138999/16777216) (189301/8388608) (-106277/8388608) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 58 x (by decide) (by omega) (fun _ => hr)
      ⟨false,2370885,16777216⟩ ⟨true,2010017,16777216⟩ ⟨true,2138999,16777216⟩ ⟨false,189301,8388608⟩ ⟨true,106277,8388608⟩ (by decide +kernel))

theorem box59 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 59 x (1185313/8388608) (-1005867/8388608) (-2139083/16777216) (189301/8388608) (-6645/524288) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 59 x (by decide) (by omega) (fun _ => hr)
      ⟨false,1185313,8388608⟩ ⟨true,1005867,8388608⟩ ⟨true,2139083,16777216⟩ ⟨false,189301,8388608⟩ ⟨true,6645,524288⟩ (by decide +kernel))

theorem box60 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 60 x (1184975/8388608) (-2012477/16777216) (-2139095/16777216) (94631/4194304) (-13293/1048576) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 60 x (by decide) (by omega) (fun _ => hr)
      ⟨false,1184975,8388608⟩ ⟨true,2012477,16777216⟩ ⟨true,2139095,16777216⟩ ⟨false,94631,4194304⟩ ⟨true,13293,1048576⟩ (by decide +kernel))

theorem box61 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 61 x (2369421/16777216) (-2013229/16777216) (-2139137/16777216) (94613/4194304) (-106375/8388608) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 61 x (by decide) (by omega) (fun _ => hr)
      ⟨false,2369421,16777216⟩ ⟨true,2013229,16777216⟩ ⟨true,2139137,16777216⟩ ⟨false,94613,4194304⟩ ⟨true,106375,8388608⟩ (by decide +kernel))

theorem box62 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 62 x (592197/4194304) (-1006815/8388608) (-1069579/8388608) (378389/16777216) (-106391/8388608) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 62 x (by decide) (by omega) (fun _ => hr)
      ⟨false,592197,4194304⟩ ⟨true,1006815,8388608⟩ ⟨true,1069579,8388608⟩ ⟨false,378389,16777216⟩ ⟨true,106391,8388608⟩ (by decide +kernel))

theorem box63 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 63 x (1184043/8388608) (-125905/1048576) (-1069589/8388608) (23645/1048576) (-212815/16777216) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 63 x (by decide) (by omega) (fun _ => hr)
      ⟨false,1184043,8388608⟩ ⟨true,125905,1048576⟩ ⟨true,1069589,8388608⟩ ⟨false,23645,1048576⟩ ⟨true,212815,16777216⟩ (by decide +kernel))

theorem box64 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 64 x (2367473/16777216) (-1007345/8388608) (-2139183/16777216) (378275/16777216) (-106425/8388608) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 64 x (by decide) (by omega) (fun _ => hr)
      ⟨false,2367473,16777216⟩ ⟨true,1007345,8388608⟩ ⟨true,2139183,16777216⟩ ⟨false,378275,16777216⟩ ⟨true,106425,8388608⟩ (by decide +kernel))

theorem box65 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 65 x (2367129/16777216) (-1007345/8388608) (-2139201/16777216) (378247/16777216) (-13305/1048576) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 65 x (by decide) (by omega) (fun _ => hr)
      ⟨false,2367129,16777216⟩ ⟨true,1007345,8388608⟩ ⟨true,2139201,16777216⟩ ⟨false,378247,16777216⟩ ⟨true,13305,1048576⟩ (by decide +kernel))

theorem box66 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 66 x (1183557/8388608) (-2015453/16777216) (-2139207/16777216) (94553/4194304) (-212907/16777216) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 66 x (by decide) (by omega) (fun _ => hr)
      ⟨false,1183557,8388608⟩ ⟨true,2015453,16777216⟩ ⟨true,2139207,16777216⟩ ⟨false,94553,4194304⟩ ⟨true,212907,16777216⟩ (by decide +kernel))

theorem box67 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 67 x (2366861/16777216) (-503907/4194304) (-2139213/16777216) (47273/2097152) (-212907/16777216) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 67 x (by decide) (by omega) (fun _ => hr)
      ⟨false,2366861,16777216⟩ ⟨true,503907,4194304⟩ ⟨true,2139213,16777216⟩ ⟨false,47273,2097152⟩ ⟨true,212907,16777216⟩ (by decide +kernel))

theorem box68 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 68 x (2366541/16777216) (-1008045/8388608) (-1069609/8388608) (189077/8388608) (-212943/16777216) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 68 x (by decide) (by omega) (fun _ => hr)
      ⟨false,2366541,16777216⟩ ⟨true,1008045,8388608⟩ ⟨true,1069609,8388608⟩ ⟨false,189077,8388608⟩ ⟨true,212943,16777216⟩ (by decide +kernel))

theorem box69 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 69 x (147893/1048576) (-2016263/16777216) (-1069609/8388608) (189071/8388608) (-212971/16777216) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 69 x (by decide) (by omega) (fun _ => hr)
      ⟨false,147893,1048576⟩ ⟨true,2016263,16777216⟩ ⟨true,1069609,8388608⟩ ⟨false,189071,8388608⟩ ⟨true,212971,16777216⟩ (by decide +kernel))

theorem box70 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 70 x (2366137/16777216) (-126027/1048576) (-2139233/16777216) (189069/8388608) (-212989/16777216) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 70 x (by decide) (by omega) (fun _ => hr)
      ⟨false,2366137,16777216⟩ ⟨true,126027,1048576⟩ ⟨true,2139233,16777216⟩ ⟨false,189069,8388608⟩ ⟨true,212989,16777216⟩ (by decide +kernel))

theorem box71 [HighBounds] (x : ℕ) (hr : x%243=146) :
    Box 71 x (141/1000) (-6011/50000) (-12753/100000) (2251/100000) (-159/12500) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 71 x (by decide) (by omega) (fun _ => hr)
      ⟨false,141,1000⟩ ⟨true,6011,50000⟩ ⟨true,12753,100000⟩ ⟨false,2251,100000⟩ ⟨true,159,12500⟩ (by decide +kernel))

theorem warm71 [HighBounds] (x : ℕ) (hx : x%3≠0) :
    Box 71 x (141/1000) (-6011/50000) (-12753/100000) (2251/100000) (-159/12500) := by
  simpa only [Ratio.val,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] using
    (priced 71 x le_rfl hx (by omega)
      ⟨false,141,1000⟩ ⟨true,6011,50000⟩ ⟨true,12753,100000⟩
      ⟨false,2251,100000⟩ ⟨true,159,12500⟩ (by decide +kernel))

theorem warm [HighBounds] (j x : ℕ) (hj : 71≤j) (hx : x%3≠0) :
    Box j x (141/1000) (-6011/50000) (-12753/100000) (2251/100000) (-159/12500) := by
  refine ⟨upper_persists (fun y hy => (warm71 y hy).first) hj x hx, ?_, ?_,
    upper_persists (fun y hy => (warm71 y hy).third) hj x hx, ?_⟩
  · have h (y : ℕ) (hy : y%3≠0) : 6011/50000 ≤ moment 1 71 y := by
      linarith only [(warm71 y hy).nfirst]
    linarith only [lower_persists h hj x hx]
  · have h (y : ℕ) (hy : y%3≠0) : 12753/100000 ≤ moment 2 71 y := by
      linarith only [(warm71 y hy).nsecond]
    linarith only [lower_persists h hj x hx]
  · have h (y : ℕ) (hy : y%3≠0) : 159/12500 ≤ moment 3 71 y := by
      linarith only [(warm71 y hy).nthird]
    linarith only [lower_persists h hj x hx]

#print axioms box0
#print axioms box24
#print axioms box25
#print axioms box71
#print axioms warm
end CollatzLocal.TritCube.Path.Fan.Tide.Pack
end
end
