module
public import D37DeltaMotion
public import D37DeltaBloomFlowerForm
public import D37Slope29Curve
public import D37Wire29
public import D37DeltaBloomMasks
public import D37DeltaNovAngle

/-! Several simultaneous movements are charged against one earlier count. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Flower
open Finset Real
open Graph (width)
open Opening (Slice Aligned period)
open Pass (State)
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {G U : Finset ℕ} {k b d d' g z m e : ℕ}
  {L C : Finset ℤ} {A : ℤ → ℤ} {ps : List Packet}

theorem width_ok (k : ℕ) :
    64 ≤ width k ∧ period (1560+50) (13*(k-1)) * 2^30 ≤ 2^width k := by
  unfold Graph.width period
  constructor
  · omega
  · exact le_trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide : 0 < (3:ℕ))
        (show 1560+50+13*(k-1)-1 ≤ 1610+13*(k-1) by omega))) (Opening.width_bound _)

theorem top_le {t : ℕ} (hs : separated t ps) : top ps ≤ t := by
  cases ps with
  | nil => exact Nat.zero_le _
  | cons => exact hs.1

def phase (z : ℕ) : List Packet → ℕ
  | [] => z
  | _::_ => 1

def boundary (m e : ℕ) : List Packet → ℕ
  | [] => m+e
  | p::_ => m-p.h

def factor (d old : ℕ) : ℝ := 2^(((d:ℝ)-old+1)/65536)
def charge (d : ℕ) (p : Packet) : ℝ := (p.s.p:ℝ)/2^24*(factor d p.old-1)

theorem packet_size {r h : ℕ} (s : Slice G (1560+50) (13*(k-1)) (60*k+8*b) d z U)
    (ha : Aligned U (period (1560+50) (13*(k-1))) d m e L)
    (hm : m = width k) (hh : h ≤ m) (he : e ≤ 57)
    (hb : lag h r ≤ b) (hr : 0 < r) (hr' : r ≤ k)
    (hp : Summit.Cell G 1560 (k-r) (b-lag h r) d')
    (hs : State L C z m e (13*r) (m-h) 1 A) :
    (C.card:ℝ) ≤ factor d d'*L.card := by
  obtain ⟨hm',hper⟩ := width_ok k
  rw [← hm] at hm' hper
  have rel : (60*(k-r) + 8*(b-lag h r)) + (h+e) ≤ 60*k + 8*b := by
    unfold lag at *
    omega
  apply ha.ratio (d':=d') (j:=20) hper (by omega) le_rfl
  apply s.packet_count (C':=60*(k-r)+8*(b-lag h r)) (R':=13*(k-r)) (a:=m-h) (D:=h+e) (y:=1)
    (r:=13*r) (H:=fun i => A i) (c:=-(2:ℤ)^(m-20)) ha (by decide) (by omega)
    (by omega) (by omega) rel (.inl rfl) hp
  · intro u hu
    obtain ⟨hl,hu'⟩ := (hs.2 u hu).1.box (by omega)
    push_cast
    exact ⟨hl,by linarith⟩
  · exact fun _ hu => hs.shifted hu (by omega)

#print axioms width_ok
#print axioms packet_size
end CollatzLocal.Narrow.DensityRoute.Port.Flower
end
end

/-! A comparison for every ordered chain. Each standalone movement
    has its own slope and no other movements sharing its time. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Flower
open Finset Real
open Graph (width)
open Opening (Slice Aligned period)
open Pass (State)
open BloomMasks (supported rank clearance masks reserve)
open BloomMasks (Angle)
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {G U : Finset ℕ} {k b d d' g z m e : ℕ}
  {L C : Finset ℤ} {A : ℤ → ℤ} {ps : List Packet}

theorem movement {R t y n a v c : ℕ} (hs : State L C z m e R t y A)
    (hy : ¬3 ∣ y) (hm : 20 ≤ m) (_hw : m ≤ 3500)
    (gap : a+n+clearance v ≤ min m t) (hv : supported v)
    (hpos : 0 < n) (hang : Angle n v c) :
    ∃ (E : Finset ℤ) (A' : ℤ → ℤ),
      State L E z m e (R+13*rank v) a 1 A' ∧
      Pass.Move L C E a (a+n) (fun j => Gauss.shift ((c:ℝ)/512) ((j:ℝ)/2^n)) := by
  obtain ⟨hg,hr,hvr,hp⟩ := reserve hv
  have hgr := Pass.jump_growth (r:=R+13*rank v) hpos (by omega) (BloomMasks.bound hang)
  exact hs.move hy hm hg gap (by omega : a+(t-a)=t) (by omega)
    hvr hr (masks hv (by omega)) hgr

theorem run_packets {w : ℕ}
    (s : Slice G (1560+50) (13*(k-1)) (60*k+8*b) d z U)
    (ha : Opening.Aligned U (period (1560+50) (13*(k-1))) d m e L)
    (hm : m = width k) (hw : m ≤ 3500) (he : e ≤ 57) (_hk : 0 < k)
    (lim : w ≤ m) (sep : separated w ps)
    (ready : ∀ p ∈ ps, Packet.Good (Summit.Cell G 1560) k b g p) :
    ∃ (E : Finset ℤ) (A' : ℤ → ℤ),
      State L E z m e (13 * ranks ps) (boundary m e ps) (phase z ps) A' ∧
      Cove.Trip L m (fun p : Packet => m-p.h) (fun p => m-p.f)
        (fun p => (p.s.g:ℝ)/1024) (charge d)
        ps (m-top ps) E := by
  have h0 : State L L z m e 0 (m+e) z (fun _ => 0) :=
    State.init z m e fun _ h => (Pass.lift_mem.mp (ha.subset h)).1.imp_right (by
      rw [Nat.cast_pow,Nat.cast_ofNat]; exact id)
  induction ps generalizing w with
  | nil =>
    refine ⟨L,fun _ => 0,?_,?_⟩
    · simpa [boundary,phase,ranks] using h0
    · simpa [top] using (Cove.Trip.nil (L:=L) (m:=m) (a:=fun p : Packet => m-p.h)
        (b:=fun p => m-p.f) (γ:=fun p => (p.s.g:ℝ)/1024)
        (fee:=charge d))
  | cons p ps ih =>
    obtain ⟨hfit,hclr,sep⟩ := sep
    have head := ready p (by simp)
    have hlen := head.len
    obtain ⟨C,A,hs,trip⟩ := ih (w:=p.f-clearance p.v) (by omega) sep
      (fun i hi => ready i (List.mem_cons_of_mem _ hi))
    have hh := top_le sep
    have hlow : 20 ≤ m := by have := (width_ok k).1; omega
    have hphase : ¬3 ∣ phase z ps := by
      cases ps with
      | nil => exact s.unit
      | cons => exact (by decide : ¬3 ∣ (1:ℕ))
    let t := boundary m e ps
    have htime : m-top ps ≤ t := by cases ps <;> simp [t,boundary,top]
    have gap : m-p.h + (p.h-p.f) + clearance p.v ≤ min m t := by omega
    have room := head.room
    have gap0 : m-p.h + (p.h-p.f) + clearance p.w ≤ min m (m+e) := by omega
    have hp : 0 < p.h-p.f := by omega
    obtain ⟨E,A',hst,hmove⟩ := movement hs hphase hlow hw gap head.mobile hp head.angle
    obtain ⟨B,A'',hsolo,hsingle⟩ := movement h0 s.unit hlow hw gap0 head.alone hp head.angle'
    rw [zero_add] at hsolo
    have hc := packet_size (r:=rank p.w) (C:=B) (A:=A'') s ha hm (by omega : p.h ≤ m) he head.clock
      (reserve head.alone).2.2.2 head.solo head.prior (by simpa using hsolo)
    have heq : m-p.h+(p.h-p.f)=m-p.f := by omega
    rw [heq] at hmove hsingle
    have hcv := Slope29.Slope.curve head.ready head.fits
    refine ⟨E,A',?_,?_⟩
    · simpa only [boundary,phase,ranks,Nat.mul_add] using hst
    · refine Cove.Trip.cons (j:=p) (R:=factor d p.old) (β:=(p.s.p:ℝ)/2^24) trip
        (by omega) (by omega) ?_ hmove hsingle hc le_rfl
      rwa [show m-p.f-(m-p.h)=p.h-p.f by omega]

#print axioms movement
#print axioms run_packets
end CollatzLocal.Narrow.DensityRoute.Port.Flower
end
end
