module

public import Level.Count.Arc.ArcFinite
public import Level.Count.Arc.ArcPacked

/-!
# Compressed integer receipts at individual low frequencies

The rotations come from the certified 16-bit tables and the rounded
cubic. Only the two row coordinates and their radius are stored. A
triangular index puts these three numbers into one fixed-width record.
-/

@[expose] public section
namespace CollatzLocal.Narrow.ArcInteger
open Five.Baby (Point Inside checkTo checkTo_sound)
open Orbit

def dotX (h : Pair) (x : ℕ) : ℤ := R48 * (h.x * polyX x - h.y * polyY x)
def dotY (h : Pair) (x : ℕ) : ℤ := R48 * (h.x * polyY x + h.y * polyX x)

def rounded (h : Pair) (x : ℕ) : Point :=
  let d := ((polyD * scale : ℕ) : ℤ)
  ⟨dotX h x / d, dotY h x / d, 0⟩

def phasePoint (m d : ℕ) : Point :=
  rounded (packedPhase (m * 65536 / d % 65536)) (fineAngle (m * 65536 % d) d)

private theorem rem_norm (x y : ℤ) {d : ℕ} (hd : 0 < d) :
    Inside (x - d * (x / (d : ℤ))) (y - d * (y / (d : ℤ))) (25*d) := by
  have hb (v : ℤ) : 0 ≤ v - d * (v / (d : ℤ)) ∧ v - d * (v / (d : ℤ)) ≤ d := by
    have ht : (0 : ℤ) < d := by exact_mod_cast hd
    rw [mul_comm (d : ℤ), show v - (v / (d : ℤ)) * d = v % (d : ℤ) from
      sub_eq_of_eq_add (Int.emod_add_ediv_mul v d).symm]
    exact ⟨Int.emod_nonneg v ht.ne', (Int.emod_lt_of_pos v ht).le⟩
  have hu (v : ℤ) : (v - d * (v / (d : ℤ))) * (v - d * (v / (d : ℤ))) ≤
      (d : ℤ) * d := mul_self_le_mul_self (hb v).1 (hb v).2
  rw [Inside]
  push_cast
  linarith only [hu x, hu y, sq_nonneg (d : ℤ)]

theorem rounded_ok (h : Pair) (x : ℕ) : Round h x (rounded h x) := by
  rw [Round, Nat.mul_assoc 25 polyD scale]
  exact rem_norm (dotX h x) (dotY h x) (by decide : 0 < polyD * scale)

theorem phasePoint_ok (m d : ℕ) : Rotation m d (phasePoint m d) := by
  rw [Rotation, phasePoint, packedPhase_eq (Nat.mod_lt _ (by decide : 0 < 65536))]
  exact rounded_ok _ _

theorem checkTo_iff {f : ℕ → Bool} {n : ℕ} :
    checkTo f n = true ↔ ∀ i < n, f i = true := by
  refine ⟨fun h _ hi => checkTo_sound h hi, ?_⟩
  induction n with
  | zero => intro; rfl
  | succ n ih =>
    intro h
    rw [checkTo, Bool.and_eq_true]
    exact ⟨ih fun i hi => h i (by omega), h n (by omega)⟩

namespace Low

def M : ℕ := 2^50
def K : ℕ := 2^28

structure Leaf where
  n : ℕ
  b : ℕ
  data : ℕ

def unpack (data t j : ℕ) : Point :=
  if t = 0 then ⟨M,0,M⟩ else
  let i := (t*(t+1))/2 + j - 1
  let p := data >>> (155*i)
  ⟨((p % 2^52 : ℕ) : ℤ) - 2^51, (((p >>> 52) % 2^52 : ℕ) : ℤ) - 2^51,
    (p >>> 104) % 2^51⟩

def weight (s j : ℕ) : ℕ :=
  Pnum s j * K * Sden s / (Snum s * Pden s j) + 1

theorem weight_ok (s j : ℕ) :
    Pnum s j * K * Sden s ≤ weight s j * Snum s * Pden s j := by
  have hs : 0 < Snum s := Nat.mul_pos (by decide) (Lden_pos _)
  rw [Nat.mul_assoc (weight s j), Nat.mul_comm (weight s j)]
  exact (Nat.lt_mul_div_succ _ (Nat.mul_pos hs (Pden_pos _ _))).le

def rot (s u a b t j : ℕ) : Point :=
  phasePoint ((2^u*a+3^s*b*2^u)*3^j) (3^s*2^(t+1))

def charge (a : Row) (t j : ℕ) : ℕ :=
  3 + (right a t j).b * 32 / (2 * R48)

def build (s u a : ℕ) (p : Leaf) : Receipt where
  n := p.n
  M := M
  K := K
  a := unpack p.data
  z := rot s u a p.b
  w := weight s
  v := fun _ _ => 32
  q := charge (unpack p.data)

def ok (s u a : ℕ) (p : Leaf) : Bool :=
  let A := unpack p.data
  decide (p.b < 2^17 ∧ 2^17 ∣ a + p.b*3^s ∧ p.n ≤ u+17) &&
  checkTo (fun t => checkTo (fun j =>
    decide (Valid (A (t+1) j) ∧ Paid R48 (left A t j) (right A t j)
      (rot s u a p.b t (j-1)) (A (t+1) j) 32 (charge A t j))) (t+2)) p.n &&
  decide (1000 * debit p.n A (charge A) (weight s) ≤ discount u * (M*K))

theorem sound {s u a : ℕ} {p : Leaf} (h : ok s u a p = true) :
    ∃ b < 2^17, 2^17 ∣ a + b*3^s ∧ ∃ c : Receipt, c.accept s u b (2^u*a) 0 (3^s) = true := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hb,hd,hn⟩,hc⟩,hp⟩
  let A := unpack p.data
  have he (t : ℕ) (ht : t < p.n) (j : ℕ) (hj : j ≤ t+1) :
      Valid (A (t+1) j) ∧ Paid R48 (left A t j) (right A t j)
        (rot s u a p.b t (j-1)) (A (t+1) j) 32 (charge A t j) :=
    of_decide_eq_true (Receipt.check_step (m := fun t => t+2) hc ht (Nat.lt_succ_of_le hj))
  refine ⟨p.b,hb,hd,build s u a p,?_⟩
  simp only [Receipt.accept, build, Bool.and_eq_true, checkTo_iff]
  refine ⟨⟨⟨⟨⟨decide_eq_true ⟨by decide,by decide,by positivity,hn,rfl,rfl⟩,?_⟩,?_⟩,?_⟩,?_⟩,
    decide_eq_true hp⟩
  · intro i hi j hj
    apply decide_eq_true
    cases i with
    | zero =>
      change Valid (⟨M,0,M⟩ : Point)
      decide +kernel
    | succ i => exact (he i (by omega) j (by omega)).1
  · intro t _ j _
    refine decide_eq_true ⟨phasePoint_ok _ _, Or.inr ?_⟩
    simp
  · intro t ht j hj
    exact decide_eq_true (he t ht j (by omega)).2
  · intro j _
    exact decide_eq_true (weight_ok _ _)

def layer (s : ℕ) (g : ℕ → Leaf) : Bool :=
  checkTo (fun u => checkTo (fun a =>
    if a % 2 = 1 ∧ a % 3 ≠ 0 then ok s u a (g (2^u*a)) else true)
      (3^s / 2^(u+1) + 1)) 16

theorem lower {s : ℕ} {g : ℕ → Leaf} (ht : s ≤ 10)
    (h : layer s g = true) (hnext : LowCover (s+1)) : LowCover s := by
  intro k hk hkt u hu hp a ha ho he hx
  rcases hk.eq_or_lt with heq | hks
  · subst k
    have hu' : u < 16 := by
      by_contra! hl
      have hh : (2 : ℕ)^17 ≤ 3^10 :=
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 17 ≤ u+1)).trans
          ((le_mul_of_one_le_right (Nat.zero_le _) ha).trans
            (he.trans (Nat.pow_le_pow_right (by decide : 0 < 3) ht)))
      exact absurd hh (by decide)
    have ha' : a < 3^s / 2^(u+1) + 1 :=
      Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by positivity : 0 < (2:ℕ)^(u+1))).mpr
        (by rw [Nat.mul_comm]; exact he))
    have hn : a % 2 = 1 ∧ a % 3 ≠ 0 :=
      ⟨Nat.odd_iff.mp ho, fun he => hx (Nat.dvd_of_mod_eq_zero he)⟩
    rw [layer] at h
    have hc := Receipt.check_step (m := fun v => 3^s / 2^(v+1)+1) h hu' ha'
    rw [ite_eq_left hn] at hc
    exact sound hc
  exact hnext k hks hkt u hu hp a ha ho he hx

private def leaves3 : ℕ → Leaf
  | 1 => ⟨4,9709,0x2000000000003f89ecb77271fc1f232eff15c987f88bcae1f3c78a3a15d443767cf111f3da9440f214421a4e7b0c8efb6b2497108701c7b7b46818b24c25372c5f3c937d0d6665ea89080c7b5982000000000004000000000000420000000000008000000000007e27b2ddc9c7f87c8cbbfc572725e5a802d05ef24f435ddb397af7990eb6ac85437d3071fba73204f47660638f1c865609fbed844000000000004000000000000440000000000010000000000008f53eccf94e577b69410371e6a2beb620bf32e31c3b1b76b47a0de5b11a5b86f6400000000000200000000000024000000000001000000000000be247bc1a88e9301bb21885d9820000000000008000000000000a000000000000⟩
  | 2 => ⟨2,9709,0x100000000000177353612e53d972a1d7885c65903b8a516a687503aa2c0c29fd0ff5a9330217ce40000000000020000000000002400000000000100000000000043b09a446c6ff4f91977f8ae4f20000000000008000000000000a000000000000⟩
  | 4 => ⟨3,9709,0x8000000000007995406f7e08284c6fb156f1c512e70ddb425b0fa42e6e718294edfd56c1fb8782142461c086d61206bc2557d4a1bf336aabbf50400000000000400000000000044000000000000fffffffffffe8eb1035f5b610865657bc9beda3f91379de899d15bdc4a206b793bbbd279b0422400000000000200000000000024000000000000ffffffffffff472e480c96ebd4e4c51bd4d3c220000000000008000000000000a000000000000⟩
  | 5 => ⟨3,48545,0x80000000000178a77e50524f6832b2bde4df6c0a802b98f992af5930c8912330febf2052671ca2a3a1aeed0ac626bd4406fc251ef321d6d590a040000000000040000000000004400000000000100000000000181db843e57719701bb21885d982637d8ab78e3b0d1245c4f445edc1631179c986400000000000200000000000024000000000001000000000000b7353612e53d832a1d7885c65a20000000000008000000000000a000000000000⟩
  | 7 => ⟨5,67963,0x400000000004fc01bb8193944ffc475ae959780a0fc4df5d9ba01967df21d9ddf610821b542203cc0fca55db4c00ae8e35aa46bc33ffe1ff4bc860a1ab85ec2c81746a51650ea85dc94ed6c0660be190516c054f49342047f85afcbd237c12e9a0800000000002000000000000208000000000002000000000013e00ddc0c9ca2bfe23ad74acbc06bbc0df5405184c983777b3a97b43cb5f1479816da5f3f19e62f2834275afb011272dcfbefe6c27e2a74ba7ea9df22873302065e96697c56d6e0200000000000400000000000042000000000000800000000002780377032728b7f88eb5d2b2f02778618309fa2fe09632fff6c1276bdf67b659e3246c6f82f621dcece8052dd7ddbfaad83f70f4400000000000400000000000044000000000001000000000001872e480c96ebe8e4c51bd4d3c33578a1de8e698cb57542af852cf6b6fe733e43e400000000000200000000000024000000000001000000000001345cad74d78a93505277d0334720000000000008000000000000a000000000000⟩
  | 8 => ⟨6,9709,0x400000000005fc2b04cc1ac69feda5040dc79821b10f632c56be0d886540971c0cd3d13906068878d904df158790355cb7467284ca9cd3a7992080d401baf6b4f9aa446f2b02b04f84bb4ea87a08303b1104e5e0067207820f5a082db145277b00e5281272b2e40d174e511c89405cf47dbcae28100000000000800000000000081000000000000400000000002fc2b04cc1ac6afeda5040dc79a1befd08035905e8827cbbd3e4a0f1f30b74d1344fb843ef9dcebbf30633f9ea942e6b6bcbdf6c01f3ed56830f37e65501bdf8207ee2eed4a00920b03b1a9769f909747bcb5862105a65a0ea4a44080000000000200000000000020800000000000200000000000be1582660d6353f6d28206e3cd0bc437fd43bef78163991cf2bb88b5481aca101118fef6e079950345af4e2eb3ceebecafe63806201bb3c3a9dbe15d8dd33afd9e178791803c33420000000000040000000000004200000000000080000000000078560998358d57db4a081b8f342aaaf9d14a3952a4d67e43584cfa6d55f3f58085bffbdf38f1922f68c2e40e96e4ed7becf6cb3c400000000000400000000000044000000000000ffffffffffff8ba3528b287567505277d033493e465dfe2b93b28078e5b35b6f2fb48fd056ea0400000000000200000000000024000000000000ffffffffffffccd57f2103efa498df62ade38e20000000000008000000000000a000000000000⟩
  | 10 => ⟨2,48545,0x10000000000007c4f65bb938fe8f91977f8ae4e125afbf23865f0bcc72e4813d4f1f05e89f0a684000000000002000000000000240000000000010000000000004eb1035f5b612465657bc9beda20000000000008000000000000a000000000000⟩
  | 11 => ⟨5,106799,0x400000000002fdcd4d84b94f6fca875e217196041a946cb047201b2c804e6321fc439bfe2b13434a101c89e073fdd97187088243495c0ddf5aa872788a6a234f81ea7d99f29cb791b5d905bbad0a6e35ca15ea2f6b4cd7f2ed0104bc34a0eb866080000000000200000000000020800000000000200000000000bee6a6c25ca7b3e543af10b8cb03628f4813c48830c167db9c9b8179581cfe705186bb27c5cb28ef5e32335c6c4ee1e5b27970e8345095a3c7211d8f7b1be63cee22d5206b284042000000000004000000000000420000000000008000000000027b9a9b09729ec7950ebc42e32c1c7bb85cb016b063143ace0aaae432b04fdf6c05080d47154825b9509805a07de268711d73ab6c4000000000004000000000000440000000000010000000000018ff911f9b1ae87f11d6ba565e4393146f534f0cc7ad281ece55b09ee6e5ca03ea400000000000200000000000024000000000001000000000000b0ac13306b1a93b69410371e6820000000000008000000000000a000000000000⟩
  | 13 => ⟨2,126217,0x1000000000001732a80defc103898df62ade38c19595ef26fb6af7548122ed8dee82dfc6eb32544000000000002000000000000240000000000010000000000013006ee064e5183f11d6ba565e220000000000008000000000000a000000000000⟩
  | _ => ⟨0,0,0⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem layer3 : layer 3 leaves3 = true := by decide +kernel

theorem lower3 (h : LowCover 4) : LowCover 3 :=
  lower (by decide) layer3 h

end Low
end CollatzLocal.Narrow.ArcInteger
end
