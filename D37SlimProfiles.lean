module
public import D37TrimEncode
public import D37SlimBook
public import D37SlimGame

/-! Each packed profile reuses a proved game. The trit width is shortened
before physical releases and every angular inequality is checked again. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Slim
open Bellman
set_option maxHeartbeats 130000000
set_option maxRecDepth 32768
set_option exponentiation.threshold 500000


open Trim (Encoded Ordered width clock measured_encoded)
open _root_.CollatzLocal.Narrow.LiftReplay
def sheetParts (i : ℕ) := if i ≤ 133 then Strategy.parts i else SlimSet.parts (i-133)
def sheetTarget (i : ℕ) := if i ≤ 133 then Strategy.target i else SlimSet.target (i-133)

theorem sheetGame (i : ℕ) (hl : 1 ≤ i) (hu : i ≤ 230) :
    Game (frames (sheetParts i)) 0 (sheetTarget i) := by
  by_cases h : i ≤ 133
  · simpa only [sheetParts,sheetTarget,ite_eq_left h] using Strategy.game i hl h
  · simpa only [sheetParts,sheetTarget,ite_eq_right h] using SlimSet.game (i-133) (by omega) (by omega)

def Good (p i : ℕ) (bs : List Part) : Prop :=
  1 ≤ i ∧ i ≤ 230 ∧ 0 < Lite.old p ∧ 584 ≤ width p ∧ 0 < sheetTarget i ∧
  (3 ≤ Lite.num p 0 ∨ (Lite.num p 0 = 2 ∧ Lite.num p 1 = 1)) ∧
  (Pass.motion p).length ≤ 6 ∧
  frames bs = frames (sheetParts i) ∧
  Bellman.Fits (width p) (Lite.shift p) (sheetTarget i) 0 bs ∧
  Ordered p (width p) 0 0 10 bs

theorem Good.encoded {p i : ℕ} {bs : List Part} (h : Good p i bs) : Encoded p := by
  obtain ⟨h₁,h₂,hn,hm,ht,hs,hl,he,hf,ho⟩ := h
  have game := sheetGame i h₁ h₂
  rw [← he] at game
  have hp : (0::0::Pass.motion p).Perm ((Lite.model p).copies id) := by
    rw [Pass.head_row p hs]
    exact List.Perm.cons _ (List.Perm.cons _ (List.perm_append_comm
      (l₁:=Pass.lows p) (l₂:=[Pass.lead p])))
  have hw : Lite.mWidth (Lite.old p) = 36 + width p := by unfold width at hm ⊢;omega
  have hc : 60 ≤ Trim.clock p 0 := Nat.le_add_right _ _
  apply measured_encoded hn
  intro z hz a _
  have hx : ¬ 3 ∣ z+3*a := by omega
  obtain ⟨e,y,C,U,_,he',_,hy,hh,hd⟩ := Trim.scene (cost:=Trim.clock p) hm _ hx
  obtain ⟨c,R,hr,hmv⟩ := Trim.exact_motion hn hw (by positivity) hc hp hd
    (Trim.realizes Bellman.angular hl ho hf ht game _ _ _ _ he' hh)
  exact ⟨_,y,c,R,hy,hr,hmv⟩

private def block (i : ℕ) : ℕ :=
  if i < 32 then 0x2e02a0930000000000002f52b5920000000000003092c99100000000000031e2de900000000000003332f38f0000000000003473078e00000000000035c31c8d0000000000003713318c0000000000003853458b00000000000039a35a8a0000000000003ae36e890000000000003c3383880000000000003d8398870000000000003ec3ac86000000000b8eb4e9450c000000000ba3b639570c000000000bb8b789690c000000000bccb8c97b0c000000000be1ba198d0c000000000bf5bb599a0c000000000c0abca9ad0c000000000c1fbdf9bb0c000c33bf39cc93356009000c48c089e294756b09000c5cc1c9ed95157109000c71c319ff96263601000c86c46a1497664301000c9ac5aa2098164a01000cafc6fa3699565701000cc4c84a479a566201000cd8c98a579b466c0100000000000000000000 else
  if i < 64 then 0x2cc28cab0000000000002b7277aa0000000000002f52b5310000000002792391d5a900000000028e24e1eaa80000000002a22621fea70000000000003092c9a60000000000002f52b5a50000000003713312cda40000000003853452e1a30000000000002b7277340000000000002cc28c360000000000002e02a0340000000003092c9265a20000000000002792393400000000000028e24e340000000000002a2262340000000002b7277213a10000000002cc28c228a00000000002e02a023c9f0000000002f52b52519e0000003092c924111b3300000000031e2de27a9d0000000003332f328f9c0000000003473072a39b00000000035c31c2b89a000000000000265225990000000000002792399800000000000028e24e970000000000002a2262960000000000002b7277950000000000002cc28c94 else
  if i < 96 then 0x2cc28c2110d02d0000000003092c9265b6000000000000265225b5000000000000279239b40000000000003332f38f0000000000003473078e0000000003ec3ac348b30000000000003092c92b00000031e2de2530eb2d0000003332f32630f12d000000000000347307170000002f52b52310dd2d00000031e2de2740ea3a0000000000003092c91700000000039a35a2f6b200000000000031e2de170000000000003332f3170000002e02a023c0de3a0000003092c92420e42d0000000003332f307d320000000002cc28c06a320000000002e02a006e320000002e02a02210d72d0000000002f52b5072320000000003092c90763200000000031e2de07a320000000000003332f3b1000000000000347307b000000000031e2de27aaf0000000003ae36e30aae00000000000031e2dead0000000000002e02a0ac else
  if i < 128 then 0x2792391cf0b62d0000000000002f52b5920000000000002e02a01c00000028e24e1df0bc2d0000000003ae36e30ac30000000002cc28c228c20000000000003ae36ec10000002b72772130de3a00000000027923905b3200000000028e24e05f320000000003c338331fc00000002a22621ef0c32d0000000000003092c9910000000000002f52b51c0000000002e02a023cbf0000000002a226206f3b00000000000031e2de900000000000003c3383be0000000002a2262063320000002b72772010ca2d0000000003d8398334bd0000000000002a2262bc00000000000028e24ebb000000000000279239ba0000000002f52b5251b90000000000003d8398b80000000000003ec3acb70000002f52b5233114330000002cc28c2230d1390000000002b7277066320000002cc28c2280de3a0000000002b727706f3b else
  if i < 160 then 0x2b72772010fc3300000000035c31c2b8cf00000000000031e2de2a00000035c31c2830fe2d0000000003473072a3ce0000000003d8398334cd00000000000035c31c1c0000003473072740f82d00000000034730707d3b0000000003332f328fcc0000000003c338331fcb0000000003ec3ac348ca0000002a22621ef0f3330000002792391d50de3a0000000000002a2262210000000003853452e1c90000000000002b72771c00000000000028e24e210000000002a22621fec80000000000002cc28c94000000000000385345c700000028e24e1ea0de3a0000002792391d50c53900000000039a35a2f6c60000000000002cc28c1c0000000002b7277213c50000000000002e02a09300000000000039a35ac400000028e24e1ea0c53900000000028e24e06f3b00000028e24e1df0eb330000002a22621fe0de3a else
  if i < 192 then 0x4013c13442504f0004013c135d2e3147740004153d53712e3147740000000004153d5371d9000bb8b7896a8d75da01000bccb8c9798e55e301000be1ba198b8f653c09000bf5bb599a904544090000000003d8398334d8000c0abca9ae91754f09000b8eb4e9468d53826f0000000004013c135dd70000003853452a510c2d0000000000003853452a0000000003c338331fd60000000000003713312a0000000004013c135dd5000ba3b639568c55ce01000bb8b789678d552909000bccb8c97c8e85340900000000000035c31c2a0000000003ae36e30ad4000ba3b639598c8521090000000000003473072a00000000039a35a2f6d30000000003853452e1d20000003713312ab106390000000003713312cdd10000000000003332f32a000b8eb4e9468b65170900000000035c31c085320000000003713312cdd0 else
  if i < 224 then 0xc33bf39d093661901000c48c089df94462201bccb8cb2697890244571000be1ba198a91339b6f000bccb8c97d9073966f00043f3ff39b2e31477400000043f3ff3792754f0000000004153d5371df00000000043f3ff39bde000000be1ba198c93280000c0abca9ab91460201000c1fbdf9bb92360c01000000bccb8c9799208000000042a3ea3672694f000000bb8b7896d91480bb8b78b1496a8f543f710000000004153d5371dd0000000004013c135ddc000bb8b789688f338e6f0000004153d535525c4f00042a3ea3862e31477400000000042a3ea386db000be1ba198d8f85f001ba3b63afe9568e243671000bf5bb599c9065f901000c1fbdf9bc924557090000000000003ae36e2a000b8eb4e9468b75c50100000000000039a35a2a0000000003ec3ac348da000ba3b6395b8e73896f0000003ec3ac3322444f else
  if i < 256 then 0xc48c08a009ba3dd81000c5cc1ca149ba3dd81000c1fbdf9d79ba3dd81000c33bf39cf9543b56f00047c43c3d62f71507400000047c43c3ac2994f00000000047c43c3d8e5c1fbdfb789bd94346471000000c1fbdf9bf96380000c33bf39eb9ba3dd81000c0abca9c29ba3dd81000c48c089dd9613ba6f0000000004534133afe40004684283c42e914a74c0abcab669af93645e71000bf5bb59ad9ad3dd8100000046842839c28e4f0000000004684283c4e3000000c0abca9ac95080000c1fbdf9c09463af6f000c0abca9ac9333a76f000c5cc1c9ef95362c01bf5bb5b4f99a92245471000be1ba19999993dd8100000000043f3ff39be2be1ba1b3d98c91544e71000bf5bb599e9263a26f0004534133af2e31477400000045341338a2814f00000000042a3ea386e10000000004534133afe0000000bf5bb599993e80 else
  if i < 288 then 0xcafc6fa679ba3dd81c71c31bc7a0098248271000c86c46a3e9ba3dd81000c9ac5aa529ba3dd81000c5cc1c9f29753c26f000000c33bf39cc96f80c5cc1cbb59f197447b71000c71c31a019833c76f000c71c31a299ba3dd81c48c08ba39e1965474710004914513e8305156740000004914513c02a74f0000000004914513ede6c33bf3b8b9cd95246b71 else
  0

private def code (i : ℕ) := (block i >>> (80 * (i % 32))) % (2^80)
private def strategy (i : ℕ) := code i % 256

private def retime (z : ℕ) : List Part → List Part
  | [] => []
  | b::bs => ⟨b.f,z % 4096⟩ :: retime (z >>> 12) bs

private def parts (i : ℕ) :=
  retime (code i >>> 8) (sheetParts (strategy i))

private theorem frames_retime (z : ℕ) (bs : List Part) :
    frames (retime z bs) = frames bs := by
  induction bs generalizing z with
  | nil => rfl
  | cons b bs ih =>
    simp only [retime,frames,List.map_cons]
    rw [show List.map Part.f (retime (z >>> 12) bs) = List.map Part.f bs from ih _]

def orderCheck (p m c r : ℕ) : ℕ → ℕ → ℕ → List Bellman.Part → Bool
  | k,t,_,[] => decide (k=(Pass.motion p).length ∧ t=m)
  | k,t,v,b::bs =>
    decide (k ≤ b.f.n ∧ b.f.n ≤ (Pass.motion p).length ∧ b.f.v ≤ v ∧
      (b.f.v=10 ∨ b.f.v=9 ∨ b.f.v=8 ∨ b.f.v=5) ∧
      b.e+Pass.gap b.f.v ≤ m ∧ t ≤ b.e ∧
      b.e ≤ m ∧ m ≤ 3400 ∧ b.f.v ≤ 13 ∧
      (b.f.v=5 → b.e-t=64) ∧
      (1000*c)^2 * Bellman.Slack b t ≤ (512*r)^2 * Bellman.den b.f) &&
    (((Pass.motion p).take b.f.n).drop k).all (fun j => decide (m+57 ≤ Trim.clock p j+t)) &&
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


private def check (i : ℕ) : Bool :=
  let p := profile i
  let k := strategy i
  decide (1 ≤ k ∧ k ≤ 230 ∧ 0 < Lite.old p ∧ 584 ≤ width p ∧ 0 < sheetTarget k ∧
    (3 ≤ Lite.num p 0 ∨ (Lite.num p 0 = 2 ∧ Lite.num p 1 = 1)) ∧
    (Pass.motion p).length ≤ 6) &&
    orderCheck p (width p) (Lite.shift p) (sheetTarget k) 0 0 10 (parts i)

private theorem checked : Lite.pack check 1 269 = true := by decide +kernel

theorem profiles (i : ℕ) (hl : 1 ≤ i) (hu : i ≤ 269) : Encoded (profile i) := by
  have h := Lite.in_pack checked hl (by omega : i < 1+269)
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨h₁,h₂,hn,hm,ht,hs,hl'⟩,ho⟩ := h
  exact Good.encoded (i:=strategy i) (bs:=parts i)
    ⟨h₁,h₂,hn,hm,ht,hs,hl',frames_retime _ _,orderCheck_sound ho⟩

#print axioms sheetGame
#print axioms checked
#print axioms profiles
end CollatzLocal.Narrow.DensityRoute.Port.Slim
end
