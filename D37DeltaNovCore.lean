module
public import D37Slope29
public import D37GraphData
public import D37DeltaNovMasksDefs
public import D37DeltaNovAngleDefs

/-! A row with several complementary calendars. The fields called old are
    certified deficits. Calendars store the latest packet first. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Nov
open Graph (R width)
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

structure Packet where
  h : Nat
  f : Nat
  v : Nat
  w : Nat
  s : Slope29.Slope
  old : Nat

structure Chain where
  wt : Nat
  ps : List Packet
  old : Nat

def top : List Packet → Nat
  | [] => 0
  | p::_ => p.h

open NovMasks (rank clearance supported)
open NovAngle (Angle)

def ranks : List Packet → Nat
  | [] => 0
  | p::ps => ranks ps + rank p.v

def lag (h t : Nat) : Nat := (h+64-60*t)/8

def separated : Nat → List Packet → Prop
  | _, [] => True
  | m, p::ps => p.h ≤ m ∧ clearance p.v ≤ p.f ∧ separated (p.f-clearance p.v) ps

def Packet.hit (m i : Nat) (p : Packet) : Nat :=
  if m-p.h ≤ i ∧ i < m-p.f then p.s.g else 0

def Chain.hit (m i : Nat) (a : Chain) : Nat := a.wt * (a.ps.map (Packet.hit m i)).sum

def edge0 : Graph.Line :=
  ⟨1359, 4, R + Graph.tolerance, 65114, R, 212992, 202, 0x708184554813944aad21346a115944710ec43150a54229073417d04e40fd032409901b40450084000ff93fc8fec3f98fe13f70fd73f4cfcf3f2cfc73f10fc13ef8fbb3ee0fb53eccfb13ebcfad3eacfa93e9cfa53e8cfa13e7cf9d3e6cf9a3e64f983e5cf963e54f943e4cf923e44f903e3cf8e3e34f8c3e2cf8a3e24f883e1cf863e14f843e0cf823e04f803dfcf7e3df4f7c3decf7a3de4f783ddcf763dd4f743dccf723dc4f703dbcf6e3db4f6c3dacf6a3da4f683d9cf663d94f643d8cf623d84f603d7cf5e3d74f5c3d6cf5a3d64f583d5cf563d54f543d4cf523d44f503d3cf4e3d34f4c3d2cf4a3d24f483d1cf463d14f443d0cf423d04f403cfcf3e3cf4f3c3cecf3a3ce4f383cdcf363cd4f343cccf313cbcf2d3cacf293c9cf253c8cf213c7cf1d3c6cf183c54f123c3cf0c3c24f063c08efe3be8ef53bc0eeb3b94edf3b60ed13b24ec03ad8eab3a78e8f39f8e6a394ce373850de836b8d5d3384bfd⟩

theorem edge0_ok : edge0.ok = true := by decide +kernel

def edge1 : Graph.Line :=
  ⟨1359, 4, R + Graph.tolerance, 36548, R, 245760, 210, 0x70819a7554935948ed18444150a841850293ff0fd73ee0f9e3e1cf733d88f533d14f393cb8f243c6cf133c2cf043bf8ef83bc8eed3ba0ee33b7cedb3b5ced33b40ecd3b28ec73b10ec13af8ebc3ae8eb83ad8eb43ac8eb03ab8eac3aa8ea83a98ea43a88ea13a80e9f3a78e9d3a70e9b3a68e993a60e973a58e953a50e933a48e913a40e8f3a38e8d3a30e8b3a28e893a20e873a18e853a10e833a08e813a00e7f39f8e7d39f0e7b39e8e7939e0e7739d8e7539d0e7339c8e7139c0e6f39b8e6d39b0e6b39a8e6939a0e673998e653990e633988e613980e5f3978e5d3970e5b3968e593960e573958e553950e533948e513940e4f3938e4d3930e4b3928e493920e473918e453910e433908e413900e3f38f8e3d38f0e3b38e8e3938dce3538cce3138bce2d38ace29389ce25388ce21387ce1d3868e173850e113838e0b381ce0337fcdfb37dcdf237b4de73784dda374cdcb3708db936bcda33658d8735d8d623528d2e3430ce0329cc592f8cb11⟩

theorem edge1_ok : edge1.ok = true := by decide +kernel

def edge2 : Graph.Line :=
  ⟨1359, 4, R + Graph.tolerance, 18435, R, 278528, 221, 0x1c205d55401495515442a502f3f50f8d3d54f273c04ee13b14ead3a60e8639d8e673968e4e390ce3938c0e283880e193848e0c3818e0137f0df737ccdef37acde7378cde03774dda375cdd43744dce372cdc9371cdc5370cdc136fcdbd36ecdb936dcdb536ccdb136bcdad36b0dab36a8da936a0da73698da53690da33688da13680d9f3678d9d3670d9b3668d993660d973658d953650d933648d913640d8f3638d8d3630d8b3628d893620d873618d853610d833608d813600d7f35f8d7d35f0d7b35e8d7935e0d7735d8d7535d0d7335c8d7135c0d6f35b8d6d35b0d6b35a8d6935a0d673598d653590d633588d613580d5f3578d5d3570d5b3568d593560d573558d553550d533548d513540d4f3538d4d3530d4b3528d493520d473518d453510d433508d4134fcd3d34ecd3934dcd3534ccd3134bcd2d34acd29349cd25348cd213478d1b3460d153448d0f3430d083410d0033f0cf733c8ced339cce1336ccd43330cc432eccb13298c9a3230c7c31a8c5630f8c212ff8bd32e70b512b8ca25⟩

theorem edge2_ok : edge2.ok = true := by decide +kernel

def edge3 : Graph.Line :=
  ⟨1359, 4, R + Graph.tolerance, 7573, R, 311296, 238, 0x7081828504121843bd02b3e80f383b9cea639c4e453880e003790dcc36dcda4364cd8435d8d693574d523520d3f34dcd2f34a0d21346cd15343cd0a3414d0033eccf733cccef33acce73390ce13378cdb3360cd53348ccf3330cca3320cc63310cc23300cbe32f0cba32e0cb632d0cb232c0cae32b0caa32a0ca73298ca53290ca33288ca13280c9f3278c9d3270c9b3268c993260c973258c953250c933248c913240c8f3238c8d3230c8b3228c893220c873218c853210c833208c813200c7f31f8c7d31f0c7b31e8c7931e0c7731d8c7531d0c7331c8c7131c0c6f31b8c6d31b0c6b31a8c6931a0c673198c653190c633188c613180c5f3178c5d3170c5b3168c593160c573158c553150c533148c513140c4f3138c4d3130c4b3128c493120c473118c453110c433108c413100c3f30f8c3d30f0c3b30e8c3930dcc3530ccc3130bcc2d30acc29309cc25308cc21307cc1d306cc19305cc153048c0f3030c093018c033000bfd2fe4bf52fc4bed2fa4be42f7cbda2f50bce2f20bc12ee8bb22ea8ba12e5cb8c2e00b732d90b542d08b2d2c54af82b58aac29dca312734925⟩

theorem edge3_ok : edge3.ok = true := by decide +kernel

def edge4 : Graph.Line :=
  ⟨1359, 4, R + Graph.tolerance, 1913, R, 344064, 258, 0x70818174f091ad41c4f9f3c20e9638f0df436e0d86356cd363454cf83378cc732c8c9f3238c7e31c0c63315cc4c3104c3730b8c253074c153038c073000bfa2fd0bee2fa4be42f7cbda2f54bd12f34bc92f14bc12ef4bb92ed8bb32ec0bad2ea8ba72e90ba12e78b9b2e60b962e50b922e40b8e2e30b8a2e20b862e10b822e00b7e2df0b7a2de0b762dd0b722dc0b6e2db0b6a2da0b662d90b622d80b5f2d78b5d2d70b5b2d68b592d60b572d58b552d50b532d48b512d40b4f2d38b4d2d30b4b2d28b492d20b472d18b452d10b432d08b412d00b3f2cf8b3d2cf0b3b2ce8b392ce0b372cd8b352cd0b332cc8b312cc0b2f2cb8b2d2cb0b2b2ca8b292ca0b272c98b252c90b232c88b212c80b1f2c78b1d2c70b1b2c68b192c60b172c58b152c50b132c48b112c40b0f2c38b0d2c30b0b2c28b092c20b072c18b052c10b032c04aff2bf4afb2be4af72bd4af32bc4aef2bb4aeb2ba4ae72b94ae32b84adf2b74adb2b64ad72b54ad32b44acf2b34acb2b20ac52b08abf2af0ab92ad8ab32ac0aad2aa4aa52a84a9d2a64a952a44a8c2a1ca8229f4a7729c4a6b2990a5d2958a4e2918a3d28d0a2a287ca1328189f827a49d827149b0266097c257093524148c821c87e4⟩

theorem edge4_ok : edge4.ok = true := by decide +kernel

def upperCost (w : Nat) :=
  min (edge0.cost w) (min (edge1.cost w) (min (edge2.cost w) (min (edge3.cost w) (edge4.cost w))))

def high (d x y : Nat) : Nat := (2*(d+1)+1-x-y)/2

def Packet.fee (d : Nat) (p : Packet) : Nat :=
  4 * p.s.p * (Graph.upper (d+1-p.old) - R)

def Chain.fee (d : Nat) (a : Chain) : Nat :=
  a.wt * (1024*R*(d+1-a.old) + (a.ps.map (Packet.fee d)).sum)

structure Packet.Good (P : Nat → Nat → Nat → Prop) (k b g : Nat) (p : Packet) : Prop where
  len : p.f < p.h
  mobile : supported p.v
  alone : supported p.w
  room : clearance p.w ≤ p.f
  angle : Angle (p.h-p.f) p.v p.s.c
  angle' : Angle (p.h-p.f) p.w p.s.d
  ready : p.s.ok = true
  solo : rank p.w ≤ k
  fits : p.h-p.f ≤ p.s.width
  clock : lag p.h (rank p.w) ≤ b
  prior : P (k-rank p.w) (b-lag p.h (rank p.w)) p.old

structure Chain.Good (P : Nat → Nat → Nat → Prop) (k b g : Nat) (a : Chain) : Prop where
  ne : a.ps ≠ []
  sep : separated (width k) a.ps
  pos : 0 < ranks a.ps
  rank : ranks a.ps ≤ k
  clock : lag (top a.ps) (ranks a.ps) ≤ b
  prior : P (k-ranks a.ps) (b-lag (top a.ps) (ranks a.ps)) a.old
  each : ∀ p ∈ a.ps, Packet.Good P k b g p

structure Good (P : Nat → Nat → Nat → Prop) (k b d g x y : Nat) (cs : List Chain) : Prop where
  pos : 0 < k
  limit : k ≤ 37
  dlo : 0 < d
  dhi : d ≤ 30*65536
  below : 0 < g
  time : 8 ≤ b
  correction : P (k-1) b x
  upper : P (k-1) (b-8) y
  each : ∀ a ∈ cs, Chain.Good P k b g a
  cover : ∀ i < width k - 64, g ≤ (cs.map (Chain.hit (width k) i)).sum
  bill : (cs.map (Chain.fee d)).sum < g*R*(d-upperCost (high d x y))

def Law (P : Nat → Nat → Nat → Prop) : Prop :=
  ∀ (k b d g x y : Nat) (cs : List Chain), Good P k b d g x y cs → P k b d

#print axioms edge0_ok
end CollatzLocal.Narrow.DensityRoute.Port.Nov
end

