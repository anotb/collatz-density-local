module
public import D37PremiumCalc

/-! An integer multiplier per band. Only the 61 positions with all possible
conductors inside 11 to 80 get a replacement price. -/
@[expose] public section
namespace CollatzLocal.TwiceRaw
open NoiseRaw
set_option maxRecDepth 16000
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 20000

def coeff (d : Nat) := AnchorRaw.slot 0x183f5e000018eb0f000019bd5c00001ab38b00001bcc3300001d06d100001e639200001fe32800002186b20000234fae0000253fee00002759910000299f0100002c12f500002eb86c00003192b1000034a560000037f46800003b840c00003f58f10000437819000047e6f300004cab5d000051cbae0000574ebd00005ea434000066975f00006f357e0000788cee000082ad4000008da7520000998d710000a6736f0000b46ecb0000c396d20000d404c50000e5d4040000f9223e00010e0f9d000124bf0100013d5638000157fe3a000174e374000194360c0001b62a340001daf880000202de4500022e1dff00025cffc000028fd1a60002c6e8610003029fbd0003435b3c00038986bd0003d5972d0004280b4d0004816c810004e24fbb00056e8c0c00060ca8720006bf6a2500078a2595000870e588000978a06f000aa782ce000c884ee3000f5f9ac4001296c8f600178260c7001e1b162c001e1b162c001e1b162c001e1b162c001e1b162c001e1b162c001e1b162c001e1b162c001e1b162c001e1b162c001e1b162c001e1b162c d
def dual (r : Nat) := AnchorRaw.slot 0x19465e000018c4e0000024c81000002b771e00003f29560000496692000062d95200006b529000008224f70000cfefa20000e059fe0001577b8400016ef76f00020de5080002124a540002e137c50003e9bd360003f002430005729f8b0005be33f9000737b51e0007517b82000901c5f50009ea5092000bc3b5c8000c965631000e34ee8c000ed0a2a9001006a8ed0012a32acf00136283500015cfdb500016955127001879b7520019279139001b19231e001c773df2001d7ee62c001e8f8ba4001ea182a3001eb37ede0020dc93b1001ff7313b00213b9a6b001f6dff5d00229ea579 r
def price (r : Nat) := AnchorRaw.slot 0x43f330290045ad4b0a00521717100059859ea3006901ff6700718ba9600081cdb8770088997824009682f6cf00b8910bb000c1bd377500ec192ef500f6aa88680125605443012a3cf298015f470669019a4e988301a03cfe7601ed90b54a0200fb11bd024997b98f025284f4bc029bd91f2202c11e17de03090c75a1032d767b830368edb0d70380bef29703b0d7b35203fba082ad0418a41e3404516c5032046edde7ec04907f83da04ae255d6704cde0147304d69b38630504c31d3a050a6d5ec004d77fde7f04be7e6a8e051173d6b204c1066aee04e2bf54e9047b408d8904dc539bde r

def idx (r j : Nat) := PremiumRaw.start r - 70 + j
def A (r : Nat) := 2^80 * PremiumRaw.ceiling r ^ 2 * 10^9
def B (l : Row) (r i : Nat) := (10^10)^2 * 500 * PremiumRaw.low l r i

def charge (l : Row) (r i : Nat) :=
  let d := PremiumRaw.start r + 1 - i
  let y := 4 * B l r i * dual r - A r * coeff d ^ 2
  if y = 0 then 10^12 else
    1 + (dual r * A r * SlideRaw.token d ^ 2) / y

def refund (l : Row) (r : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => refund l r j + PremiumRaw.charge l r (idx r j)

def spend (l : Row) (r : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => spend l r j + charge l r (idx r j)

def test (r : Nat) : Prop :=
  let l := recordAt set20 r
  0 < price r ∧ spend l r 61 < 10^11 ∧
    2*(PremiumRaw.price r + spend l r 61) + 9*dual r ≤ 2*(price r + refund l r 61)

instance (r : Nat) : Decidable (test r) := by unfold test; infer_instance

def early : Nat → Nat
  | 0 => 0
  | n+1 => early n + price n*(recordAt set20 n).cap

theorem fit : early 46 + (AnchorRaw.reserve set20 26 +
    (3446^2+885^2+400^2)*10^15)*10^6 ≤ 195000^2 * 10^21 := by decide +kernel

private theorem partA : ∀ i < 12, test i := by decide +kernel
private theorem partB : ∀ i < 12, test (12+i) := by decide +kernel
private theorem partC : ∀ i < 12, test (24+i) := by decide +kernel
private theorem partD : ∀ i < 10, test (36+i) := by decide +kernel

theorem rates (r : Nat) (hr : r < 46) : test r := by
  by_cases h : r < 12
  · exact partA r h
  by_cases h' : r < 24
  · simpa only [Nat.add_sub_of_le (by omega : 12 ≤ r)] using partB (r-12) (by omega)
  by_cases h'' : r < 36
  · simpa only [Nat.add_sub_of_le (by omega : 24 ≤ r)] using partC (r-24) (by omega)
  simpa only [Nat.add_sub_of_le (by omega : 36 ≤ r)] using partD (r-36) (by omega)

theorem slide_mono : ∀ d < 80, SlideRaw.token (d+1) ≤ SlideRaw.token d := by decide +kernel

#print axioms rates
#print axioms fit
#print axioms slide_mono
end CollatzLocal.TwiceRaw
end
