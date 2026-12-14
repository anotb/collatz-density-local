module

public import Level.Count.Power.PowerMixed
public import Level.Count.Comparison.ActiveAtoms
public import Level.Count.Comparison.ErrorPack

/-!
# Rational upper bounds for the primitive characters

Below depth 435, each row names an integer bound and the checker finds
a supporting comparison among the four profiles. Later bounds use the
power formula. The adjacent comparisons let one price every character
in the same band at its smallest possible remaining depth.
-/

@[expose] public section
namespace CollatzLocal.Narrow.ActiveEnergy

open CollatzPosDens

-- Sixteen squared bounds per block at scale 2¹²⁸, starting at depth one.
set_option linter.style.longLine false in
def rateBlock : ℕ → ℕ
  | 0 => 0xd9c6287ba9c28d031e176ff6075c90011623cb510004de10ff7f5c3ec42340017fa8b306c25cd052e00c5633a2dc9001fdf180676b9f8569eb0392f383558002de0f35e4d4d5cfff902f34cd43cdd0042e0a62b559b69378719763648ab110060075215b9c6cc638c6115f6edd9af00972c837551061e66e478d522d1e95900f30316a94046815d85d5d99eef4b8f0179446ab52ad2547ce1edc9474ff65f025d55c0659bf84d92fb6cc0a4374d8404475db87cfb6cb29920e836d51dd48a0805b2ee69fd71188fa2b0eb0e87816a104abc43af096157b5d68ba5ace8b730249086a3b3f92529d9f216bb539f2f9355569d70bb8d9dd88c38f5a77dbd53ae
  | 1 => 0x107bf798fbcbec34c6259aa515b4f000135eb29fe71bef68ceb382b360a6700016c2bf5f2f938ef80783512061a810001abec131b33924117fec669d6d8ee0001f6d51f54bf95ccccd1c018c6e2d800024edb3a37a35b09158df8a658bc970002b64a100ec27031b6a27c8e8bd93300032fd42d52139257ad8911825fac2e0003bea500f4df0597e8779103d3dd030004667605c3c621fec9dac37f3395e400052ba7a01a82d29809829876061e5c0006135e55f4b7a63834d2b4f5ef3200000723a5246ced0c5a624fbd01489a1b00086395d7e2fc7a60215094e2380dbc0009db887423ab9798cbc5ed739c86ec000b954ae911fe72c61620a34d86e72c
  | 2 => 0x13f6d641da410bf74cbfdd3f9d390000177585056e1b4a2d7faf0dd6a41000001b90d265222965ce6237958206fb00002064292e47ea22d41763cf9362fe0000260fc0dd24a3481cc3aa8b2a856800002cb974b392ee1dfe36b11ccf7e250000348dc076af83a60fc054de56f05600003dc0e96af0a325059b33710d443e000048905b4d69e7baec9b52ebe8ed440000554442641653c0c1975a17e2d6f8000064316d56dd0ecc75721173d84346000075bb836245c21c767582567c13b500008a579da7f746b5fda79446a24de50000a28f54f6d635b99c91fb2f1e31c20000bf04586e2ac5893c985150c1e0620000e074a4f0e57de81bfc5108b3c721
  | 3 => 0x182dc6d1bb7a5de0d1aa351997a000001c69558c9d62fd62aaf803311d60000021629330e00bf912c98758ab3bb00000273ab445e52c222e434e8c8f2d2000002e18bd649ca78d062f32a5b6c1b00000362a87b652ad5ee110471bf5643000003fa5f30d6aba110181deef9d674000004aca4d939eb4d517c76b2fcd5a10000057e1fa6f17878e9f4373f7eca8c000006744626412bb4458d4d1bf60ecf0000079583b66bd4ebed149dd5d6730b000008e96365558f5590fbd1e0a28dcb00000a78c24bcc9485f6ea00ef84917400000c4e0abab13a8ea7606c39e7514c00000e7579c411529fb45ddddadefda9000010fd70f07450f84a713b34a6e8d1
  | 4 => 0x1d487d478cbbad0137657a48760000002268cb791b5cdd8de8eb55ba19000000286ed3c384bcfd70eb14881a590000002f82cd363c565d7b8c10a25ea900000037d3f91700e1fc657332df550a0000004199de5ecc74f9db50cf715ba60000004d15bc7127af016742a41910410000005a943eb8e2665a378284c4c7e30000006a6f7c8678263a18467e093ddd0000007d115289833a99740a4056162b00000092f62594dce366c7673d3cf774000000acb0211bfe9baeff784eef09e2000000caeb07123c4ff8c03eda518c3d000000ee70aa9f0ca22d8432fbc6e737000001182e338f1b0c0c4536fe471306000001493a4da60e4ff7a9370e56f2e0
  | 5 => 0x4f69800979f6304177721908a000000056b85288815a02406cf0a961100000005eb34e9bbc690e80f09dd2ab20000000676a4c222b83e6ef9bda876b2000000070ee9838a4792c55c625157b000000007b531792cbb964981cb641ad9000000086ac6bfd39ed8b80a8506c85a000000093111d5344c4e56da48d543460000000a099c639bc10629afd81945b50000000af6144f767f325bd8a8e824590000000bf84f0cc40ebaac4c698d1ef00000000d124d43146f8c0b2b2ce3e4a20000000f5c178e3330a999ed8a2baba0000000120c6da5ecf15980772f9bd63f0000001535431335577b9b121aa4ed3f00000018ebafd8d92900398bfcd840a0
  | 6 => 0x136a8f9c5d9b4df9cd96794e400000001533fa13182a99eeac3cfafbf000000017277c8645b9879946d3df43d00000001948f69ee42421f5749f5186b00000001b9ca347de4b52c7a594ead6f00000001e272113edacf7f593e430808000000020ed7b6953bf0468e4cf53819000000023f534859fe9e85789e44631400000002744506d63e8e60625e23242200000002ae160dd8cb9f26fd086676f000000002ed3925615c42c21f36015a6500000003322ba57fa6b3fc8c9789cf78000000037d766f2ac3c255db732dfca100000003cfaefbfedf76a50a9ba5d8fa00000004297886fcb211bc5b7cfab5ae000000048b855097e126878da9377058
  | 7 => 0x80d01f34f40e095a348e249c0000000080d01f34f40e095a348e249c0000000080d01f34f40e095a348e249c0000000080d01f34f40e095a348e249c0000000080d01f34f40e095a348e249c0000000080d01f34f40e095a348e249c0000000080d01f34f40e095a348e249c000000008caabfe086f4a0a03576486d00000000999ca384bf682829a093bbfb00000000a7bf7d168339018423bcfa4100000000b72f5cf86958b0b7036adac800000000c80ae8b1a7024ac19bd7374600000000da7397c5889c8eadce701bf100000000ee8df6243fd04a1172ed341f000000010481ecb8edda3c18da62c9ff000000011c7b10a4f488d1f91e266a1e
  | 8 => 0x2cfaace549f0cc88f717dbf80000000030a645dbbc84a7286ab15bb100000000349e8aa31ea3f51aebd2433a0000000038e9bcdcaac42d8f6576e043000000003d8ea0db033f8054a5730f3c000000004294884c522802d0b2f33b7c0000000048035dc3304f5219065d8177000000004de3b1308141b90d8cd2e89a00000000543ec561edb2cf86ab281cc2000000005b1e9e9a40952a302c387e2200000000628e125aa756613d864132d1000000006a98d875b638907f2a6677ae00000000734b9d871977c0bdf89cb43d000000007cb416ed0e0776c4762a83de0000000080d01f34f40e095a348e249c0000000080d01f34f40e095a348e249c
  | 9 => 0x2995f6f3cd12838ac018b5ca000000002995f6f3cd12838ac018b5ca000000002995f6f3cd12838ac018b5ca000000002995f6f3cd12838ac018b5ca000000002995f6f3cd12838ac018b5ca000000002995f6f3cd12838ac018b5ca000000002995f6f3cd12838ac018b5ca000000002995f6f3cd12838ac018b5ca000000002995f6f3cd12838ac018b5ca000000002995f6f3cd12838ac018b5ca000000002995f6f3cd12838ac018b5ca000000002995f6f3cd12838ac018b5ca000000002995f6f3cd12838ac018b5ca000000002995f6f3cd12838ac018b5ca000000002995f6f3cd12838ac018b5ca000000002995f6f3cd12838ac018b5ca
  | 10 => 0x1482457271b9185b4c44d5880000000015d7aa38017b5654f24c9e9b00000000174341e0d08a738e07ce2b510000000018c67df3099588e9c262cf06000000001a62e7fbfe005125eabf5912000000001c1a23201ed5fc261ae92678000000001dededc4f7bbc6529fcc51d0000000001fe02356dcd156feb868ff7f0000000021f2be2c1893851ec8555950000000002427d98784d1583358e3fffa000000002681b3bc99b1649ed29ec685000000002902b0771fc7724617a4f45c000000002995f6f3cd12838ac018b5ca000000002995f6f3cd12838ac018b5ca000000002995f6f3cd12838ac018b5ca000000002995f6f3cd12838ac018b5ca
  | 11 => 0x87d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000090ac7889c81cdb80e806aad0000000009a14baf71bf3f058b5b5583000000000a41995a05e1c474729e3ce1000000000aec537381318a94d3333384000000000ba2277f034f99860213f1a5000000000c63ce47fafd7b4cc28745fd000000000d320c9df552be7adbcb0912000000000e0db41ca33fe8ab0dbc8c74000000000ef7a400e0a7ba749b84075f000000000ff0ca0b958f8e7b135e36df0000000010fa237357fb8e3e2278cddd000000001214bde5c409c006a2ac6ff8000000001341b8998fd6cea89493b415
  | 12 => 0x87d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b3
  | 13 => 0x87d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b3
  | 14 => 0x87d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b3
  | 15 => 0x87d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b3
  | 16 => 0x87d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b3
  | 17 => 0x87d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b3
  | 18 => 0x87d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b3
  | 19 => 0x87d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b3
  | 20 => 0x68d7ab50f743aea681aa29f0000000006cc1ec3f57b4edb53f74f2000000000070d19a56a7da1ca5574838e00000000075081b5f1d585e2bbd7bf560000000007966e27d302eeb0f8335a2d0000000007def70b153145eb4f7188a700000000082a3555c70c8b3f96a6920e00000000087842ec95bf3d0c5db3c08f00000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b300000000087d73ecc1a81366744978b3
  | 21 => 0x3a50c5b12b9c8f8954ba0220000000003c7e3f05a0e7d4d28b5d6ee0000000003ec08996b80235b47f5230200000000041186c65e61e319931417300000000004386b5e30b71be91ec4e0dd000000000460c3c337d990a5ff11fad900000000048a9dd7bb91818be306c3e10000000004b60802bd35760aa1542cc10000000004e31134ec769f8b2dd84f99000000000511c8edcb8e75e2c1f16a760000000005423f4104927c30bb285bdf00000000057484dbf1c406c0378432820000000005a8ab0b5ac36612ca88df230000000005dec3c168a00e7f73531b3f000000000616e19bd2d23513a53a6daa00000000065117ea473df022fa5e6905
  | 22 => 0x206fb02409da2804c67b31200000000021a5c435bd116d6480eb4c100000000022e76c826aeb12beefbdf9c000000000243517bafae2fa3f9c7fa66000000000258f38b27e6156c59e532db00000000026f64685b45e508a2da29cc000000000286abcc406c34a32f64b40500000000029ed1b9a0fa4d4bafbf23790000000002b7de7fdb4f738ecb30a2e80000000002d1dabdbe9eb5e88ac9c63b0000000002eccf64825b2f3c8d53cfb3000000000308c5bada0013da7f5c0c09000000000325c7602643a1dfc5d5129a000000000343de4fc4ce2d5c70c9b2b100000000036314e47f9900fd3b84203100000000038375dc1d23b0bbbb6170f6
  | 23 => 0x120aae4fadf589c714b18a600000000012b727208a4e007e4318beb000000000136a10b55dae2d171f02b5a0000000001423a89fb8b601b4a71ae7e00000000014e42ebdbe8796639696ce500000000015abe5501f4d9a0d5312237000000000167b1110e4dd2eece734d950000000001751f94b194bbd9a9e1c0140000000001830e7f34f9c4aa9dde50fb000000000191829c116f5a8bd2b5a2230000000001a080e49612396a41837c5c0000000001b00e819e57892547fdfedd0000000001c030cd5897d032ba5ca31a0000000001d0ed551d93275bfb54ace30000000001e249db5990f18a7b17324c0000000001f44c5987c369c285d9e76f
  | 24 => 0xa0901315420d45c5647a160000000000a68efe406fda535b2abddc0000000000acc73aa72dfdfea6b6bffc0000000000b33aec37f4be1564538b660000000000b9ec4b5740344114b180630000000000c0dda5a329b7618d6cda4f0000000000c8115ebe4f1f7d9531b7fa0000000000cf89f1224db75f4108195f0000000000d749eefa194a70baab1f760000000000df5403047a71da0b448aa70000000000e7aaf17f021227c26b7e450000000000f0519919c2e3dc04af94820000000000f94af3f424e638200aa8f10000000001029a18a329bd56333c470f00000000010c423b417c3c64a9f5fb5b00000000011646ae89a8bb9e832c8c90
  | 25 => 0x594eed044d4c3e1b3ac2fe00000000005ca4adcefc4be2870f02e70000000000601a5026e9266a6dc183f1000000000063b104d160c683d95a958d0000000000676a07f52dc2f0c57c302c00000000006b46a187643939de337a8800000000006f4825bc3db569695f7d850000000000736ff57c2bfd4b1916896a000000000077bf7edd4b08f3e1bc9fd600000000007c383da15bf378897b6334000000000080dbbbb8743e3f09ead091000000000085ab91c88e5fc78464d56700000000008aa967ba2a44b414705ae000000000008fd6f54a2e27cf2c0aee2b0000000000953602a139f46fd3c924d100000000009ac868f0a146815859f2d0
  | 26 => 0x31acd38bbc058a51dbb67f00000000003387b385c1fd420b30d420000000000035744f1ef4ae711de146a2000000000037734fdc5e95d0b7e1b023000000000039856597953c2d354aa02900000000003bab46bb3cfb957fb406b100000000003de5b081cf43ea5fc32ba8000000000040356736b8f904aafed6310000000000429b3679e7532bf220eb1200000000004517f185da80d037dca2ee000000000047ac73785626b1fda8ed2800000000004a599f9dc8c2291487552500000000004d2061bf83e05b6efcc9b200000000005001ae74e01543f9dfca62000000000052fe8377689ebba045e43f00000000005617e7fa2baaa4a0cac3b9
  | 27 => 0x2e29beabd88f4e429c614200000000002fe30bc60d3db13c3b7a87
  | _ => 0

def rateSq (s : ℕ) : ℕ :=
  if s = 0 then 2 ^ 128 else
  if s < 435 then (rateBlock ((s - 1) / 16) >>> (128 * ((s - 1) % 16))) % 2 ^ 128
  else (2 ^ 128 * 2462517) / (1000000 * s ^ 5) + 1

noncomputable def rate (s : ℕ) : ℝ := √((rateSq s : ℝ) / 2 ^ 128)

theorem rate_nonneg (s : ℕ) : 0 ≤ rate s := Real.sqrt_nonneg _

private def enough (a b v : ℕ) : Bool :=
  decide (0 < a ∧ 0 < b ∧ 2 ^ 128 * b ^ 2 ≤ v * a ^ 2)

private def valid (s : ℕ) : Bool :=
  decide (rateSq (s + 1) ≤ rateSq s) &&
    (((enough (unmarkedNum s) (unmarkedDen s) (rateSq s) ||
     enough (earlyNum 10840 10450 122 s) (earlyDen 122 s) (rateSq s)) ||
     enough (earlyNum 10815 10400 145 s) (earlyDen 145 s) (rateSq s)) ||
     enough (earlyNum 10790 10320 190 s) (earlyDen 190 s) (rateSq s))

private def scan : ℕ → Bool
  | 0 => true
  | n + 1 => valid n && scan n

private theorem valid_at {s n : ℕ} (hn : scan n = true) (hs : s < n) : valid s = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan, Bool.and_eq_true] at hn
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hs) with rfl | h
    · exact hn.1
    exact ih hn.2 h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
-- All 435 rows and the last comparison against the power formula.
private theorem verified {s : ℕ} (hs : s < 435) : valid s = true :=
  valid_at (n := 435) (by decide +kernel) hs

private theorem enough_bound {a b v : ℕ} {w : ℝ} (hv : enough a b v = true)
    (hw : (a : ℝ) / b ≤ w) : 1 / w ^ 2 ≤ (v : ℝ) / 2 ^ 128 := by
  rw [enough, decide_eq_true_eq] at hv
  obtain ⟨ha,hb,he⟩ := hv
  have hh : (2 : ℝ) ^ 128 * (b : ℝ) ^ 2 ≤ (v : ℝ) * (a : ℝ) ^ 2 := by
    exact_mod_cast he
  refine (one_div_le_one_div_of_le (by positivity : 0 < ((a : ℝ) / b) ^ 2)
    (pow_le_pow_left₀ (by positivity) hw 2)).trans ?_
  rw [div_pow]
  field_simp
  linarith only [hh]

private theorem early {s : ℕ} (hs : s < 435) :
    1 / mixedWeight s ^ 2 ≤ (rateSq s : ℝ) / 2 ^ 128 := by
  have h := verified hs
  simp only [valid, Bool.and_eq_true, Bool.or_eq_true] at h
  unfold mixedWeight
  rcases h.2 with ((h | h) | h) | h
  · apply enough_bound h
    rw [← unmarkedWeight_early hs.le]
    exact le_max_left _ _
  · exact enough_bound h ((le_max_left _ _).trans (le_max_right _ _))
  · exact enough_bound h ((le_max_left _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  exact enough_bound h ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))

private theorem late {s : ℕ} (hs : 435 ≤ s) :
    1 / mixedWeight s ^ 2 ≤ (rateSq s : ℝ) / 2 ^ 128 := by
  have hp : 0 < s := by omega
  have hi : 2 ^ 128 * 2462517 ≤ 1000000 * s ^ 5 * rateSq s := by
    rw [rateSq, ite_eq_right hp.ne', ite_eq_right (not_lt.mpr hs)]
    exact (Nat.lt_mul_div_succ _ (by positivity : 0 < 1000000 * s ^ 5)).le
  calc
    _ ≤ 1 / unmarkedWeight s ^ 2 :=
      one_div_le_one_div_of_le (pow_pos (unmarkedWeight_pos _) _)
        (pow_le_pow_left₀ (unmarkedWeight_pos _).le (le_max_left _ _) _)
    _ ≤ 2462517 / (1000000 * (s : ℝ) ^ 5) := by
      refine (unmarkedWeight_fifths hs).2.trans_eq ?_
      rw [← div_div]
      norm_num
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm 2462517,
        mul_comm (rateSq s : ℝ)]
      exact_mod_cast hi

theorem rateSq_anti : Antitone rateSq := by
  apply antitone_nat_of_succ_le
  intro s
  by_cases hs : s < 435
  · have h := verified hs
    rw [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  have h : 0 < s := by omega
  rw [rateSq, ite_eq_right (Nat.succ_ne_zero s), ite_eq_right (by omega : ¬s + 1 < 435),
    rateSq, ite_eq_right h.ne', ite_eq_right hs]
  apply Nat.add_le_add_right
  rw [Nat.le_div_iff_mul_le (by positivity : 0 < 1000000 * s ^ 5)]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.le_succ s) 5))).trans (Nat.div_mul_le_self _ _)

theorem rate_upper (hp : MixedProfile) {s t : ℕ} (h : s ≤ t)
    (x : ResidueGroup t) (hx : IsUnit x) : ‖refLawDft t x‖ ≤ rate s := by
  apply Real.le_sqrt_of_sq_le
  refine (hp.squared t x hx).trans (le_trans ?_
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (rateSq_anti h)) (by positivity)))
  exact if ht : t < 435 then early ht else late (not_lt.mp ht)

end CollatzLocal.Narrow.ActiveEnergy
end

/-!
# Pricing the retained counts in a band

At count d, round the diagonal 3ⁿ/2ᴴ upward at scale 2²⁸ and combine
the result with the packed probability and offset, both at scale 2⁴⁸.
The squared transform bound has scale 2¹²⁸. Removing 84 bits before
taking the upward square root leaves scale 2⁶⁰ for each summand.
-/

@[expose] public section
namespace CollatzLocal.Narrow.ActiveEnergy

open Finset

noncomputable def packedQ (c H n d : ℕ) : ℝ :=
  let x := Pack.readHead (Pack.packed c H) d
  ((x.y : ℝ) + 3 ^ n / 2 ^ H * x.p) / Pack.scale

def loss (p l r : ℕ) : ℕ :=
  (p % Batch.bound l + p / Batch.bound (r + 1)) % (Batch.base - 1)

def rootStep (n x : ℕ) := (x + n / x) / 2 + 1

/-- The initial guess affects only sharpness. One upward-rounded
arithmetic mean with the reciprocal suffices to prove the upper bound. -/
def upperRoot (n : ℕ) :=
  let x := 1 <<< ((Nat.log2 n + 2) / 2)
  rootStep n (rootStep n (rootStep n (rootStep n x)))

private theorem improve_upper (n : ℕ) {x : ℕ} (hx : 0 < x) : n ≤ rootStep n x ^ 2 := by
  have h₀ := Nat.lt_mul_div_succ n hx
  have h₁ : x + (n / x + 1) ≤ 2 * rootStep n x := by unfold rootStep; omega
  have h₂ : (n : ℤ) < (x : ℤ) * ((n / x : ℕ) + 1 : ℤ) := by exact_mod_cast h₀
  have h₃ : (x : ℤ) * ((x : ℤ) + ((n / x : ℕ) + 1 : ℤ)) ≤
      (x : ℤ) * (2 * (rootStep n x : ℤ)) := by exact_mod_cast Nat.mul_le_mul_left x h₁
  have h : (n : ℤ) ≤ (rootStep n x : ℤ) ^ 2 := by
    linarith only [h₂,h₃,sq_nonneg ((rootStep n x : ℤ) - x)]
  exact_mod_cast h

private theorem upperRoot_bound (n : ℕ) : n ≤ upperRoot n ^ 2 := by
  unfold upperRoot
  exact improve_upper n (Nat.succ_pos _)

def diagonalNum (H n : ℕ) := 2 ^ 28 * 3 ^ n / 2 ^ H + 1

def rootPrice (s D p y : ℕ) :=
  upperRoot (rateSq s * (2 ^ 28 * y + D * p) / 2 ^ 84 + 1)

private theorem diagonal_bound (H n : ℕ) :
    2 ^ 28 * ((3 : ℝ) ^ n / 2 ^ H) ≤ (diagonalNum H n : ℝ) := by
  have h : 2 ^ 28 * 3 ^ n ≤ 2 ^ H * diagonalNum H n :=
    (Nat.lt_mul_div_succ _ (by positivity : 0 < 2 ^ H)).le
  rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm (diagonalNum H n : ℝ)]
  exact_mod_cast h

private theorem price_bound (s H n d c : ℕ) :
    let x := Pack.readHead (Pack.packed c H) d
    rate s * √(packedQ c H n d) ≤ rootPrice s (diagonalNum H n) x.p x.y / (2 : ℝ) ^ 60 := by
  let x := Pack.readHead (Pack.packed c H) d
  let D := diagonalNum H n
  have hq : packedQ c H n d ≤ ((2 : ℝ) ^ 28 * x.y + D * (x.p : ℝ)) / 2 ^ 76 := by
    change ((x.y : ℝ) + 3 ^ n / 2 ^ H * x.p) / (Pack.scale : ℝ) ≤ _
    have h := mul_le_mul_of_nonneg_right (diagonal_bound H n)
      (Nat.cast_nonneg (α := ℝ) x.p)
    unfold Pack.scale D
    push_cast
    linarith only [h]
  have hi : rateSq s * (2 ^ 28 * x.y + D * x.p) ≤
      2 ^ 84 * rootPrice s D x.p x.y ^ 2 :=
    (Nat.lt_mul_div_succ _ (by decide : 0 < 2 ^ 84)).le.trans
      (Nat.mul_le_mul_left _ (upperRoot_bound _))
  have hr : (rateSq s : ℝ) * (2 ^ 28 * (x.y : ℝ) + D * (x.p : ℝ)) ≤
      2 ^ 84 * (rootPrice s D x.p x.y : ℝ) ^ 2 := by exact_mod_cast hi
  change rate s * √(packedQ c H n d) ≤ (rootPrice s D x.p x.y : ℝ) / 2 ^ 60
  rw [rate, ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  refine (mul_le_mul_of_nonneg_left hq
    (by positivity : 0 ≤ (rateSq s : ℝ) / 2 ^ 128)).trans ?_
  linarith only [hr]

def fastDigit (x i : ℕ) := (x >>> (64 * i)) % Batch.base

private theorem fastDigit_eq (x i : ℕ) : fastDigit x i = Batch.digit x i := by
  rw [fastDigit, Batch.digit, Nat.shiftRight_eq_div_pow, Batch.base_two, ← pow_mul]

def chargeTotal (p y D m l : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
    let d := l + j
    chargeTotal p y D m l j + rootPrice (m + 1 - d) D (fastDigit p d) (fastDigit y d)

def energy (c H m n l r : ℕ) :=
  let x := Pack.packed c H
  chargeTotal x.p x.y (diagonalNum H n) m l (r + 1 - l)

private theorem total_eq (p y D m l k : ℕ) :
    (chargeTotal p y D m l k : ℝ) =
      ∑ j ∈ range k, (rootPrice (m + 1 - (l + j)) D
        (Batch.digit p (l + j)) (Batch.digit y (l + j)) : ℝ) := by
  induction k with
  | zero => simp [chargeTotal]
  | succ k ih => simp only [chargeTotal, Nat.cast_add, ih, fastDigit_eq, sum_range_succ]

theorem energy_bound (c H m n l r : ℕ) :
    (∑ d ∈ Icc l r, rate (m + 1 - d) * √(packedQ c H n d)) ≤
      energy c H m n l r / (2 : ℝ) ^ 60 := by
  rw [show Icc l r = Ico l (r + 1) by ext i; rw [mem_Icc,mem_Ico]; omega,
    sum_Ico_eq_sum_range]
  simp only [energy, total_eq, sum_div]
  exact sum_le_sum fun j _ => price_bound (m + 1 - (l + j)) H n (l + j) c

def verify (a : Atom) : Bool :=
  decide (energy a.c a.H a.m a.n a.l a.r ≤ a.e ∧
    loss (Pack.packed a.c a.H).p a.l a.r ≤ a.b)

/-!
## Sharing the recurrence between adjacent bands

A checkpoint names the four packed integers after h bits and the
number of previously verified rows. Its next checkpoint must equal
the result of advancing the recurrence from that state. A row in
between is checked after exactly H − h advances from the same state.
-/

namespace Packet

def run (c h : ℕ) (x : Pack.Row) : ℕ → Pack.Row
  | 0 => x
  | k + 1 => Pack.advance (h + k + 2) (Pack.edge c (h + k + 1)) (run c h x k)

def same (x y : Pack.Row) : Bool :=
  decide (x.p = y.p ∧ x.b = y.b ∧ x.y = y.y ∧ x.t = y.t)

def accept (a : Atom) (x : Pack.Row) : Bool :=
  decide (chargeTotal x.p x.y (diagonalNum a.H a.n) a.m a.l (a.r + 1 - a.l) ≤ a.e ∧
    loss x.p a.l a.r ≤ a.b)

def rows (c h : ℕ) (x : Pack.Row) (i : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
    let a := atom (i + n)
    (decide (a.c = c ∧ h ≤ a.H) && accept a (run c h x (a.H - h))) && rows c h x i n

def valid (c h i k n : ℕ) (x y : Pack.Row) : Bool :=
  same (run c h x k) y && rows c h x i n

structure Checked (c h i : ℕ) (x : Pack.Row) : Prop where
  state : Pack.packed c h = x
  price : ∀ j < i, verify (atom j) = true

variable {c h i j k n : ℕ} {x y : Pack.Row}

private theorem run_eq (c h k : ℕ) :
    run c h (Pack.packed c h) k = Pack.packed c (h + k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [run, ih, show h + (k + 1) = h + k + 1 by omega, Pack.packed]

private theorem same_eq (h : same x y = true) : x = y := by
  cases x
  cases y
  simpa only [same, decide_eq_true_eq, Pack.Row.mk.injEq] using h

private theorem read_row (hx : Pack.packed c h = x) (hr : rows c h x i n = true)
    (hj : i ≤ j) (hu : j < i + n) : verify (atom j) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [rows] at hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    rcases eq_or_ne j (i + n) with rfl | he
    · obtain ⟨⟨⟨hc,hh⟩,ha⟩,_⟩ := hr
      rw [← hx, run_eq, Nat.add_sub_of_le hh, ← hc] at ha
      exact ha
    exact ih hr.2 (by omega)

theorem start (c : ℕ) : Checked c 0 0 Pack.init :=
  ⟨rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩

theorem changeBarrier (c' : ℕ) (hc : Checked c h i x) : Checked c' 0 i Pack.init :=
  ⟨rfl, hc.price⟩

theorem step (hx : Checked c h i x) (hv : valid c h i k n x y = true) :
    Checked c (h + k) (i + n) y := by
  rw [valid, Bool.and_eq_true] at hv
  refine ⟨?_, fun j hj => ?_⟩
  · rw [← run_eq, hx.state]
    exact same_eq hv.1
  by_cases hji : j < i
  · exact hx.price j hji
  exact read_row hx.state hv.2 (not_lt.mp hji) hj

end Packet

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
-- The initial eight bands exercise both the price and omission checks.
theorem start_scan : Packet.rows 2 0 Pack.init 0 8 = true := by decide +kernel

end CollatzLocal.Narrow.ActiveEnergy
end
