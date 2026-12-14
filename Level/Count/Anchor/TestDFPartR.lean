module

public import Level.Count.Estimate.TwinClaimHistory
public import Level.Count.Angles.PrefixD
public import Level.Count.Anchor.TestDFPartO
public import Level.Count.Anchor.TestDFPartQ
public import Level.Count.Angles.PrefixBJ
public import Level.Count.Angles.PrefixV
public import Level.Count.Angles.PrefixBM
public import Level.Count.Angles.PrefixCB
public import Level.Count.Angles.PrefixCC
public import Level.Count.Angles.PrefixBO

/-! # The unmarked estimate at binary skip 109 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option linter.style.longLine false

private def at109p2l9batch0 : List Branch :=
  [⟨2, false, 0, [(9, 0), (10, 64), (12, 704), (12, 448), (12, 960), (9, 96), (7, 16), (7, 8), (7, 24), (11, 452), (8, 36), (10, 212), (10, 180), (10, 116), (8, 12), (10, 108), (8, 28), (11, 444), (11, 124), (8, 2), (11, 178), (11, 370), (8, 10), (11, 298), (11, 106), (8, 26), (11, 506), (5, 6)], 0x000100010c520c52000000000c510c5200000c520d510d5300000000000000000d5611550000105400000f5100000e5300000d5300000d520d53000000000d530d5200000c52000000000c520c5200000d530d5200000d530d5100000000000000000000000100000b520c520c51000000000b510001000000000b520b51000000010b520000000000000001000000000c520c5200000c510c520000000000010c510c520000000000000c520c520000000100000c510c5200000c520c5200000000000000000c520d520d53000000000c520c51000000000c520c5100000b52000000000c520c5100000c520d510d530000000000000c520c5300000d530d5200000c52000000000000000000000b500b5200000c520c5100000c510c520000000000000c520c5100000b5200000c520c5200000c510c520000000000000000000100000000000000000c520c5100000c520c52000000000c520c51000000010000000000010c520c52000000000c520c5200000d520d5300000d510d5300000000000000000000000100000b510c510c5200000000000100000b510b5200000c520c5100000b520000000000000001000000000c520c5200000c520c51000000000001000000010c510c5300000c520c52000000000000000000010b520b51000000000c520c5100000c510c52000000000c520c5200000c530c5200000000000000000000000100010c520c52000000000c510c5200000c520c510000000000000c520c5100000c520c52000000000c520d520d53000000000d530d530e51000000000c520000000000000000000000000000000100010000000100010c520c5100000b5200000c520c5100000c530c52000000000000000000010001000000010c5300000000000100000001000000000000000000000000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p2l9batch0Ok : proved 109 644 2 9 at109p2l9batch0 := by
  apply History.verify_sound (p := prefix2p9u109) prefix2p9u109Eq
  · decide +kernel
  · exact ⟨⟨(Cell.halves (i := 2) (l := 9) at109p4l10a9r0 at109p5l10a9r0), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a10r64 at109p5l10a10r64), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a12r704 at109p5l10a12r704), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a12r448 at109p5l10a12r448), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a12r960 at109p5l10a12r960), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a9r96 at109p5l10a9r96), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a7r16 at109p5l10a7r16), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a7r8 at109p5l10a7r8), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a7r24 at109p5l10a7r24), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a11r452 at109p5l10a11r452), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a8r36 at109p5l10a8r36), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a10r212 at109p5l10a10r212), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a10r180 at109p5l10a10r180), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a10r116 at109p5l10a10r116), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a8r12 at109p5l10a8r12), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a10r108 at109p5l10a10r108), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a8r28 at109p5l10a8r28), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a11r444 at109p5l10a11r444), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a11r124 at109p5l10a11r124), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a8r2 at109p5l10a8r2), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a11r178 at109p5l10a11r178), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a11r370 at109p5l10a11r370), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a8r10 at109p5l10a8r10), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a11r298 at109p5l10a11r298), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a11r106 at109p5l10a11r106), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a8r26 at109p5l10a8r26), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a11r506 at109p5l10a11r506), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a5r6 at109p5l10a5r6), True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, True.intro⟩

theorem at109p2l9a3r0 : Cell 109 644 2 9 3 false 0 :=
  at109p2l9batch0Ok.1

private def at109p2l9batch1 : List Branch :=
  [⟨3, false, 1, [(11, 65), (17, 32705), (8, 33), (8, 17), (12, 177), (11, 393), (8, 41), (10, 25), (10, 217), (10, 57), (5, 5)], 0x00010c520c5300000c520c52000000000c510d530d52000000000c520c530000000000000e55105300000e5400000e5200000d5300000d520d53000000000d510d5300000c520000000000010000000000010c520c5200000c520c510000000000000b510c520c5200000000000100000000000000010e530e5200000d5300000d530d52000000000c520d530d510000000000000b520c510c5200000000000000010b5200000d510d5300000c5200000d520d5300000c510000000000000000000000000c510c5200000c500c52000000000c520c5100000c520c520000000000000c520c5200000c520001000000000b520c510c520000000000000000000100000001000111550000105300000f5400000e5100000d5300000d520d53000000000d520d5300000d510d530000000000000d520d5300000c5200000001000000000c520c5100000d530d5200000c53000000000d530d5100000c5200000d530d5200000d520d53000000000000000000000000000000000000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p2l9batch1Ok : proved 109 644 2 9 at109p2l9batch1 := by
  apply History.verify_sound (p := prefix2p9u109) prefix2p9u109Eq
  · decide +kernel
  · exact ⟨⟨(Cell.halves (i := 2) (l := 9) at109p4l10a11r65 at109p5l10a11r65), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a17r32705 at109p5l10a17r32705), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a8r33 at109p5l10a8r33), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a8r17 at109p5l10a8r17), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a12r177 at109p5l10a12r177), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a11r393 at109p5l10a11r393), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a8r41 at109p5l10a8r41), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a10r25 at109p5l10a10r25), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a10r217 at109p5l10a10r217), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a10r57 at109p5l10a10r57), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a5r5 at109p5l10a5r5), True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, True.intro⟩

theorem at109p2l9a4r1 : Cell 109 644 2 9 4 false 1 :=
  at109p2l9batch1Ok.1

private def at109p2l9batch2 : List Branch :=
  [⟨3, false, 3, [(7, 3), (10, 179), (10, 243), (11, 203), (8, 43), (11, 411), (11, 475), (8, 59), (11, 263), (11, 199), (8, 39), (10, 215), (10, 247), (11, 399), (11, 367), (11, 415), (11, 351), (8, 63)], 0x00010b520b51000000010b520000000000010b5100000c520c5200000c520c51000000000000000000000c520c5100000c520c510000000000010c520c520000000000000b520c520c51000000000b520c510c5200000000000000000d520d5300000d530e520d530000000000000c520d530d510000000000000b520b510000000000010c520c51000000000c520c5200000d510d5300000c5200000000000000000000000000010c520d510d53000000000c520d530d5100000000000000000d530d5200000d510d53000000000d530d5300000c52000000000c520c5200000d530d5200000d530d510000000000000000000000010c520c5200000c520c510000000000000b510c520c52000000000c530c5200000b51000000000000000000010d530d5200000c510000000100000b520c520c510000000000000c520c5100000c520c520000000000010d530e520d54000000000c520000000000000000000000000000000100010c520c52000000000c520c5100000c510c5200000000000000010c510c52000000000c520c5100000b52000000000000000000010e530e5200000d5300000d530d5200000000000100000c510c5200000c510c520000000000000c510c5200000b5200000c520c5200000c510c5200000000000000000000000000010c510d530d52000000000c520c5200000000000000010b520d510d5300000c5200000000000000000c520d520d53000000000c530c52000000000c520c5100000b51000000000c520c5100000c520c52000000000c520c5200000c520c51000000000000000000000001000000000000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p2l9batch2Ok : proved 109 644 2 9 at109p2l9batch2 := by
  apply History.verify_sound (p := prefix2p9u109) prefix2p9u109Eq
  · decide +kernel
  · exact ⟨⟨(Cell.halves (i := 2) (l := 9) at109p4l10a7r3 at109p5l10a7r3), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a10r179 at109p5l10a10r179), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a10r243 at109p5l10a10r243), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a11r203 at109p5l10a11r203), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a8r43 at109p5l10a8r43), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a11r411 at109p5l10a11r411), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a11r475 at109p5l10a11r475), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a8r59 at109p5l10a8r59), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a11r263 at109p5l10a11r263), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a11r199 at109p5l10a11r199), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a8r39 at109p5l10a8r39), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a10r215 at109p5l10a10r215), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a10r247 at109p5l10a10r247), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a11r399 at109p5l10a11r399), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a11r367 at109p5l10a11r367), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a11r415 at109p5l10a11r415), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a11r351 at109p5l10a11r351), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10a8r63 at109p5l10a8r63), True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, True.intro⟩

theorem at109p2l9a4r3 : Cell 109 644 2 9 4 false 3 :=
  at109p2l9batch2Ok.1

private def at109p2l9batch3 : List Branch :=
  [⟨2, true, 0, [(12, 128), (12, 896), (12, 576), (13, 1472), (17, 32704), (10, 160), (10, 96), (7, 16), (7, 8), (7, 24), (5, 4), (11, 386), (17, 32706), (8, 34), (10, 18), (13, 466), (10, 178), (10, 242), (8, 10), (10, 106), (8, 26), (10, 58), (17, 32698), (10, 250), (5, 6)], 0x000100010c530d510d53000000000c520c52000000000000000111550000105400000f5400000e5300000d5200000d530e510d530000000000000d520d5300000d520d53000000000000000100000000000100000c520c5100000b510000000100000b520b5100000b520b5100000000000000010000000000010c520c5200000c520d530d51000000000000000000010b520c520c5100000000000000000c520d530001000000000c510c52000000000b520b52000000000c520c5200000c510d530d5200000000000000010000000000000001000111550000105400000f5400000e5300000d5200000d530d51000000000d520d5300000d520d530000000000000d520d5300000c5100000c520c5200000000000000010d530d5200000d530d520000000000000c520c530e5100000d53000000000d510d5300000d530d52000000000000000000000000000000000000000100010001000000010b520b5100000001000000010d530d5100000c5200000c520c520000000000000000000111540000105400000f5300000e5400000d530e520000000000010d53000000000d530e520d53000000000d530d520000000000000d520d5300000c52000000010c5200000000000000010c5200000d530d5200000001000000000c520d530d52000000000d520d5300000c53000000000000000000000000000000000000⟩,
   ⟨2, true, 1, [(5, 1), (7, 5), (7, 21), (7, 13), (11, 29), (11, 285), (11, 349), (11, 477), (9, 61), (9, 125), (5, 3), (7, 7), (9, 23), (11, 343), (9, 55), (9, 119), (7, 15), (7, 31)], 0x0001000100000001000100000c520c5200000c520c530000000000010b52000000000001000000000001000000000001000000010001000000010c520c520000000000010b52000000000b520b530000000100010000000000000000000100000001000100000000000100000000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p2l9batch3Ok : proved 109 644 2 9 at109p2l9batch3 := by
  apply History.verify_sound (p := prefix2p9u109) prefix2p9u109Eq
  · decide +kernel
  · exact ⟨⟨(Cell.halves (i := 2) (l := 9) at109p4l10m12r128 at109p5l10m12r128), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10m12r896 at109p5l10m12r896), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10m12r576 at109p5l10m12r576), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10m13r1472 at109p5l10m13r1472), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10m17r32704 at109p5l10m17r32704), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10m10r160 at109p5l10m10r160), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10m10r96 at109p5l10m10r96), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10m7r16 at109p5l10m7r16), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10m7r8 at109p5l10m7r8), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10m7r24 at109p5l10m7r24), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10m5r4 at109p5l10m5r4), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10m11r386 at109p5l10m11r386), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10m17r32706 at109p5l10m17r32706), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10m8r34 at109p5l10m8r34), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10m10r18 at109p5l10m10r18), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10m13r466 at109p5l10m13r466), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10m10r178 at109p5l10m10r178), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10m10r242 at109p5l10m10r242), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10m8r10 at109p5l10m8r10), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10m10r106 at109p5l10m10r106), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10m8r26 at109p5l10m8r26), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10m10r58 at109p5l10m10r58), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10m17r32698 at109p5l10m17r32698), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10m10r250 at109p5l10m10r250), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10m5r6 at109p5l10m5r6), True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨(Cell.halves (i := 2) (l := 9) at109p4l10m5r1 at109p5l10m5r1), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10m7r5 at109p5l10m7r5), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10m7r21 at109p5l10m7r21), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10m7r13 at109p5l10m7r13), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10m11r29 at109p5l10m11r29), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10m11r285 at109p5l10m11r285), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10m11r349 at109p5l10m11r349), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10m11r477 at109p5l10m11r477), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10m9r61 at109p5l10m9r61), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10m9r125 at109p5l10m9r125), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10m5r3 at109p5l10m5r3), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10m7r7 at109p5l10m7r7), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10m9r23 at109p5l10m9r23), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10m11r343 at109p5l10m11r343), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10m9r55 at109p5l10m9r55), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10m9r119 at109p5l10m9r119), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10m7r15 at109p5l10m7r15), ⟨(Cell.halves (i := 2) (l := 9) at109p4l10m7r31 at109p5l10m7r31), True.intro⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, True.intro⟩⟩

theorem at109p2l9m3r0 : Cell 109 644 2 9 3 true 0 :=
  at109p2l9batch3Ok.1

theorem at109p2l9m3r1 : Cell 109 644 2 9 3 true 1 :=
  at109p2l9batch3Ok.2.1

theorem at109p2l9a3r1 : Cell 109 644 2 9 3 false 1 :=
  Cell.split (by decide) at109p2l9a4r1 at109p2l9a4r3

theorem at109p2l9 : Sector 109 644 2 9 :=
  roots at109p2l9a3r0 at109p2l9a3r1 at109p2l9m3r0 at109p2l9m3r1

private def at109p12l11batch0 : List Branch :=
  [⟨16, false, 32704, [], 0x0c56⟩,
   ⟨16, false, 32702, [], 0x0c55⟩,
   ⟨16, true, 32704, [], 0x0e56⟩,
   ⟨16, true, 32702, [], 0x0c57⟩,
   ⟨16, true, 32705, [], 0x0e55⟩,
   ⟨16, true, 32701, [], 0x0b57⟩,
   ⟨16, true, 32703, [], 0x0c57⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p12l11batch0Ok : proved 109 644 12 11 at109p12l11batch0 := by
  apply History.verify_sound (p := prefix12p11u109) prefix12p11u109Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩

theorem at109p12l11a17r32704 : Cell 109 644 12 11 17 false 32704 :=
  at109p12l11batch0Ok.1

theorem at109p12l11a17r32702 : Cell 109 644 12 11 17 false 32702 :=
  at109p12l11batch0Ok.2.1

theorem at109p12l11m17r32704 : Cell 109 644 12 11 17 true 32704 :=
  at109p12l11batch0Ok.2.2.1

theorem at109p12l11m17r32702 : Cell 109 644 12 11 17 true 32702 :=
  at109p12l11batch0Ok.2.2.2.1

theorem at109p12l11m17r32705 : Cell 109 644 12 11 17 true 32705 :=
  at109p12l11batch0Ok.2.2.2.2.1

theorem at109p12l11m17r32701 : Cell 109 644 12 11 17 true 32701 :=
  at109p12l11batch0Ok.2.2.2.2.2.1

theorem at109p12l11m17r32703 : Cell 109 644 12 11 17 true 32703 :=
  at109p12l11batch0Ok.2.2.2.2.2.2.1

private def at109p13l11batch0 : List Branch :=
  [⟨16, false, 32704, [], 0x0d54⟩,
   ⟨16, false, 32702, [], 0x0b57⟩,
   ⟨16, true, 32704, [], 0x0d56⟩,
   ⟨16, true, 32702, [], 0x0c56⟩,
   ⟨16, true, 32705, [], 0x0d56⟩,
   ⟨16, true, 32701, [], 0x0d55⟩,
   ⟨16, true, 32703, [], 0x0d56⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p13l11batch0Ok : proved 109 644 13 11 at109p13l11batch0 := by
  apply History.verify_sound (p := prefix13p11u109) prefix13p11u109Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩

theorem at109p13l11a17r32704 : Cell 109 644 13 11 17 false 32704 :=
  at109p13l11batch0Ok.1

theorem at109p13l11a17r32702 : Cell 109 644 13 11 17 false 32702 :=
  at109p13l11batch0Ok.2.1

theorem at109p13l11m17r32704 : Cell 109 644 13 11 17 true 32704 :=
  at109p13l11batch0Ok.2.2.1

theorem at109p13l11m17r32702 : Cell 109 644 13 11 17 true 32702 :=
  at109p13l11batch0Ok.2.2.2.1

theorem at109p13l11m17r32705 : Cell 109 644 13 11 17 true 32705 :=
  at109p13l11batch0Ok.2.2.2.2.1

theorem at109p13l11m17r32701 : Cell 109 644 13 11 17 true 32701 :=
  at109p13l11batch0Ok.2.2.2.2.2.1

theorem at109p13l11m17r32703 : Cell 109 644 13 11 17 true 32703 :=
  at109p13l11batch0Ok.2.2.2.2.2.2.1

private def at109p6l10batch0 : List Branch :=
  [⟨16, false, 32700, [], 0x0c55⟩,
   ⟨16, false, 32706, [], 0x0c55⟩,
   ⟨16, false, 32705, [], 0x0e54⟩,
   ⟨16, false, 32701, [], 0x0c56⟩,
   ⟨16, false, 32703, [], 0x0d56⟩,
   ⟨16, true, 32700, [], 0x0c56⟩,
   ⟨16, true, 32706, [], 0x0d56⟩,
   ⟨12, true, 71, [], 0x0d4e⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p6l10batch0Ok : proved 109 644 6 10 at109p6l10batch0 := by
  apply History.verify_sound (p := prefix6p10u109) prefix6p10u109Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩⟩⟩⟩⟩⟩

theorem at109p6l10a17r32700 : Cell 109 644 6 10 17 false 32700 :=
  at109p6l10batch0Ok.1

theorem at109p6l10a17r32706 : Cell 109 644 6 10 17 false 32706 :=
  at109p6l10batch0Ok.2.1

theorem at109p6l10a17r32705 : Cell 109 644 6 10 17 false 32705 :=
  at109p6l10batch0Ok.2.2.1

theorem at109p6l10a17r32701 : Cell 109 644 6 10 17 false 32701 :=
  at109p6l10batch0Ok.2.2.2.1

theorem at109p6l10a17r32703 : Cell 109 644 6 10 17 false 32703 :=
  at109p6l10batch0Ok.2.2.2.2.1

theorem at109p6l10m17r32700 : Cell 109 644 6 10 17 true 32700 :=
  at109p6l10batch0Ok.2.2.2.2.2.1

theorem at109p6l10m17r32706 : Cell 109 644 6 10 17 true 32706 :=
  at109p6l10batch0Ok.2.2.2.2.2.2.1

theorem at109p6l10m13r71 : Cell 109 644 6 10 13 true 71 :=
  at109p6l10batch0Ok.2.2.2.2.2.2.2.1

theorem at109p6l10a17r32704 : Cell 109 644 6 10 17 false 32704 :=
  (Cell.halves (i := 6) (l := 10) at109p12l11a17r32704 at109p13l11a17r32704)

theorem at109p6l10a17r32702 : Cell 109 644 6 10 17 false 32702 :=
  (Cell.halves (i := 6) (l := 10) at109p12l11a17r32702 at109p13l11a17r32702)

theorem at109p6l10m17r32704 : Cell 109 644 6 10 17 true 32704 :=
  (Cell.halves (i := 6) (l := 10) at109p12l11m17r32704 at109p13l11m17r32704)

theorem at109p6l10m17r32702 : Cell 109 644 6 10 17 true 32702 :=
  (Cell.halves (i := 6) (l := 10) at109p12l11m17r32702 at109p13l11m17r32702)

theorem at109p6l10m17r32705 : Cell 109 644 6 10 17 true 32705 :=
  (Cell.halves (i := 6) (l := 10) at109p12l11m17r32705 at109p13l11m17r32705)

theorem at109p6l10m17r32701 : Cell 109 644 6 10 17 true 32701 :=
  (Cell.halves (i := 6) (l := 10) at109p12l11m17r32701 at109p13l11m17r32701)

theorem at109p6l10m17r32703 : Cell 109 644 6 10 17 true 32703 :=
  (Cell.halves (i := 6) (l := 10) at109p12l11m17r32703 at109p13l11m17r32703)

private def at109p14l11batch0 : List Branch :=
  [⟨16, false, 32703, [], 0x0c55⟩,
   ⟨16, true, 32704, [], 0x0c57⟩,
   ⟨16, true, 32703, [], 0x0e55⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p14l11batch0Ok : proved 109 644 14 11 at109p14l11batch0 := by
  apply History.verify_sound (p := prefix14p11u109) prefix14p11u109Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, ⟨True.intro, True.intro⟩⟩⟩

theorem at109p14l11a17r32703 : Cell 109 644 14 11 17 false 32703 :=
  at109p14l11batch0Ok.1

theorem at109p14l11m17r32704 : Cell 109 644 14 11 17 true 32704 :=
  at109p14l11batch0Ok.2.1

theorem at109p14l11m17r32703 : Cell 109 644 14 11 17 true 32703 :=
  at109p14l11batch0Ok.2.2.1

private def at109p30l12batch0 : List Branch :=
  [⟨16, true, 32704, [], 0x0b58124e0000⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p30l12batch0Ok : proved 109 644 30 12 at109p30l12batch0 := by
  apply History.verify_sound (p := prefix30p12u109) prefix30p12u109Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at109p30l12m17r32704 : Cell 109 644 30 12 17 true 32704 :=
  at109p30l12batch0Ok.1

private def at109p31l12batch0 : List Branch :=
  [⟨16, true, 32704, [], 0x0c57⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p31l12batch0Ok : proved 109 644 31 12 at109p31l12batch0 := by
  apply History.verify_sound (p := prefix31p12u109) prefix31p12u109Eq
  · decide +kernel
  · exact ⟨True.intro, True.intro⟩

theorem at109p31l12m17r32704 : Cell 109 644 31 12 17 true 32704 :=
  at109p31l12batch0Ok.1

private def at109p15l11batch0 : List Branch :=
  [⟨16, false, 32703, [], 0x0c56⟩,
   ⟨16, true, 32703, [], 0x0c57⟩]

set_option maxHeartbeats 22000000 in
-- Check every terminal price and its congruence exclusion in the kernel.
private theorem at109p15l11batch0Ok : proved 109 644 15 11 at109p15l11batch0 := by
  apply History.verify_sound (p := prefix15p11u109) prefix15p11u109Eq
  · decide +kernel
  · exact ⟨True.intro, ⟨True.intro, True.intro⟩⟩

theorem at109p15l11a17r32703 : Cell 109 644 15 11 17 false 32703 :=
  at109p15l11batch0Ok.1

theorem at109p15l11m17r32703 : Cell 109 644 15 11 17 true 32703 :=
  at109p15l11batch0Ok.2.1

theorem at109p15l11m17r32704 : Cell 109 644 15 11 17 true 32704 :=
  (Cell.halves (i := 15) (l := 11) at109p30l12m17r32704 at109p31l12m17r32704)

end CollatzLocal.Narrow.TwinClaim
end
