module

public import Level.Count.Delay.DelayedSumRows
public import Level.Count.Delay.DelayedTraceA
public import Level.Count.Delay.DelayedTraceB
public import Level.Count.Delay.DelayedTraceH
public import Level.Count.Delay.DelayedTraceP
public import Level.Count.Delay.DelayedTraceX
public import Level.Count.Delay.DelayedTraceAF
public import Level.Count.Delay.DelayedTraceAN
public import Level.Count.Delay.DelayedTraceAV
public import Level.Count.Delay.DelayedTraceBD
public import Level.Count.Delay.DelayedTraceBL
public import Level.Count.Delay.DelayedTraceBT
public import Level.Count.Delay.DelayedTraceCB
public import Level.Count.Delay.DelayedTraceCJ
public import Level.Count.Delay.DelayedTraceCR
public import Level.Count.Delay.DelayedTraceCZ
public import Level.Count.Delay.DelayedTraceDH
public import Level.Count.Delay.DelayedTraceDP
public import Level.Count.Delay.DelayedTraceDX
public import Level.Count.Delay.DelayedTraceEF
public import Level.Count.Delay.DelayedTraceEN
public import Level.Count.Delay.DelayedTraceEV
public import Level.Count.Delay.DelayedTraceFD
public import Level.Count.Delay.DelayedTraceFL
public import Level.Count.Delay.DelayedTraceFT
public import Level.Count.Delay.DelayedTraceGB
public import Level.Count.Delay.DelayedTraceGJ
public import Level.Count.Delay.DelayedTraceGR
public import Level.Count.Delay.DelayedTraceGZ
public import Level.Count.Delay.DelayedTraceHH
public import Level.Count.Delay.DelayedTraceHP
public import Level.Count.Delay.DelayedTraceHX
public import Level.Count.Delay.DelayedTraceIF
public import Level.Count.Delay.DelayedTraceIN
public import Level.Count.Delay.DelayedTraceIV
public import Level.Count.Delay.DelayedTraceJD
public import Level.Count.Delay.DelayedTraceJL
public import Level.Count.Delay.DelayedTraceJT
public import Level.Count.Delay.DelayedTraceKB
public import Level.Count.Delay.DelayedTraceKJ
public import Level.Count.Delay.DelayedTraceKR
public import Level.Count.Delay.DelayedTraceKZ
public import Level.Count.Delay.DelayedTraceLH

/-! Coverage of every dyadic cell at both angular thresholds. -/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed.Window

private theorem paidA : PaidTo 3 128 10 64
    [(61,0)] :=
  PaidTo.add 0 3 (PaidTo.start 3 128 10) (by decide) Audit.invoiceA

private theorem paidB : PaidTo 3 128 10 69
    [(65,1), (61,0)] :=
  PaidTo.add 1 4 paidA (by decide) Audit.invoiceB

private theorem paidC : PaidTo 3 128 10 75
    [(70,2), (65,1), (61,0)] :=
  PaidTo.add 2 5 paidB (by decide) Audit.invoiceC

private theorem paidD : PaidTo 3 128 10 81
    [(76,3), (70,2), (65,1), (61,0)] :=
  PaidTo.add 3 5 paidC (by decide) Audit.invoiceD

private theorem paidE : PaidTo 3 128 10 87
    [(82,4), (76,3), (70,2), (65,1), (61,0)] :=
  PaidTo.add 4 5 paidD (by decide) Audit.invoiceE

private theorem paidF : PaidTo 3 128 10 93
    [(88,5), (82,4), (76,3), (70,2), (65,1), (61,0)] :=
  PaidTo.add 5 5 paidE (by decide) Audit.invoiceF

private theorem paidG : PaidTo 3 128 10 99
    [(94,6), (88,5), (82,4), (76,3), (70,2), (65,1), (61,0)] :=
  PaidTo.add 6 5 paidF (by decide) Audit.invoiceG

private theorem paidH : PaidTo 3 128 10 105
    [(100,7), (94,6), (88,5), (82,4), (76,3), (70,2), (65,1), (61,0)] :=
  PaidTo.add 7 5 paidG (by decide) Audit.invoiceH

private theorem paidI : PaidTo 3 128 10 109
    [(106,8), (100,7), (94,6), (88,5), (82,4), (76,3), (70,2), (65,1), (61,0)] :=
  PaidTo.add 8 3 paidH (by decide) Audit.invoiceI

private theorem paidJ : PaidTo 3 128 10 113
    [(110,9), (106,8), (100,7), (94,6), (88,5), (82,4), (76,3), (70,2), (65,1), (61,0)] :=
  PaidTo.add 9 3 paidI (by decide) Audit.invoiceJ

private theorem paidK : PaidTo 3 128 10 137
    [(114,10), (110,9), (106,8), (100,7), (94,6), (88,5), (82,4), (76,3), (70,2), (65,1), (61,0)] :=
  PaidTo.add 10 23 paidJ (by decide) Audit.invoiceK

private theorem paidL : PaidTo 3 128 10 144
    [(138,11), (114,10), (110,9), (106,8), (100,7), (94,6), (88,5), (82,4), (76,3), (70,2), (65,1), (61,0)] :=
  PaidTo.add 11 6 paidK (by decide) Audit.invoiceL

private theorem sectorA : Span 144 2048 2080 :=
  Readings.span Sweep.readA paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorB : Span 144 2080 2112 :=
  Readings.span Sweep.readB paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorC : Span 144 2112 2144 :=
  Readings.span Sweep.readC paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorD : Span 144 2144 2176 :=
  Readings.span Sweep.readD paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorE : Span 144 2176 2208 :=
  Readings.span Sweep.readE paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorF : Span 144 2208 2240 :=
  Readings.span Sweep.readF paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorG : Span 144 2240 2272 :=
  Readings.span Sweep.readG paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorH : Span 144 2272 2304 :=
  Readings.span Sweep.readH paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorI : Span 144 2304 2336 :=
  Readings.span Sweep.readI paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorJ : Span 144 2336 2368 :=
  Readings.span Sweep.readJ paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorK : Span 144 2368 2400 :=
  Readings.span Sweep.readK paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorL : Span 144 2400 2432 :=
  Readings.span Sweep.readL paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorM : Span 144 2432 2464 :=
  Readings.span Sweep.readM paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorN : Span 144 2464 2496 :=
  Readings.span Sweep.readN paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorO : Span 144 2496 2528 :=
  Readings.span Sweep.readO paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorP : Span 144 2528 2560 :=
  Readings.span Sweep.readP paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorQ : Span 144 2560 2592 :=
  Readings.span Sweep.readQ paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorR : Span 144 2592 2624 :=
  Readings.span Sweep.readR paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorS : Span 144 2624 2656 :=
  Readings.span Sweep.readS paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorT : Span 144 2656 2688 :=
  Readings.span Sweep.readT paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorU : Span 144 2688 2720 :=
  Readings.span Sweep.readU paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorV : Span 144 2720 2752 :=
  Readings.span Sweep.readV paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorW : Span 144 2752 2784 :=
  Readings.span Sweep.readW paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorX : Span 144 2784 2816 :=
  Readings.span Sweep.readX paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorY : Span 144 2816 2848 :=
  Readings.span Sweep.readY paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorZ : Span 144 2848 2880 :=
  Readings.span Sweep.readZ paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorAA : Span 144 2880 2912 :=
  Readings.span Sweep.readAA paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorAB : Span 144 2912 2944 :=
  Readings.span Sweep.readAB paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorAC : Span 144 2944 2976 :=
  Readings.span Sweep.readAC paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorAD : Span 144 2976 3008 :=
  Readings.span Sweep.readAD paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorAE : Span 144 3008 3040 :=
  Readings.span Sweep.readAE paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorAF : Span 144 3040 3072 :=
  Readings.span Sweep.readAF paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorAG : Span 144 3072 3104 :=
  Readings.span Sweep.readAG paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorAH : Span 144 3104 3136 :=
  Readings.span Sweep.readAH paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorAI : Span 144 3136 3168 :=
  Readings.span Sweep.readAI paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorAJ : Span 144 3168 3200 :=
  Readings.span Sweep.readAJ paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorAK : Span 144 3200 3232 :=
  Readings.span Sweep.readAK paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorAL : Span 144 3232 3264 :=
  Readings.span Sweep.readAL paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorAM : Span 144 3264 3296 :=
  Readings.span Sweep.readAM paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorAN : Span 144 3296 3328 :=
  Readings.span Sweep.readAN paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorAO : Span 144 3328 3360 :=
  Readings.span Sweep.readAO paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorAP : Span 144 3360 3392 :=
  Readings.span Sweep.readAP paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorAQ : Span 144 3392 3424 :=
  Readings.span Sweep.readAQ paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorAR : Span 144 3424 3456 :=
  Readings.span Sweep.readAR paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorAS : Span 144 3456 3488 :=
  Readings.span Sweep.readAS paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorAT : Span 144 3488 3520 :=
  Readings.span Sweep.readAT paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorAU : Span 144 3520 3552 :=
  Readings.span Sweep.readAU paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorAV : Span 144 3552 3584 :=
  Readings.span Sweep.readAV paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorAW : Span 144 3584 3616 :=
  Readings.span Sweep.readAW paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorAX : Span 144 3616 3648 :=
  Readings.span Sweep.readAX paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorAY : Span 144 3648 3680 :=
  Readings.span Sweep.readAY paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorAZ : Span 144 3680 3712 :=
  Readings.span Sweep.readAZ paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorBA : Span 144 3712 3744 :=
  Readings.span Sweep.readBA paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorBB : Span 144 3744 3776 :=
  Readings.span Sweep.readBB paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorBC : Span 144 3776 3808 :=
  Readings.span Sweep.readBC paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorBD : Span 144 3808 3840 :=
  Readings.span Sweep.readBD paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorBE : Span 144 3840 3872 :=
  Readings.span Sweep.readBE paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorBF : Span 144 3872 3904 :=
  Readings.span Sweep.readBF paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorBG : Span 144 3904 3936 :=
  Readings.span Sweep.readBG paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorBH : Span 144 3936 3968 :=
  Readings.span Sweep.readBH paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorBI : Span 144 3968 4000 :=
  Readings.span Sweep.readBI paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorBJ : Span 144 4000 4032 :=
  Readings.span Sweep.readBJ paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorBK : Span 144 4032 4064 :=
  Readings.span Sweep.readBK paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorBL : Span 144 4064 4096 :=
  Readings.span Sweep.readBL paidL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem paidM : PaidTo 4 96 11 63
    [(61,12)] :=
  PaidTo.add 12 2 (PaidTo.start 4 96 11) (by decide) Audit.invoiceM

private theorem paidN : PaidTo 4 96 11 67
    [(64,13), (61,12)] :=
  PaidTo.add 13 3 paidM (by decide) Audit.invoiceN

private theorem paidO : PaidTo 4 96 11 71
    [(68,14), (64,13), (61,12)] :=
  PaidTo.add 14 3 paidN (by decide) Audit.invoiceO

private theorem paidP : PaidTo 4 96 11 76
    [(72,15), (68,14), (64,13), (61,12)] :=
  PaidTo.add 15 4 paidO (by decide) Audit.invoiceP

private theorem paidQ : PaidTo 4 96 11 81
    [(77,16), (72,15), (68,14), (64,13), (61,12)] :=
  PaidTo.add 16 4 paidP (by decide) Audit.invoiceQ

private theorem paidR : PaidTo 4 96 11 86
    [(82,17), (77,16), (72,15), (68,14), (64,13), (61,12)] :=
  PaidTo.add 17 4 paidQ (by decide) Audit.invoiceR

private theorem paidS : PaidTo 4 96 11 91
    [(87,18), (82,17), (77,16), (72,15), (68,14), (64,13), (61,12)] :=
  PaidTo.add 18 4 paidR (by decide) Audit.invoiceS

private theorem paidT : PaidTo 4 96 11 96
    [(92,19), (87,18), (82,17), (77,16), (72,15), (68,14), (64,13), (61,12)] :=
  PaidTo.add 19 4 paidS (by decide) Audit.invoiceT

private theorem paidU : PaidTo 4 96 11 101
    [(97,20), (92,19), (87,18), (82,17), (77,16), (72,15), (68,14), (64,13), (61,12)] :=
  PaidTo.add 20 4 paidT (by decide) Audit.invoiceU

private theorem paidV : PaidTo 4 96 11 104
    [(102,21), (97,20), (92,19), (87,18), (82,17), (77,16), (72,15), (68,14), (64,13), (61,12)] :=
  PaidTo.add 21 2 paidU (by decide) Audit.invoiceV

private theorem paidW : PaidTo 4 96 11 107
    [(105,22), (102,21), (97,20), (92,19), (87,18), (82,17), (77,16), (72,15), (68,14), (64,13), (61,12)] :=
  PaidTo.add 22 2 paidV (by decide) Audit.invoiceW

private theorem paidX : PaidTo 4 96 11 109
    [(108,23), (105,22), (102,21), (97,20), (92,19), (87,18), (82,17), (77,16), (72,15), (68,14), (64,13), (61,12)] :=
  PaidTo.add 23 1 paidW (by decide) Audit.invoiceX

private theorem paidY : PaidTo 4 96 11 112
    [(110,24), (108,23), (105,22), (102,21), (97,20), (92,19), (87,18), (82,17), (77,16), (72,15), (68,14), (64,13), (61,12)] :=
  PaidTo.add 24 2 paidX (by decide) Audit.invoiceY

private theorem paidZ : PaidTo 4 96 11 113
    [(113,25), (110,24), (108,23), (105,22), (102,21), (97,20), (92,19), (87,18), (82,17), (77,16), (72,15), (68,14), (64,13), (61,12)] :=
  PaidTo.add 25 0 paidY (by decide) Audit.invoiceZ

private theorem paidAA : PaidTo 4 96 11 136
    [(114,26), (113,25), (110,24), (108,23), (105,22), (102,21), (97,20), (92,19), (87,18), (82,17), (77,16), (72,15), (68,14), (64,13), (61,12)] :=
  PaidTo.add 26 22 paidZ (by decide) Audit.invoiceAA

private theorem paidAB : PaidTo 4 96 11 161
    [(137,27), (114,26), (113,25), (110,24), (108,23), (105,22), (102,21), (97,20), (92,19), (87,18), (82,17), (77,16), (72,15), (68,14), (64,13), (61,12)] :=
  PaidTo.add 27 24 paidAA (by decide) Audit.invoiceAB

private theorem paidAC : PaidTo 4 96 11 299
    [(162,28), (137,27), (114,26), (113,25), (110,24), (108,23), (105,22), (102,21), (97,20), (92,19), (87,18), (82,17), (77,16), (72,15), (68,14), (64,13), (61,12)] :=
  PaidTo.add 28 137 paidAB (by decide) Audit.invoiceAC

private theorem sectorBM : Span 299 1024 1040 :=
  Readings.span Sweep.readBM paidAC (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorBN : Span 299 1040 1056 :=
  Readings.span Sweep.readBN paidAC (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorBO : Span 299 1056 1072 :=
  Readings.span Sweep.readBO paidAC (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorBP : Span 299 1072 1088 :=
  Readings.span Sweep.readBP paidAC (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorBQ : Span 299 1088 1104 :=
  Readings.span Sweep.readBQ paidAC (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorBR : Span 299 1104 1120 :=
  Readings.span Sweep.readBR paidAC (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorBS : Span 299 1120 1136 :=
  Readings.span Sweep.readBS paidAC (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorBT : Span 299 1136 1152 :=
  Readings.span Sweep.readBT paidAC (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorBU : Span 299 1152 1168 :=
  Readings.span Sweep.readBU paidAC (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorBV : Span 299 1168 1184 :=
  Readings.span Sweep.readBV paidAC (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorBW : Span 299 1184 1200 :=
  Readings.span Sweep.readBW paidAC (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorBX : Span 299 1200 1216 :=
  Readings.span Sweep.readBX paidAC (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorBY : Span 299 1216 1232 :=
  Readings.span Sweep.readBY paidAC (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorBZ : Span 299 1232 1248 :=
  Readings.span Sweep.readBZ paidAC (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorCA : Span 299 1248 1264 :=
  Readings.span Sweep.readCA paidAC (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorCB : Span 299 1264 1280 :=
  Readings.span Sweep.readCB paidAC (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorCC : Span 299 1280 1296 :=
  Readings.span Sweep.readCC paidAC (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorCD : Span 299 1296 1312 :=
  Readings.span Sweep.readCD paidAC (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorCE : Span 299 1312 1328 :=
  Readings.span Sweep.readCE paidAC (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorCF : Span 299 1328 1344 :=
  Readings.span Sweep.readCF paidAC (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorCG : Span 299 1344 1360 :=
  Readings.span Sweep.readCG paidAC (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorCH : Span 299 1360 1376 :=
  Readings.span Sweep.readCH paidAC (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorCI : Span 299 1376 1392 :=
  Readings.span Sweep.readCI paidAC (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorCJ : Span 299 1392 1408 :=
  Readings.span Sweep.readCJ paidAC (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorCK : Span 299 1408 1424 :=
  Readings.span Sweep.readCK paidAC (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorCL : Span 299 1424 1440 :=
  Readings.span Sweep.readCL paidAC (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorCM : Span 299 1440 1456 :=
  Readings.span Sweep.readCM paidAC (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorCN : Span 299 1456 1472 :=
  Readings.span Sweep.readCN paidAC (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorCO : Span 299 1472 1488 :=
  Readings.span Sweep.readCO paidAC (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorCP : Span 299 1488 1504 :=
  Readings.span Sweep.readCP paidAC (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorCQ : Span 299 1504 1520 :=
  Readings.span Sweep.readCQ paidAC (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorCR : Span 299 1520 1536 :=
  Readings.span Sweep.readCR paidAC (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem paidAD : PaidTo 4 128 11 66
    [(61,29)] :=
  PaidTo.add 29 5 (PaidTo.start 4 128 11) (by decide) Audit.invoiceAD

private theorem paidAE : PaidTo 4 128 11 74
    [(67,30), (61,29)] :=
  PaidTo.add 30 7 paidAD (by decide) Audit.invoiceAE

private theorem paidAF : PaidTo 4 128 11 83
    [(75,31), (67,30), (61,29)] :=
  PaidTo.add 31 8 paidAE (by decide) Audit.invoiceAF

private theorem paidAG : PaidTo 4 128 11 92
    [(84,32), (75,31), (67,30), (61,29)] :=
  PaidTo.add 32 8 paidAF (by decide) Audit.invoiceAG

private theorem paidAH : PaidTo 4 128 11 101
    [(93,33), (84,32), (75,31), (67,30), (61,29)] :=
  PaidTo.add 33 8 paidAG (by decide) Audit.invoiceAH

private theorem paidAI : PaidTo 4 128 11 109
    [(102,34), (93,33), (84,32), (75,31), (67,30), (61,29)] :=
  PaidTo.add 34 7 paidAH (by decide) Audit.invoiceAI

private theorem paidAJ : PaidTo 4 128 11 147
    [(110,35), (102,34), (93,33), (84,32), (75,31), (67,30), (61,29)] :=
  PaidTo.add 35 37 paidAI (by decide) Audit.invoiceAJ

private theorem paidAK : PaidTo 4 128 11 161
    [(148,36), (110,35), (102,34), (93,33), (84,32), (75,31), (67,30), (61,29)] :=
  PaidTo.add 36 13 paidAJ (by decide) Audit.invoiceAK

private theorem paidAL : PaidTo 4 128 11 299
    [(162,37), (148,36), (110,35), (102,34), (93,33), (84,32), (75,31), (67,30), (61,29)] :=
  PaidTo.add 37 137 paidAK (by decide) Audit.invoiceAL

private theorem sectorCS : Span 299 1536 1552 :=
  Readings.span Sweep.readCS paidAL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorCT : Span 299 1552 1568 :=
  Readings.span Sweep.readCT paidAL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorCU : Span 299 1568 1584 :=
  Readings.span Sweep.readCU paidAL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorCV : Span 299 1584 1600 :=
  Readings.span Sweep.readCV paidAL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorCW : Span 299 1600 1616 :=
  Readings.span Sweep.readCW paidAL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorCX : Span 299 1616 1632 :=
  Readings.span Sweep.readCX paidAL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorCY : Span 299 1632 1648 :=
  Readings.span Sweep.readCY paidAL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorCZ : Span 299 1648 1664 :=
  Readings.span Sweep.readCZ paidAL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorDA : Span 299 1664 1680 :=
  Readings.span Sweep.readDA paidAL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorDB : Span 299 1680 1696 :=
  Readings.span Sweep.readDB paidAL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorDC : Span 299 1696 1712 :=
  Readings.span Sweep.readDC paidAL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorDD : Span 299 1712 1728 :=
  Readings.span Sweep.readDD paidAL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorDE : Span 299 1728 1744 :=
  Readings.span Sweep.readDE paidAL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorDF : Span 299 1744 1760 :=
  Readings.span Sweep.readDF paidAL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorDG : Span 299 1760 1776 :=
  Readings.span Sweep.readDG paidAL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorDH : Span 299 1776 1792 :=
  Readings.span Sweep.readDH paidAL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorDI : Span 299 1792 1808 :=
  Readings.span Sweep.readDI paidAL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorDJ : Span 299 1808 1824 :=
  Readings.span Sweep.readDJ paidAL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorDK : Span 299 1824 1840 :=
  Readings.span Sweep.readDK paidAL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorDL : Span 299 1840 1856 :=
  Readings.span Sweep.readDL paidAL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorDM : Span 299 1856 1872 :=
  Readings.span Sweep.readDM paidAL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorDN : Span 299 1872 1888 :=
  Readings.span Sweep.readDN paidAL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorDO : Span 299 1888 1904 :=
  Readings.span Sweep.readDO paidAL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorDP : Span 299 1904 1920 :=
  Readings.span Sweep.readDP paidAL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorDQ : Span 299 1920 1936 :=
  Readings.span Sweep.readDQ paidAL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorDR : Span 299 1936 1952 :=
  Readings.span Sweep.readDR paidAL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorDS : Span 299 1952 1968 :=
  Readings.span Sweep.readDS paidAL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorDT : Span 299 1968 1984 :=
  Readings.span Sweep.readDT paidAL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorDU : Span 299 1984 2000 :=
  Readings.span Sweep.readDU paidAL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorDV : Span 299 2000 2016 :=
  Readings.span Sweep.readDV paidAL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorDW : Span 299 2016 2032 :=
  Readings.span Sweep.readDW paidAL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorDX : Span 299 2032 2048 :=
  Readings.span Sweep.readDX paidAL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem paidAM : PaidTo 5 80 12 64
    [(61,38)] :=
  PaidTo.add 38 3 (PaidTo.start 5 80 12) (by decide) Audit.invoiceAM

private theorem paidAN : PaidTo 5 80 12 69
    [(65,39), (61,38)] :=
  PaidTo.add 39 4 paidAM (by decide) Audit.invoiceAN

private theorem paidAO : PaidTo 5 80 12 74
    [(70,40), (65,39), (61,38)] :=
  PaidTo.add 40 4 paidAN (by decide) Audit.invoiceAO

private theorem paidAP : PaidTo 5 80 12 80
    [(75,41), (70,40), (65,39), (61,38)] :=
  PaidTo.add 41 5 paidAO (by decide) Audit.invoiceAP

private theorem paidAQ : PaidTo 5 80 12 86
    [(81,42), (75,41), (70,40), (65,39), (61,38)] :=
  PaidTo.add 42 5 paidAP (by decide) Audit.invoiceAQ

private theorem paidAR : PaidTo 5 80 12 92
    [(87,43), (81,42), (75,41), (70,40), (65,39), (61,38)] :=
  PaidTo.add 43 5 paidAQ (by decide) Audit.invoiceAR

private theorem paidAS : PaidTo 5 80 12 97
    [(93,44), (87,43), (81,42), (75,41), (70,40), (65,39), (61,38)] :=
  PaidTo.add 44 4 paidAR (by decide) Audit.invoiceAS

private theorem paidAT : PaidTo 5 80 12 101
    [(98,45), (93,44), (87,43), (81,42), (75,41), (70,40), (65,39), (61,38)] :=
  PaidTo.add 45 3 paidAS (by decide) Audit.invoiceAT

private theorem paidAU : PaidTo 5 80 12 105
    [(102,46), (98,45), (93,44), (87,43), (81,42), (75,41), (70,40), (65,39), (61,38)] :=
  PaidTo.add 46 3 paidAT (by decide) Audit.invoiceAU

private theorem paidAV : PaidTo 5 80 12 108
    [(106,47), (102,46), (98,45), (93,44), (87,43), (81,42), (75,41), (70,40), (65,39), (61,38)] :=
  PaidTo.add 47 2 paidAU (by decide) Audit.invoiceAV

private theorem paidAW : PaidTo 5 80 12 110
    [(109,48), (106,47), (102,46), (98,45), (93,44), (87,43), (81,42), (75,41), (70,40), (65,39), (61,38)] :=
  PaidTo.add 48 1 paidAV (by decide) Audit.invoiceAW

private theorem paidAX : PaidTo 5 80 12 111
    [(111,49), (109,48), (106,47), (102,46), (98,45), (93,44), (87,43), (81,42), (75,41), (70,40), (65,39), (61,38)] :=
  PaidTo.add 49 0 paidAW (by decide) Audit.invoiceAX

private theorem paidAY : PaidTo 5 80 12 112
    [(112,50), (111,49), (109,48), (106,47), (102,46), (98,45), (93,44), (87,43), (81,42), (75,41), (70,40), (65,39), (61,38)] :=
  PaidTo.add 50 0 paidAX (by decide) Audit.invoiceAY

private theorem paidAZ : PaidTo 5 80 12 135
    [(113,51), (112,50), (111,49), (109,48), (106,47), (102,46), (98,45), (93,44), (87,43), (81,42), (75,41), (70,40), (65,39), (61,38)] :=
  PaidTo.add 51 22 paidAY (by decide) Audit.invoiceAZ

private theorem paidBA : PaidTo 5 80 12 161
    [(136,52), (113,51), (112,50), (111,49), (109,48), (106,47), (102,46), (98,45), (93,44), (87,43), (81,42), (75,41), (70,40), (65,39), (61,38)] :=
  PaidTo.add 52 25 paidAZ (by decide) Audit.invoiceBA

private theorem paidBB : PaidTo 5 80 12 299
    [(162,53), (136,52), (113,51), (112,50), (111,49), (109,48), (106,47), (102,46), (98,45), (93,44), (87,43), (81,42), (75,41), (70,40), (65,39), (61,38)] :=
  PaidTo.add 53 137 paidBA (by decide) Audit.invoiceBB

private theorem sectorDY : Span 299 512 520 :=
  Readings.span Sweep.readDY paidBB (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorDZ : Span 299 520 528 :=
  Readings.span Sweep.readDZ paidBB (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorEA : Span 299 528 536 :=
  Readings.span Sweep.readEA paidBB (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorEB : Span 299 536 544 :=
  Readings.span Sweep.readEB paidBB (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorEC : Span 299 544 552 :=
  Readings.span Sweep.readEC paidBB (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorED : Span 299 552 560 :=
  Readings.span Sweep.readED paidBB (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorEE : Span 299 560 568 :=
  Readings.span Sweep.readEE paidBB (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorEF : Span 299 568 576 :=
  Readings.span Sweep.readEF paidBB (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorEG : Span 299 576 584 :=
  Readings.span Sweep.readEG paidBB (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorEH : Span 299 584 592 :=
  Readings.span Sweep.readEH paidBB (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorEI : Span 299 592 600 :=
  Readings.span Sweep.readEI paidBB (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorEJ : Span 299 600 608 :=
  Readings.span Sweep.readEJ paidBB (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorEK : Span 299 608 616 :=
  Readings.span Sweep.readEK paidBB (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorEL : Span 299 616 624 :=
  Readings.span Sweep.readEL paidBB (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorEM : Span 299 624 632 :=
  Readings.span Sweep.readEM paidBB (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorEN : Span 299 632 640 :=
  Readings.span Sweep.readEN paidBB (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem paidBC : PaidTo 5 96 12 65
    [(61,54)] :=
  PaidTo.add 54 4 (PaidTo.start 5 96 12) (by decide) Audit.invoiceBC

private theorem paidBD : PaidTo 5 96 12 71
    [(66,55), (61,54)] :=
  PaidTo.add 55 5 paidBC (by decide) Audit.invoiceBD

private theorem paidBE : PaidTo 5 96 12 77
    [(72,56), (66,55), (61,54)] :=
  PaidTo.add 56 5 paidBD (by decide) Audit.invoiceBE

private theorem paidBF : PaidTo 5 96 12 84
    [(78,57), (72,56), (66,55), (61,54)] :=
  PaidTo.add 57 6 paidBE (by decide) Audit.invoiceBF

private theorem paidBG : PaidTo 5 96 12 90
    [(85,58), (78,57), (72,56), (66,55), (61,54)] :=
  PaidTo.add 58 5 paidBF (by decide) Audit.invoiceBG

private theorem paidBH : PaidTo 5 96 12 96
    [(91,59), (85,58), (78,57), (72,56), (66,55), (61,54)] :=
  PaidTo.add 59 5 paidBG (by decide) Audit.invoiceBH

private theorem paidBI : PaidTo 5 96 12 101
    [(97,60), (91,59), (85,58), (78,57), (72,56), (66,55), (61,54)] :=
  PaidTo.add 60 4 paidBH (by decide) Audit.invoiceBI

private theorem paidBJ : PaidTo 5 96 12 106
    [(102,61), (97,60), (91,59), (85,58), (78,57), (72,56), (66,55), (61,54)] :=
  PaidTo.add 61 4 paidBI (by decide) Audit.invoiceBJ

private theorem paidBK : PaidTo 5 96 12 110
    [(107,62), (102,61), (97,60), (91,59), (85,58), (78,57), (72,56), (66,55), (61,54)] :=
  PaidTo.add 62 3 paidBJ (by decide) Audit.invoiceBK

private theorem paidBL : PaidTo 5 96 12 135
    [(111,63), (107,62), (102,61), (97,60), (91,59), (85,58), (78,57), (72,56), (66,55), (61,54)] :=
  PaidTo.add 63 24 paidBK (by decide) Audit.invoiceBL

private theorem paidBM : PaidTo 5 96 12 161
    [(136,64), (111,63), (107,62), (102,61), (97,60), (91,59), (85,58), (78,57), (72,56), (66,55), (61,54)] :=
  PaidTo.add 64 25 paidBL (by decide) Audit.invoiceBM

private theorem paidBN : PaidTo 5 96 12 299
    [(162,65), (136,64), (111,63), (107,62), (102,61), (97,60), (91,59), (85,58), (78,57), (72,56), (66,55), (61,54)] :=
  PaidTo.add 65 137 paidBM (by decide) Audit.invoiceBN

private theorem sectorEO : Span 299 640 648 :=
  Readings.span Sweep.readEO paidBN (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorEP : Span 299 648 656 :=
  Readings.span Sweep.readEP paidBN (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorEQ : Span 299 656 664 :=
  Readings.span Sweep.readEQ paidBN (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorER : Span 299 664 672 :=
  Readings.span Sweep.readER paidBN (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorES : Span 299 672 680 :=
  Readings.span Sweep.readES paidBN (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorET : Span 299 680 688 :=
  Readings.span Sweep.readET paidBN (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorEU : Span 299 688 696 :=
  Readings.span Sweep.readEU paidBN (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorEV : Span 299 696 704 :=
  Readings.span Sweep.readEV paidBN (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorEW : Span 299 704 712 :=
  Readings.span Sweep.readEW paidBN (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorEX : Span 299 712 720 :=
  Readings.span Sweep.readEX paidBN (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorEY : Span 299 720 728 :=
  Readings.span Sweep.readEY paidBN (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorEZ : Span 299 728 736 :=
  Readings.span Sweep.readEZ paidBN (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorFA : Span 299 736 744 :=
  Readings.span Sweep.readFA paidBN (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorFB : Span 299 744 752 :=
  Readings.span Sweep.readFB paidBN (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorFC : Span 299 752 760 :=
  Readings.span Sweep.readFC paidBN (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorFD : Span 299 760 768 :=
  Readings.span Sweep.readFD paidBN (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem paidBO : PaidTo 5 112 12 65
    [(61,66)] :=
  PaidTo.add 66 4 (PaidTo.start 5 112 12) (by decide) Audit.invoiceBO

private theorem paidBP : PaidTo 5 112 12 71
    [(66,67), (61,66)] :=
  PaidTo.add 67 5 paidBO (by decide) Audit.invoiceBP

private theorem paidBQ : PaidTo 5 112 12 78
    [(72,68), (66,67), (61,66)] :=
  PaidTo.add 68 6 paidBP (by decide) Audit.invoiceBQ

private theorem paidBR : PaidTo 5 112 12 85
    [(79,69), (72,68), (66,67), (61,66)] :=
  PaidTo.add 69 6 paidBQ (by decide) Audit.invoiceBR

private theorem paidBS : PaidTo 5 112 12 92
    [(86,70), (79,69), (72,68), (66,67), (61,66)] :=
  PaidTo.add 70 6 paidBR (by decide) Audit.invoiceBS

private theorem paidBT : PaidTo 5 112 12 99
    [(93,71), (86,70), (79,69), (72,68), (66,67), (61,66)] :=
  PaidTo.add 71 6 paidBS (by decide) Audit.invoiceBT

private theorem paidBU : PaidTo 5 112 12 106
    [(100,72), (93,71), (86,70), (79,69), (72,68), (66,67), (61,66)] :=
  PaidTo.add 72 6 paidBT (by decide) Audit.invoiceBU

private theorem paidBV : PaidTo 5 112 12 111
    [(107,73), (100,72), (93,71), (86,70), (79,69), (72,68), (66,67), (61,66)] :=
  PaidTo.add 73 4 paidBU (by decide) Audit.invoiceBV

private theorem paidBW : PaidTo 5 112 12 154
    [(112,74), (107,73), (100,72), (93,71), (86,70), (79,69), (72,68), (66,67), (61,66)] :=
  PaidTo.add 74 42 paidBV (by decide) Audit.invoiceBW

private theorem paidBX : PaidTo 5 112 12 161
    [(155,75), (112,74), (107,73), (100,72), (93,71), (86,70), (79,69), (72,68), (66,67), (61,66)] :=
  PaidTo.add 75 6 paidBW (by decide) Audit.invoiceBX

private theorem paidBY : PaidTo 5 112 12 299
    [(162,76), (155,75), (112,74), (107,73), (100,72), (93,71), (86,70), (79,69), (72,68), (66,67), (61,66)] :=
  PaidTo.add 76 137 paidBX (by decide) Audit.invoiceBY

private theorem sectorFE : Span 299 768 776 :=
  Readings.span Sweep.readFE paidBY (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorFF : Span 299 776 784 :=
  Readings.span Sweep.readFF paidBY (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorFG : Span 299 784 792 :=
  Readings.span Sweep.readFG paidBY (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorFH : Span 299 792 800 :=
  Readings.span Sweep.readFH paidBY (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorFI : Span 299 800 808 :=
  Readings.span Sweep.readFI paidBY (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorFJ : Span 299 808 816 :=
  Readings.span Sweep.readFJ paidBY (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorFK : Span 299 816 824 :=
  Readings.span Sweep.readFK paidBY (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorFL : Span 299 824 832 :=
  Readings.span Sweep.readFL paidBY (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorFM : Span 299 832 840 :=
  Readings.span Sweep.readFM paidBY (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorFN : Span 299 840 848 :=
  Readings.span Sweep.readFN paidBY (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorFO : Span 299 848 856 :=
  Readings.span Sweep.readFO paidBY (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorFP : Span 299 856 864 :=
  Readings.span Sweep.readFP paidBY (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorFQ : Span 299 864 872 :=
  Readings.span Sweep.readFQ paidBY (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorFR : Span 299 872 880 :=
  Readings.span Sweep.readFR paidBY (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorFS : Span 299 880 888 :=
  Readings.span Sweep.readFS paidBY (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorFT : Span 299 888 896 :=
  Readings.span Sweep.readFT paidBY (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem paidBZ : PaidTo 5 128 12 66
    [(61,77)] :=
  PaidTo.add 77 5 (PaidTo.start 5 128 12) (by decide) Audit.invoiceBZ

private theorem paidCA : PaidTo 5 128 12 73
    [(67,78), (61,77)] :=
  PaidTo.add 78 6 paidBZ (by decide) Audit.invoiceCA

private theorem paidCB : PaidTo 5 128 12 81
    [(74,79), (67,78), (61,77)] :=
  PaidTo.add 79 7 paidCA (by decide) Audit.invoiceCB

private theorem paidCC : PaidTo 5 128 12 89
    [(82,80), (74,79), (67,78), (61,77)] :=
  PaidTo.add 80 7 paidCB (by decide) Audit.invoiceCC

private theorem paidCD : PaidTo 5 128 12 97
    [(90,81), (82,80), (74,79), (67,78), (61,77)] :=
  PaidTo.add 81 7 paidCC (by decide) Audit.invoiceCD

private theorem paidCE : PaidTo 5 128 12 105
    [(98,82), (90,81), (82,80), (74,79), (67,78), (61,77)] :=
  PaidTo.add 82 7 paidCD (by decide) Audit.invoiceCE

private theorem paidCF : PaidTo 5 128 12 111
    [(106,83), (98,82), (90,81), (82,80), (74,79), (67,78), (61,77)] :=
  PaidTo.add 83 5 paidCE (by decide) Audit.invoiceCF

private theorem paidCG : PaidTo 5 128 12 161
    [(112,84), (106,83), (98,82), (90,81), (82,80), (74,79), (67,78), (61,77)] :=
  PaidTo.add 84 49 paidCF (by decide) Audit.invoiceCG

private theorem paidCH : PaidTo 5 128 12 299
    [(162,85), (112,84), (106,83), (98,82), (90,81), (82,80), (74,79), (67,78), (61,77)] :=
  PaidTo.add 85 137 paidCG (by decide) Audit.invoiceCH

private theorem sectorFU : Span 299 896 904 :=
  Readings.span Sweep.readFU paidCH (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorFV : Span 299 904 912 :=
  Readings.span Sweep.readFV paidCH (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorFW : Span 299 912 920 :=
  Readings.span Sweep.readFW paidCH (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorFX : Span 299 920 928 :=
  Readings.span Sweep.readFX paidCH (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorFY : Span 299 928 936 :=
  Readings.span Sweep.readFY paidCH (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorFZ : Span 299 936 944 :=
  Readings.span Sweep.readFZ paidCH (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorGA : Span 299 944 952 :=
  Readings.span Sweep.readGA paidCH (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorGB : Span 299 952 960 :=
  Readings.span Sweep.readGB paidCH (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorGC : Span 299 960 968 :=
  Readings.span Sweep.readGC paidCH (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorGD : Span 299 968 976 :=
  Readings.span Sweep.readGD paidCH (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorGE : Span 299 976 984 :=
  Readings.span Sweep.readGE paidCH (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorGF : Span 299 984 992 :=
  Readings.span Sweep.readGF paidCH (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorGG : Span 299 992 1000 :=
  Readings.span Sweep.readGG paidCH (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorGH : Span 299 1000 1008 :=
  Readings.span Sweep.readGH paidCH (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorGI : Span 299 1008 1016 :=
  Readings.span Sweep.readGI paidCH (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorGJ : Span 299 1016 1024 :=
  Readings.span Sweep.readGJ paidCH (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem paidCI : PaidTo 6 80 13 65
    [(61,86)] :=
  PaidTo.add 86 4 (PaidTo.start 6 80 13) (by decide) Audit.invoiceCI

private theorem paidCJ : PaidTo 6 80 13 71
    [(66,87), (61,86)] :=
  PaidTo.add 87 5 paidCI (by decide) Audit.invoiceCJ

private theorem paidCK : PaidTo 6 80 13 77
    [(72,88), (66,87), (61,86)] :=
  PaidTo.add 88 5 paidCJ (by decide) Audit.invoiceCK

private theorem paidCL : PaidTo 6 80 13 83
    [(78,89), (72,88), (66,87), (61,86)] :=
  PaidTo.add 89 5 paidCK (by decide) Audit.invoiceCL

private theorem paidCM : PaidTo 6 80 13 89
    [(84,90), (78,89), (72,88), (66,87), (61,86)] :=
  PaidTo.add 90 5 paidCL (by decide) Audit.invoiceCM

private theorem paidCN : PaidTo 6 80 13 94
    [(90,91), (84,90), (78,89), (72,88), (66,87), (61,86)] :=
  PaidTo.add 91 4 paidCM (by decide) Audit.invoiceCN

private theorem paidCO : PaidTo 6 80 13 99
    [(95,92), (90,91), (84,90), (78,89), (72,88), (66,87), (61,86)] :=
  PaidTo.add 92 4 paidCN (by decide) Audit.invoiceCO

private theorem paidCP : PaidTo 6 80 13 103
    [(100,93), (95,92), (90,91), (84,90), (78,89), (72,88), (66,87), (61,86)] :=
  PaidTo.add 93 3 paidCO (by decide) Audit.invoiceCP

private theorem paidCQ : PaidTo 6 80 13 106
    [(104,94), (100,93), (95,92), (90,91), (84,90), (78,89), (72,88), (66,87), (61,86)] :=
  PaidTo.add 94 2 paidCP (by decide) Audit.invoiceCQ

private theorem paidCR : PaidTo 6 80 13 108
    [(107,95), (104,94), (100,93), (95,92), (90,91), (84,90), (78,89), (72,88), (66,87), (61,86)] :=
  PaidTo.add 95 1 paidCQ (by decide) Audit.invoiceCR

private theorem paidCS : PaidTo 6 80 13 110
    [(109,96), (107,95), (104,94), (100,93), (95,92), (90,91), (84,90), (78,89), (72,88), (66,87), (61,86)] :=
  PaidTo.add 96 1 paidCR (by decide) Audit.invoiceCS

private theorem paidCT : PaidTo 6 80 13 111
    [(111,97), (109,96), (107,95), (104,94), (100,93), (95,92), (90,91), (84,90), (78,89), (72,88), (66,87), (61,86)] :=
  PaidTo.add 97 0 paidCS (by decide) Audit.invoiceCT

private theorem paidCU : PaidTo 6 80 13 134
    [(112,98), (111,97), (109,96), (107,95), (104,94), (100,93), (95,92), (90,91), (84,90), (78,89), (72,88), (66,87), (61,86)] :=
  PaidTo.add 98 22 paidCT (by decide) Audit.invoiceCU

private theorem paidCV : PaidTo 6 80 13 161
    [(135,99), (112,98), (111,97), (109,96), (107,95), (104,94), (100,93), (95,92), (90,91), (84,90), (78,89), (72,88), (66,87), (61,86)] :=
  PaidTo.add 99 26 paidCU (by decide) Audit.invoiceCV

private theorem paidCW : PaidTo 6 80 13 299
    [(162,100), (135,99), (112,98), (111,97), (109,96), (107,95), (104,94), (100,93), (95,92), (90,91), (84,90), (78,89), (72,88), (66,87), (61,86)] :=
  PaidTo.add 100 137 paidCV (by decide) Audit.invoiceCW

private theorem sectorGK : Span 299 256 260 :=
  Readings.span Sweep.readGK paidCW (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorGL : Span 299 260 264 :=
  Readings.span Sweep.readGL paidCW (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorGM : Span 299 264 268 :=
  Readings.span Sweep.readGM paidCW (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorGN : Span 299 268 272 :=
  Readings.span Sweep.readGN paidCW (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorGO : Span 299 272 276 :=
  Readings.span Sweep.readGO paidCW (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorGP : Span 299 276 280 :=
  Readings.span Sweep.readGP paidCW (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorGQ : Span 299 280 284 :=
  Readings.span Sweep.readGQ paidCW (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorGR : Span 299 284 288 :=
  Readings.span Sweep.readGR paidCW (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorGS : Span 299 288 292 :=
  Readings.span Sweep.readGS paidCW (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorGT : Span 299 292 296 :=
  Readings.span Sweep.readGT paidCW (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorGU : Span 299 296 300 :=
  Readings.span Sweep.readGU paidCW (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorGV : Span 299 300 304 :=
  Readings.span Sweep.readGV paidCW (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorGW : Span 299 304 308 :=
  Readings.span Sweep.readGW paidCW (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorGX : Span 299 308 312 :=
  Readings.span Sweep.readGX paidCW (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorGY : Span 299 312 316 :=
  Readings.span Sweep.readGY paidCW (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorGZ : Span 299 316 320 :=
  Readings.span Sweep.readGZ paidCW (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem paidCX : PaidTo 6 96 13 65
    [(61,101)] :=
  PaidTo.add 101 4 (PaidTo.start 6 96 13) (by decide) Audit.invoiceCX

private theorem paidCY : PaidTo 6 96 13 71
    [(66,102), (61,101)] :=
  PaidTo.add 102 5 paidCX (by decide) Audit.invoiceCY

private theorem paidCZ : PaidTo 6 96 13 77
    [(72,103), (66,102), (61,101)] :=
  PaidTo.add 103 5 paidCY (by decide) Audit.invoiceCZ

private theorem paidDA : PaidTo 6 96 13 83
    [(78,104), (72,103), (66,102), (61,101)] :=
  PaidTo.add 104 5 paidCZ (by decide) Audit.invoiceDA

private theorem paidDB : PaidTo 6 96 13 89
    [(84,105), (78,104), (72,103), (66,102), (61,101)] :=
  PaidTo.add 105 5 paidDA (by decide) Audit.invoiceDB

private theorem paidDC : PaidTo 6 96 13 95
    [(90,106), (84,105), (78,104), (72,103), (66,102), (61,101)] :=
  PaidTo.add 106 5 paidDB (by decide) Audit.invoiceDC

private theorem paidDD : PaidTo 6 96 13 100
    [(96,107), (90,106), (84,105), (78,104), (72,103), (66,102), (61,101)] :=
  PaidTo.add 107 4 paidDC (by decide) Audit.invoiceDD

private theorem paidDE : PaidTo 6 96 13 105
    [(101,108), (96,107), (90,106), (84,105), (78,104), (72,103), (66,102), (61,101)] :=
  PaidTo.add 108 4 paidDD (by decide) Audit.invoiceDE

private theorem paidDF : PaidTo 6 96 13 108
    [(106,109), (101,108), (96,107), (90,106), (84,105), (78,104), (72,103), (66,102), (61,101)] :=
  PaidTo.add 109 2 paidDE (by decide) Audit.invoiceDF

private theorem paidDG : PaidTo 6 96 13 110
    [(109,110), (106,109), (101,108), (96,107), (90,106), (84,105), (78,104), (72,103), (66,102), (61,101)] :=
  PaidTo.add 110 1 paidDF (by decide) Audit.invoiceDG

private theorem paidDH : PaidTo 6 96 13 134
    [(111,111), (109,110), (106,109), (101,108), (96,107), (90,106), (84,105), (78,104), (72,103), (66,102), (61,101)] :=
  PaidTo.add 111 23 paidDG (by decide) Audit.invoiceDH

private theorem paidDI : PaidTo 6 96 13 161
    [(135,112), (111,111), (109,110), (106,109), (101,108), (96,107), (90,106), (84,105), (78,104), (72,103), (66,102), (61,101)] :=
  PaidTo.add 112 26 paidDH (by decide) Audit.invoiceDI

private theorem paidDJ : PaidTo 6 96 13 299
    [(162,113), (135,112), (111,111), (109,110), (106,109), (101,108), (96,107), (90,106), (84,105), (78,104), (72,103), (66,102), (61,101)] :=
  PaidTo.add 113 137 paidDI (by decide) Audit.invoiceDJ

private theorem sectorHA : Span 299 320 324 :=
  Readings.span Sweep.readHA paidDJ (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorHB : Span 299 324 328 :=
  Readings.span Sweep.readHB paidDJ (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorHC : Span 299 328 332 :=
  Readings.span Sweep.readHC paidDJ (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorHD : Span 299 332 336 :=
  Readings.span Sweep.readHD paidDJ (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorHE : Span 299 336 340 :=
  Readings.span Sweep.readHE paidDJ (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorHF : Span 299 340 344 :=
  Readings.span Sweep.readHF paidDJ (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorHG : Span 299 344 348 :=
  Readings.span Sweep.readHG paidDJ (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorHH : Span 299 348 352 :=
  Readings.span Sweep.readHH paidDJ (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorHI : Span 299 352 356 :=
  Readings.span Sweep.readHI paidDJ (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorHJ : Span 299 356 360 :=
  Readings.span Sweep.readHJ paidDJ (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorHK : Span 299 360 364 :=
  Readings.span Sweep.readHK paidDJ (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorHL : Span 299 364 368 :=
  Readings.span Sweep.readHL paidDJ (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorHM : Span 299 368 372 :=
  Readings.span Sweep.readHM paidDJ (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorHN : Span 299 372 376 :=
  Readings.span Sweep.readHN paidDJ (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorHO : Span 299 376 380 :=
  Readings.span Sweep.readHO paidDJ (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorHP : Span 299 380 384 :=
  Readings.span Sweep.readHP paidDJ (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem paidDK : PaidTo 6 112 13 65
    [(61,114)] :=
  PaidTo.add 114 4 (PaidTo.start 6 112 13) (by decide) Audit.invoiceDK

private theorem paidDL : PaidTo 6 112 13 71
    [(66,115), (61,114)] :=
  PaidTo.add 115 5 paidDK (by decide) Audit.invoiceDL

private theorem paidDM : PaidTo 6 112 13 77
    [(72,116), (66,115), (61,114)] :=
  PaidTo.add 116 5 paidDL (by decide) Audit.invoiceDM

private theorem paidDN : PaidTo 6 112 13 84
    [(78,117), (72,116), (66,115), (61,114)] :=
  PaidTo.add 117 6 paidDM (by decide) Audit.invoiceDN

private theorem paidDO : PaidTo 6 112 13 91
    [(85,118), (78,117), (72,116), (66,115), (61,114)] :=
  PaidTo.add 118 6 paidDN (by decide) Audit.invoiceDO

private theorem paidDP : PaidTo 6 112 13 96
    [(92,119), (85,118), (78,117), (72,116), (66,115), (61,114)] :=
  PaidTo.add 119 4 paidDO (by decide) Audit.invoiceDP

private theorem paidDQ : PaidTo 6 112 13 102
    [(97,120), (92,119), (85,118), (78,117), (72,116), (66,115), (61,114)] :=
  PaidTo.add 120 5 paidDP (by decide) Audit.invoiceDQ

private theorem paidDR : PaidTo 6 112 13 107
    [(103,121), (97,120), (92,119), (85,118), (78,117), (72,116), (66,115), (61,114)] :=
  PaidTo.add 121 4 paidDQ (by decide) Audit.invoiceDR

private theorem paidDS : PaidTo 6 112 13 110
    [(108,122), (103,121), (97,120), (92,119), (85,118), (78,117), (72,116), (66,115), (61,114)] :=
  PaidTo.add 122 2 paidDR (by decide) Audit.invoiceDS

private theorem paidDT : PaidTo 6 112 13 145
    [(111,123), (108,122), (103,121), (97,120), (92,119), (85,118), (78,117), (72,116), (66,115), (61,114)] :=
  PaidTo.add 123 34 paidDS (by decide) Audit.invoiceDT

private theorem paidDU : PaidTo 6 112 13 161
    [(146,124), (111,123), (108,122), (103,121), (97,120), (92,119), (85,118), (78,117), (72,116), (66,115), (61,114)] :=
  PaidTo.add 124 15 paidDT (by decide) Audit.invoiceDU

private theorem paidDV : PaidTo 6 112 13 299
    [(162,125), (146,124), (111,123), (108,122), (103,121), (97,120), (92,119), (85,118), (78,117), (72,116), (66,115), (61,114)] :=
  PaidTo.add 125 137 paidDU (by decide) Audit.invoiceDV

private theorem sectorHQ : Span 299 384 388 :=
  Readings.span Sweep.readHQ paidDV (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorHR : Span 299 388 392 :=
  Readings.span Sweep.readHR paidDV (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorHS : Span 299 392 396 :=
  Readings.span Sweep.readHS paidDV (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorHT : Span 299 396 400 :=
  Readings.span Sweep.readHT paidDV (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorHU : Span 299 400 404 :=
  Readings.span Sweep.readHU paidDV (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorHV : Span 299 404 408 :=
  Readings.span Sweep.readHV paidDV (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorHW : Span 299 408 412 :=
  Readings.span Sweep.readHW paidDV (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorHX : Span 299 412 416 :=
  Readings.span Sweep.readHX paidDV (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorHY : Span 299 416 420 :=
  Readings.span Sweep.readHY paidDV (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorHZ : Span 299 420 424 :=
  Readings.span Sweep.readHZ paidDV (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorIA : Span 299 424 428 :=
  Readings.span Sweep.readIA paidDV (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorIB : Span 299 428 432 :=
  Readings.span Sweep.readIB paidDV (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorIC : Span 299 432 436 :=
  Readings.span Sweep.readIC paidDV (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorID : Span 299 436 440 :=
  Readings.span Sweep.readID paidDV (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorIE : Span 299 440 444 :=
  Readings.span Sweep.readIE paidDV (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorIF : Span 299 444 448 :=
  Readings.span Sweep.readIF paidDV (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem paidDW : PaidTo 6 128 13 65
    [(61,126)] :=
  PaidTo.add 126 4 (PaidTo.start 6 128 13) (by decide) Audit.invoiceDW

private theorem paidDX : PaidTo 6 128 13 71
    [(66,127), (61,126)] :=
  PaidTo.add 127 5 paidDW (by decide) Audit.invoiceDX

private theorem paidDY : PaidTo 6 128 13 78
    [(72,128), (66,127), (61,126)] :=
  PaidTo.add 128 6 paidDX (by decide) Audit.invoiceDY

private theorem paidDZ : PaidTo 6 128 13 85
    [(79,129), (72,128), (66,127), (61,126)] :=
  PaidTo.add 129 6 paidDY (by decide) Audit.invoiceDZ

private theorem paidEA : PaidTo 6 128 13 92
    [(86,130), (79,129), (72,128), (66,127), (61,126)] :=
  PaidTo.add 130 6 paidDZ (by decide) Audit.invoiceEA

private theorem paidEB : PaidTo 6 128 13 99
    [(93,131), (86,130), (79,129), (72,128), (66,127), (61,126)] :=
  PaidTo.add 131 6 paidEA (by decide) Audit.invoiceEB

private theorem paidEC : PaidTo 6 128 13 105
    [(100,132), (93,131), (86,130), (79,129), (72,128), (66,127), (61,126)] :=
  PaidTo.add 132 5 paidEB (by decide) Audit.invoiceEC

private theorem paidED : PaidTo 6 128 13 110
    [(106,133), (100,132), (93,131), (86,130), (79,129), (72,128), (66,127), (61,126)] :=
  PaidTo.add 133 4 paidEC (by decide) Audit.invoiceED

private theorem paidEE : PaidTo 6 128 13 148
    [(111,134), (106,133), (100,132), (93,131), (86,130), (79,129), (72,128), (66,127), (61,126)] :=
  PaidTo.add 134 37 paidED (by decide) Audit.invoiceEE

private theorem paidEF : PaidTo 6 128 13 161
    [(149,135), (111,134), (106,133), (100,132), (93,131), (86,130), (79,129), (72,128), (66,127), (61,126)] :=
  PaidTo.add 135 12 paidEE (by decide) Audit.invoiceEF

private theorem paidEG : PaidTo 6 128 13 299
    [(162,136), (149,135), (111,134), (106,133), (100,132), (93,131), (86,130), (79,129), (72,128), (66,127), (61,126)] :=
  PaidTo.add 136 137 paidEF (by decide) Audit.invoiceEG

private theorem sectorIG : Span 299 448 452 :=
  Readings.span Sweep.readIG paidEG (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorIH : Span 299 452 456 :=
  Readings.span Sweep.readIH paidEG (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorII : Span 299 456 460 :=
  Readings.span Sweep.readII paidEG (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorIJ : Span 299 460 464 :=
  Readings.span Sweep.readIJ paidEG (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorIK : Span 299 464 468 :=
  Readings.span Sweep.readIK paidEG (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorIL : Span 299 468 472 :=
  Readings.span Sweep.readIL paidEG (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorIM : Span 299 472 476 :=
  Readings.span Sweep.readIM paidEG (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorIN : Span 299 476 480 :=
  Readings.span Sweep.readIN paidEG (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorIO : Span 299 480 484 :=
  Readings.span Sweep.readIO paidEG (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorIP : Span 299 484 488 :=
  Readings.span Sweep.readIP paidEG (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorIQ : Span 299 488 492 :=
  Readings.span Sweep.readIQ paidEG (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorIR : Span 299 492 496 :=
  Readings.span Sweep.readIR paidEG (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorIS : Span 299 496 500 :=
  Readings.span Sweep.readIS paidEG (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorIT : Span 299 500 504 :=
  Readings.span Sweep.readIT paidEG (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorIU : Span 299 504 508 :=
  Readings.span Sweep.readIU paidEG (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorIV : Span 299 508 512 :=
  Readings.span Sweep.readIV paidEG (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem paidEH : PaidTo 7 48 13 66
    [(61,137)] :=
  PaidTo.add 137 5 (PaidTo.start 7 48 13) (by decide) Audit.invoiceEH

private theorem paidEI : PaidTo 7 48 13 72
    [(67,138), (61,137)] :=
  PaidTo.add 138 5 paidEH (by decide) Audit.invoiceEI

private theorem paidEJ : PaidTo 7 48 13 78
    [(73,139), (67,138), (61,137)] :=
  PaidTo.add 139 5 paidEI (by decide) Audit.invoiceEJ

private theorem paidEK : PaidTo 7 48 13 84
    [(79,140), (73,139), (67,138), (61,137)] :=
  PaidTo.add 140 5 paidEJ (by decide) Audit.invoiceEK

private theorem paidEL : PaidTo 7 48 13 90
    [(85,141), (79,140), (73,139), (67,138), (61,137)] :=
  PaidTo.add 141 5 paidEK (by decide) Audit.invoiceEL

private theorem paidEM : PaidTo 7 48 13 95
    [(91,142), (85,141), (79,140), (73,139), (67,138), (61,137)] :=
  PaidTo.add 142 4 paidEL (by decide) Audit.invoiceEM

private theorem paidEN : PaidTo 7 48 13 99
    [(96,143), (91,142), (85,141), (79,140), (73,139), (67,138), (61,137)] :=
  PaidTo.add 143 3 paidEM (by decide) Audit.invoiceEN

private theorem paidEO : PaidTo 7 48 13 103
    [(100,144), (96,143), (91,142), (85,141), (79,140), (73,139), (67,138), (61,137)] :=
  PaidTo.add 144 3 paidEN (by decide) Audit.invoiceEO

private theorem paidEP : PaidTo 7 48 13 106
    [(104,145), (100,144), (96,143), (91,142), (85,141), (79,140), (73,139), (67,138), (61,137)] :=
  PaidTo.add 145 2 paidEO (by decide) Audit.invoiceEP

private theorem paidEQ : PaidTo 7 48 13 108
    [(107,146), (104,145), (100,144), (96,143), (91,142), (85,141), (79,140), (73,139), (67,138), (61,137)] :=
  PaidTo.add 146 1 paidEP (by decide) Audit.invoiceEQ

private theorem paidER : PaidTo 7 48 13 109
    [(109,147), (107,146), (104,145), (100,144), (96,143), (91,142), (85,141), (79,140), (73,139), (67,138), (61,137)] :=
  PaidTo.add 147 0 paidEQ (by decide) Audit.invoiceER

private theorem paidES : PaidTo 7 48 13 110
    [(110,148), (109,147), (107,146), (104,145), (100,144), (96,143), (91,142), (85,141), (79,140), (73,139), (67,138), (61,137)] :=
  PaidTo.add 148 0 paidER (by decide) Audit.invoiceES

private theorem paidET : PaidTo 7 48 13 133
    [(111,149), (110,148), (109,147), (107,146), (104,145), (100,144), (96,143), (91,142), (85,141), (79,140), (73,139), (67,138), (61,137)] :=
  PaidTo.add 149 22 paidES (by decide) Audit.invoiceET

private theorem paidEU : PaidTo 7 48 13 161
    [(134,150), (111,149), (110,148), (109,147), (107,146), (104,145), (100,144), (96,143), (91,142), (85,141), (79,140), (73,139), (67,138), (61,137)] :=
  PaidTo.add 150 27 paidET (by decide) Audit.invoiceEU

private theorem paidEV : PaidTo 7 48 13 299
    [(162,151), (134,150), (111,149), (110,148), (109,147), (107,146), (104,145), (100,144), (96,143), (91,142), (85,141), (79,140), (73,139), (67,138), (61,137)] :=
  PaidTo.add 151 137 paidEU (by decide) Audit.invoiceEV

private theorem sectorIW : Span 299 128 132 :=
  Readings.span Sweep.readIW paidEV (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorIX : Span 299 132 136 :=
  Readings.span Sweep.readIX paidEV (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorIY : Span 299 136 140 :=
  Readings.span Sweep.readIY paidEV (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorIZ : Span 299 140 144 :=
  Readings.span Sweep.readIZ paidEV (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorJA : Span 299 144 148 :=
  Readings.span Sweep.readJA paidEV (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorJB : Span 299 148 152 :=
  Readings.span Sweep.readJB paidEV (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorJC : Span 299 152 156 :=
  Readings.span Sweep.readJC paidEV (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorJD : Span 299 156 160 :=
  Readings.span Sweep.readJD paidEV (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorJE : Span 299 160 164 :=
  Readings.span Sweep.readJE paidEV (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorJF : Span 299 164 168 :=
  Readings.span Sweep.readJF paidEV (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorJG : Span 299 168 172 :=
  Readings.span Sweep.readJG paidEV (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorJH : Span 299 172 176 :=
  Readings.span Sweep.readJH paidEV (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorJI : Span 299 176 180 :=
  Readings.span Sweep.readJI paidEV (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorJJ : Span 299 180 184 :=
  Readings.span Sweep.readJJ paidEV (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorJK : Span 299 184 188 :=
  Readings.span Sweep.readJK paidEV (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorJL : Span 299 188 192 :=
  Readings.span Sweep.readJL paidEV (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem paidEW : PaidTo 7 64 13 66
    [(61,152)] :=
  PaidTo.add 152 5 (PaidTo.start 7 64 13) (by decide) Audit.invoiceEW

private theorem paidEX : PaidTo 7 64 13 72
    [(67,153), (61,152)] :=
  PaidTo.add 153 5 paidEW (by decide) Audit.invoiceEX

private theorem paidEY : PaidTo 7 64 13 78
    [(73,154), (67,153), (61,152)] :=
  PaidTo.add 154 5 paidEX (by decide) Audit.invoiceEY

private theorem paidEZ : PaidTo 7 64 13 85
    [(79,155), (73,154), (67,153), (61,152)] :=
  PaidTo.add 155 6 paidEY (by decide) Audit.invoiceEZ

private theorem paidFA : PaidTo 7 64 13 91
    [(86,156), (79,155), (73,154), (67,153), (61,152)] :=
  PaidTo.add 156 5 paidEZ (by decide) Audit.invoiceFA

private theorem paidFB : PaidTo 7 64 13 96
    [(92,157), (86,156), (79,155), (73,154), (67,153), (61,152)] :=
  PaidTo.add 157 4 paidFA (by decide) Audit.invoiceFB

private theorem paidFC : PaidTo 7 64 13 101
    [(97,158), (92,157), (86,156), (79,155), (73,154), (67,153), (61,152)] :=
  PaidTo.add 158 4 paidFB (by decide) Audit.invoiceFC

private theorem paidFD : PaidTo 7 64 13 105
    [(102,159), (97,158), (92,157), (86,156), (79,155), (73,154), (67,153), (61,152)] :=
  PaidTo.add 159 3 paidFC (by decide) Audit.invoiceFD

private theorem paidFE : PaidTo 7 64 13 108
    [(106,160), (102,159), (97,158), (92,157), (86,156), (79,155), (73,154), (67,153), (61,152)] :=
  PaidTo.add 160 2 paidFD (by decide) Audit.invoiceFE

private theorem paidFF : PaidTo 7 64 13 110
    [(109,161), (106,160), (102,159), (97,158), (92,157), (86,156), (79,155), (73,154), (67,153), (61,152)] :=
  PaidTo.add 161 1 paidFE (by decide) Audit.invoiceFF

private theorem paidFG : PaidTo 7 64 13 144
    [(111,162), (109,161), (106,160), (102,159), (97,158), (92,157), (86,156), (79,155), (73,154), (67,153), (61,152)] :=
  PaidTo.add 162 33 paidFF (by decide) Audit.invoiceFG

private theorem paidFH : PaidTo 7 64 13 161
    [(145,163), (111,162), (109,161), (106,160), (102,159), (97,158), (92,157), (86,156), (79,155), (73,154), (67,153), (61,152)] :=
  PaidTo.add 163 16 paidFG (by decide) Audit.invoiceFH

private theorem paidFI : PaidTo 7 64 13 299
    [(162,164), (145,163), (111,162), (109,161), (106,160), (102,159), (97,158), (92,157), (86,156), (79,155), (73,154), (67,153), (61,152)] :=
  PaidTo.add 164 137 paidFH (by decide) Audit.invoiceFI

private theorem sectorJM : Span 299 192 196 :=
  Readings.span Sweep.readJM paidFI (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorJN : Span 299 196 200 :=
  Readings.span Sweep.readJN paidFI (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorJO : Span 299 200 204 :=
  Readings.span Sweep.readJO paidFI (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorJP : Span 299 204 208 :=
  Readings.span Sweep.readJP paidFI (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorJQ : Span 299 208 212 :=
  Readings.span Sweep.readJQ paidFI (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorJR : Span 299 212 216 :=
  Readings.span Sweep.readJR paidFI (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorJS : Span 299 216 220 :=
  Readings.span Sweep.readJS paidFI (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorJT : Span 299 220 224 :=
  Readings.span Sweep.readJT paidFI (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorJU : Span 299 224 228 :=
  Readings.span Sweep.readJU paidFI (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorJV : Span 299 228 232 :=
  Readings.span Sweep.readJV paidFI (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorJW : Span 299 232 236 :=
  Readings.span Sweep.readJW paidFI (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorJX : Span 299 236 240 :=
  Readings.span Sweep.readJX paidFI (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorJY : Span 299 240 244 :=
  Readings.span Sweep.readJY paidFI (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorJZ : Span 299 244 248 :=
  Readings.span Sweep.readJZ paidFI (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorKA : Span 299 248 252 :=
  Readings.span Sweep.readKA paidFI (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorKB : Span 299 252 256 :=
  Readings.span Sweep.readKB paidFI (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem paidFJ : PaidTo 8 24 13 69
    [(61,165)] :=
  PaidTo.add 165 8 (PaidTo.start 8 24 13) (by decide) Audit.invoiceFJ

private theorem paidFK : PaidTo 8 24 13 78
    [(70,166), (61,165)] :=
  PaidTo.add 166 8 paidFJ (by decide) Audit.invoiceFK

private theorem paidFL : PaidTo 8 24 13 86
    [(79,167), (70,166), (61,165)] :=
  PaidTo.add 167 7 paidFK (by decide) Audit.invoiceFL

private theorem paidFM : PaidTo 8 24 13 94
    [(87,168), (79,167), (70,166), (61,165)] :=
  PaidTo.add 168 7 paidFL (by decide) Audit.invoiceFM

private theorem paidFN : PaidTo 8 24 13 100
    [(95,169), (87,168), (79,167), (70,166), (61,165)] :=
  PaidTo.add 169 5 paidFM (by decide) Audit.invoiceFN

private theorem paidFO : PaidTo 8 24 13 105
    [(101,170), (95,169), (87,168), (79,167), (70,166), (61,165)] :=
  PaidTo.add 170 4 paidFN (by decide) Audit.invoiceFO

private theorem paidFP : PaidTo 8 24 13 108
    [(106,171), (101,170), (95,169), (87,168), (79,167), (70,166), (61,165)] :=
  PaidTo.add 171 2 paidFO (by decide) Audit.invoiceFP

private theorem paidFQ : PaidTo 8 24 13 146
    [(109,172), (106,171), (101,170), (95,169), (87,168), (79,167), (70,166), (61,165)] :=
  PaidTo.add 172 37 paidFP (by decide) Audit.invoiceFQ

private theorem paidFR : PaidTo 8 24 13 161
    [(147,173), (109,172), (106,171), (101,170), (95,169), (87,168), (79,167), (70,166), (61,165)] :=
  PaidTo.add 173 14 paidFQ (by decide) Audit.invoiceFR

private theorem paidFS : PaidTo 8 24 13 299
    [(162,174), (147,173), (109,172), (106,171), (101,170), (95,169), (87,168), (79,167), (70,166), (61,165)] :=
  PaidTo.add 174 137 paidFR (by decide) Audit.invoiceFS

private theorem sectorKC : Span 299 64 68 :=
  Readings.span Sweep.readKC paidFS (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorKD : Span 299 68 72 :=
  Readings.span Sweep.readKD paidFS (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorKE : Span 299 72 76 :=
  Readings.span Sweep.readKE paidFS (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorKF : Span 299 76 80 :=
  Readings.span Sweep.readKF paidFS (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorKG : Span 299 80 84 :=
  Readings.span Sweep.readKG paidFS (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorKH : Span 299 84 88 :=
  Readings.span Sweep.readKH paidFS (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorKI : Span 299 88 92 :=
  Readings.span Sweep.readKI paidFS (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorKJ : Span 299 92 96 :=
  Readings.span Sweep.readKJ paidFS (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem paidFT : PaidTo 8 32 13 68
    [(61,175)] :=
  PaidTo.add 175 7 (PaidTo.start 8 32 13) (by decide) Audit.invoiceFT

private theorem paidFU : PaidTo 8 32 13 77
    [(69,176), (61,175)] :=
  PaidTo.add 176 8 paidFT (by decide) Audit.invoiceFU

private theorem paidFV : PaidTo 8 32 13 86
    [(78,177), (69,176), (61,175)] :=
  PaidTo.add 177 8 paidFU (by decide) Audit.invoiceFV

private theorem paidFW : PaidTo 8 32 13 94
    [(87,178), (78,177), (69,176), (61,175)] :=
  PaidTo.add 178 7 paidFV (by decide) Audit.invoiceFW

private theorem paidFX : PaidTo 8 32 13 100
    [(95,179), (87,178), (78,177), (69,176), (61,175)] :=
  PaidTo.add 179 5 paidFW (by decide) Audit.invoiceFX

private theorem paidFY : PaidTo 8 32 13 105
    [(101,180), (95,179), (87,178), (78,177), (69,176), (61,175)] :=
  PaidTo.add 180 4 paidFX (by decide) Audit.invoiceFY

private theorem paidFZ : PaidTo 8 32 13 109
    [(106,181), (101,180), (95,179), (87,178), (78,177), (69,176), (61,175)] :=
  PaidTo.add 181 3 paidFY (by decide) Audit.invoiceFZ

private theorem paidGA : PaidTo 8 32 13 154
    [(110,182), (106,181), (101,180), (95,179), (87,178), (78,177), (69,176), (61,175)] :=
  PaidTo.add 182 44 paidFZ (by decide) Audit.invoiceGA

private theorem paidGB : PaidTo 8 32 13 161
    [(155,183), (110,182), (106,181), (101,180), (95,179), (87,178), (78,177), (69,176), (61,175)] :=
  PaidTo.add 183 6 paidGA (by decide) Audit.invoiceGB

private theorem paidGC : PaidTo 8 32 13 299
    [(162,184), (155,183), (110,182), (106,181), (101,180), (95,179), (87,178), (78,177), (69,176), (61,175)] :=
  PaidTo.add 184 137 paidGB (by decide) Audit.invoiceGC

private theorem sectorKK : Span 299 96 100 :=
  Readings.span Sweep.readKK paidGC (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorKL : Span 299 100 104 :=
  Readings.span Sweep.readKL paidGC (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorKM : Span 299 104 108 :=
  Readings.span Sweep.readKM paidGC (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorKN : Span 299 108 112 :=
  Readings.span Sweep.readKN paidGC (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorKO : Span 299 112 116 :=
  Readings.span Sweep.readKO paidGC (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorKP : Span 299 116 120 :=
  Readings.span Sweep.readKP paidGC (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorKQ : Span 299 120 124 :=
  Readings.span Sweep.readKQ paidGC (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorKR : Span 299 124 128 :=
  Readings.span Sweep.readKR paidGC (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem paidGD : PaidTo 9 16 13 70
    [(61,185)] :=
  PaidTo.add 185 9 (PaidTo.start 9 16 13) (by decide) Audit.invoiceGD

private theorem paidGE : PaidTo 9 16 13 80
    [(71,186), (61,185)] :=
  PaidTo.add 186 9 paidGD (by decide) Audit.invoiceGE

private theorem paidGF : PaidTo 9 16 13 89
    [(81,187), (71,186), (61,185)] :=
  PaidTo.add 187 8 paidGE (by decide) Audit.invoiceGF

private theorem paidGG : PaidTo 9 16 13 96
    [(90,188), (81,187), (71,186), (61,185)] :=
  PaidTo.add 188 6 paidGF (by decide) Audit.invoiceGG

private theorem paidGH : PaidTo 9 16 13 102
    [(97,189), (90,188), (81,187), (71,186), (61,185)] :=
  PaidTo.add 189 5 paidGG (by decide) Audit.invoiceGH

private theorem paidGI : PaidTo 9 16 13 107
    [(103,190), (97,189), (90,188), (81,187), (71,186), (61,185)] :=
  PaidTo.add 190 4 paidGH (by decide) Audit.invoiceGI

private theorem paidGJ : PaidTo 9 16 13 142
    [(108,191), (103,190), (97,189), (90,188), (81,187), (71,186), (61,185)] :=
  PaidTo.add 191 34 paidGI (by decide) Audit.invoiceGJ

private theorem paidGK : PaidTo 9 16 13 161
    [(143,192), (108,191), (103,190), (97,189), (90,188), (81,187), (71,186), (61,185)] :=
  PaidTo.add 192 18 paidGJ (by decide) Audit.invoiceGK

private theorem paidGL : PaidTo 9 16 13 299
    [(162,193), (143,192), (108,191), (103,190), (97,189), (90,188), (81,187), (71,186), (61,185)] :=
  PaidTo.add 193 137 paidGK (by decide) Audit.invoiceGL

private theorem sectorKS : Span 299 32 36 :=
  Readings.span Sweep.readKS paidGL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorKT : Span 299 36 40 :=
  Readings.span Sweep.readKT paidGL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorKU : Span 299 40 44 :=
  Readings.span Sweep.readKU paidGL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorKV : Span 299 44 48 :=
  Readings.span Sweep.readKV paidGL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorKW : Span 299 48 52 :=
  Readings.span Sweep.readKW paidGL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorKX : Span 299 52 56 :=
  Readings.span Sweep.readKX paidGL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorKY : Span 299 56 60 :=
  Readings.span Sweep.readKY paidGL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorKZ : Span 299 60 64 :=
  Readings.span Sweep.readKZ paidGL (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem paidGM : PaidTo 10 8 13 76
    [(61,194)] :=
  PaidTo.add 194 15 (PaidTo.start 10 8 13) (by decide) Audit.invoiceGM

private theorem paidGN : PaidTo 10 8 13 90
    [(77,195), (61,194)] :=
  PaidTo.add 195 13 paidGM (by decide) Audit.invoiceGN

private theorem paidGO : PaidTo 10 8 13 101
    [(91,196), (77,195), (61,194)] :=
  PaidTo.add 196 10 paidGN (by decide) Audit.invoiceGO

private theorem paidGP : PaidTo 10 8 13 141
    [(102,197), (91,196), (77,195), (61,194)] :=
  PaidTo.add 197 39 paidGO (by decide) Audit.invoiceGP

private theorem paidGQ : PaidTo 10 8 13 161
    [(142,198), (102,197), (91,196), (77,195), (61,194)] :=
  PaidTo.add 198 19 paidGP (by decide) Audit.invoiceGQ

private theorem paidGR : PaidTo 10 8 13 299
    [(162,199), (142,198), (102,197), (91,196), (77,195), (61,194)] :=
  PaidTo.add 199 137 paidGQ (by decide) Audit.invoiceGR

private theorem sectorLA : Span 299 16 20 :=
  Readings.span Sweep.readLA paidGR (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorLB : Span 299 20 24 :=
  Readings.span Sweep.readLB paidGR (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorLC : Span 299 24 28 :=
  Readings.span Sweep.readLC paidGR (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorLD : Span 299 28 32 :=
  Readings.span Sweep.readLD paidGR (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem paidGS : PaidTo 11 4 13 81
    [(61,200)] :=
  PaidTo.add 200 20 (PaidTo.start 11 4 13) (by decide) Audit.invoiceGS

private theorem paidGT : PaidTo 11 4 13 97
    [(82,201), (61,200)] :=
  PaidTo.add 201 15 paidGS (by decide) Audit.invoiceGT

private theorem paidGU : PaidTo 11 4 13 146
    [(98,202), (82,201), (61,200)] :=
  PaidTo.add 202 48 paidGT (by decide) Audit.invoiceGU

private theorem paidGV : PaidTo 11 4 13 161
    [(147,203), (98,202), (82,201), (61,200)] :=
  PaidTo.add 203 14 paidGU (by decide) Audit.invoiceGV

private theorem paidGW : PaidTo 11 4 13 299
    [(162,204), (147,203), (98,202), (82,201), (61,200)] :=
  PaidTo.add 204 137 paidGV (by decide) Audit.invoiceGW

private theorem sectorLE : Span 299 8 12 :=
  Readings.span Sweep.readLE paidGW (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorLF : Span 299 12 16 :=
  Readings.span Sweep.readLF paidGW (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem paidGX : PaidTo 12 4 14 88
    [(61,205)] :=
  PaidTo.add 205 27 (PaidTo.start 12 4 14) (by decide) Audit.invoiceGX

private theorem paidGY : PaidTo 12 4 14 150
    [(89,206), (61,205)] :=
  PaidTo.add 206 61 paidGX (by decide) Audit.invoiceGY

private theorem paidGZ : PaidTo 12 4 14 161
    [(151,207), (89,206), (61,205)] :=
  PaidTo.add 207 10 paidGY (by decide) Audit.invoiceGZ

private theorem paidHA : PaidTo 12 4 14 299
    [(162,208), (151,207), (89,206), (61,205)] :=
  PaidTo.add 208 137 paidGZ (by decide) Audit.invoiceHA

private theorem sectorLG : Span 299 4 6 :=
  Readings.span Sweep.readLG paidHA (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorLH : Span 299 6 8 :=
  Readings.span Sweep.readLH paidHA (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem paidHB : PaidTo 13 4 15 96
    [(61,209)] :=
  PaidTo.add 209 35 (PaidTo.start 13 4 15) (by decide) Audit.invoiceHB

private theorem paidHC : PaidTo 13 4 15 161
    [(97,210), (61,209)] :=
  PaidTo.add 210 64 paidHB (by decide) Audit.invoiceHC

private theorem paidHD : PaidTo 13 4 15 299
    [(162,211), (97,210), (61,209)] :=
  PaidTo.add 211 137 paidHC (by decide) Audit.invoiceHD

private theorem sectorLI : Span 299 2 3 :=
  Readings.span Sweep.readLI paidHD (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorLJ : Span 299 3 4 :=
  Readings.span Sweep.readLJ paidHD (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem paidHE : PaidTo 14 2 15 100
    [(61,212)] :=
  PaidTo.add 212 39 (PaidTo.start 14 2 15) (by decide) Audit.invoiceHE

private theorem paidHF : PaidTo 14 2 15 161
    [(101,213), (61,212)] :=
  PaidTo.add 213 60 paidHE (by decide) Audit.invoiceHF

private theorem paidHG : PaidTo 14 2 15 299
    [(162,214), (101,213), (61,212)] :=
  PaidTo.add 214 137 paidHF (by decide) Audit.invoiceHG

private theorem sectorLK : Span 299 0 1 :=
  Readings.span Sweep.readLK paidHG (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem sectorLL : Span 299 1 2 :=
  Readings.span Sweep.readLL paidHG (by decide) (by decide) (by decide)
    (by decide) (by decide)

private theorem joined144_2048_2112 : Span 144 2048 2112 := Span.join sectorA sectorB
private theorem joined144_2112_2176 : Span 144 2112 2176 := Span.join sectorC sectorD
private theorem joined144_2048_2176 : Span 144 2048 2176 := Span.join joined144_2048_2112 joined144_2112_2176
private theorem joined144_2176_2240 : Span 144 2176 2240 := Span.join sectorE sectorF
private theorem joined144_2240_2304 : Span 144 2240 2304 := Span.join sectorG sectorH
private theorem joined144_2176_2304 : Span 144 2176 2304 := Span.join joined144_2176_2240 joined144_2240_2304
private theorem joined144_2048_2304 : Span 144 2048 2304 := Span.join joined144_2048_2176 joined144_2176_2304
private theorem joined144_2304_2368 : Span 144 2304 2368 := Span.join sectorI sectorJ
private theorem joined144_2368_2432 : Span 144 2368 2432 := Span.join sectorK sectorL
private theorem joined144_2304_2432 : Span 144 2304 2432 := Span.join joined144_2304_2368 joined144_2368_2432
private theorem joined144_2432_2496 : Span 144 2432 2496 := Span.join sectorM sectorN
private theorem joined144_2496_2560 : Span 144 2496 2560 := Span.join sectorO sectorP
private theorem joined144_2432_2560 : Span 144 2432 2560 := Span.join joined144_2432_2496 joined144_2496_2560
private theorem joined144_2304_2560 : Span 144 2304 2560 := Span.join joined144_2304_2432 joined144_2432_2560
private theorem joined144_2048_2560 : Span 144 2048 2560 := Span.join joined144_2048_2304 joined144_2304_2560
private theorem joined144_2560_2624 : Span 144 2560 2624 := Span.join sectorQ sectorR
private theorem joined144_2624_2688 : Span 144 2624 2688 := Span.join sectorS sectorT
private theorem joined144_2560_2688 : Span 144 2560 2688 := Span.join joined144_2560_2624 joined144_2624_2688
private theorem joined144_2688_2752 : Span 144 2688 2752 := Span.join sectorU sectorV
private theorem joined144_2752_2816 : Span 144 2752 2816 := Span.join sectorW sectorX
private theorem joined144_2688_2816 : Span 144 2688 2816 := Span.join joined144_2688_2752 joined144_2752_2816
private theorem joined144_2560_2816 : Span 144 2560 2816 := Span.join joined144_2560_2688 joined144_2688_2816
private theorem joined144_2816_2880 : Span 144 2816 2880 := Span.join sectorY sectorZ
private theorem joined144_2880_2944 : Span 144 2880 2944 := Span.join sectorAA sectorAB
private theorem joined144_2816_2944 : Span 144 2816 2944 := Span.join joined144_2816_2880 joined144_2880_2944
private theorem joined144_2944_3008 : Span 144 2944 3008 := Span.join sectorAC sectorAD
private theorem joined144_3008_3072 : Span 144 3008 3072 := Span.join sectorAE sectorAF
private theorem joined144_2944_3072 : Span 144 2944 3072 := Span.join joined144_2944_3008 joined144_3008_3072
private theorem joined144_2816_3072 : Span 144 2816 3072 := Span.join joined144_2816_2944 joined144_2944_3072
private theorem joined144_2560_3072 : Span 144 2560 3072 := Span.join joined144_2560_2816 joined144_2816_3072
private theorem joined144_2048_3072 : Span 144 2048 3072 := Span.join joined144_2048_2560 joined144_2560_3072
private theorem joined144_3072_3136 : Span 144 3072 3136 := Span.join sectorAG sectorAH
private theorem joined144_3136_3200 : Span 144 3136 3200 := Span.join sectorAI sectorAJ
private theorem joined144_3072_3200 : Span 144 3072 3200 := Span.join joined144_3072_3136 joined144_3136_3200
private theorem joined144_3200_3264 : Span 144 3200 3264 := Span.join sectorAK sectorAL
private theorem joined144_3264_3328 : Span 144 3264 3328 := Span.join sectorAM sectorAN
private theorem joined144_3200_3328 : Span 144 3200 3328 := Span.join joined144_3200_3264 joined144_3264_3328
private theorem joined144_3072_3328 : Span 144 3072 3328 := Span.join joined144_3072_3200 joined144_3200_3328
private theorem joined144_3328_3392 : Span 144 3328 3392 := Span.join sectorAO sectorAP
private theorem joined144_3392_3456 : Span 144 3392 3456 := Span.join sectorAQ sectorAR
private theorem joined144_3328_3456 : Span 144 3328 3456 := Span.join joined144_3328_3392 joined144_3392_3456
private theorem joined144_3456_3520 : Span 144 3456 3520 := Span.join sectorAS sectorAT
private theorem joined144_3520_3584 : Span 144 3520 3584 := Span.join sectorAU sectorAV
private theorem joined144_3456_3584 : Span 144 3456 3584 := Span.join joined144_3456_3520 joined144_3520_3584
private theorem joined144_3328_3584 : Span 144 3328 3584 := Span.join joined144_3328_3456 joined144_3456_3584
private theorem joined144_3072_3584 : Span 144 3072 3584 := Span.join joined144_3072_3328 joined144_3328_3584
private theorem joined144_3584_3648 : Span 144 3584 3648 := Span.join sectorAW sectorAX
private theorem joined144_3648_3712 : Span 144 3648 3712 := Span.join sectorAY sectorAZ
private theorem joined144_3584_3712 : Span 144 3584 3712 := Span.join joined144_3584_3648 joined144_3648_3712
private theorem joined144_3712_3776 : Span 144 3712 3776 := Span.join sectorBA sectorBB
private theorem joined144_3776_3840 : Span 144 3776 3840 := Span.join sectorBC sectorBD
private theorem joined144_3712_3840 : Span 144 3712 3840 := Span.join joined144_3712_3776 joined144_3776_3840
private theorem joined144_3584_3840 : Span 144 3584 3840 := Span.join joined144_3584_3712 joined144_3712_3840
private theorem joined144_3840_3904 : Span 144 3840 3904 := Span.join sectorBE sectorBF
private theorem joined144_3904_3968 : Span 144 3904 3968 := Span.join sectorBG sectorBH
private theorem joined144_3840_3968 : Span 144 3840 3968 := Span.join joined144_3840_3904 joined144_3904_3968
private theorem joined144_3968_4032 : Span 144 3968 4032 := Span.join sectorBI sectorBJ
private theorem joined144_4032_4096 : Span 144 4032 4096 := Span.join sectorBK sectorBL
private theorem joined144_3968_4096 : Span 144 3968 4096 := Span.join joined144_3968_4032 joined144_4032_4096
private theorem joined144_3840_4096 : Span 144 3840 4096 := Span.join joined144_3840_3968 joined144_3968_4096
private theorem joined144_3584_4096 : Span 144 3584 4096 := Span.join joined144_3584_3840 joined144_3840_4096
private theorem joined144_3072_4096 : Span 144 3072 4096 := Span.join joined144_3072_3584 joined144_3584_4096
private theorem joined144_2048_4096 : Span 144 2048 4096 := Span.join joined144_2048_3072 joined144_3072_4096

theorem upper : Span 144 2048 4096 := joined144_2048_4096

private theorem joined299_0_2 : Span 299 0 2 := Span.join sectorLK sectorLL
private theorem joined299_2_4 : Span 299 2 4 := Span.join sectorLI sectorLJ
private theorem joined299_0_4 : Span 299 0 4 := Span.join joined299_0_2 joined299_2_4
private theorem joined299_4_8 : Span 299 4 8 := Span.join sectorLG sectorLH
private theorem joined299_8_16 : Span 299 8 16 := Span.join sectorLE sectorLF
private theorem joined299_4_16 : Span 299 4 16 := Span.join joined299_4_8 joined299_8_16
private theorem joined299_0_16 : Span 299 0 16 := Span.join joined299_0_4 joined299_4_16
private theorem joined299_16_24 : Span 299 16 24 := Span.join sectorLA sectorLB
private theorem joined299_24_32 : Span 299 24 32 := Span.join sectorLC sectorLD
private theorem joined299_16_32 : Span 299 16 32 := Span.join joined299_16_24 joined299_24_32
private theorem joined299_32_40 : Span 299 32 40 := Span.join sectorKS sectorKT
private theorem joined299_40_48 : Span 299 40 48 := Span.join sectorKU sectorKV
private theorem joined299_32_48 : Span 299 32 48 := Span.join joined299_32_40 joined299_40_48
private theorem joined299_16_48 : Span 299 16 48 := Span.join joined299_16_32 joined299_32_48
private theorem joined299_0_48 : Span 299 0 48 := Span.join joined299_0_16 joined299_16_48
private theorem joined299_48_56 : Span 299 48 56 := Span.join sectorKW sectorKX
private theorem joined299_56_64 : Span 299 56 64 := Span.join sectorKY sectorKZ
private theorem joined299_48_64 : Span 299 48 64 := Span.join joined299_48_56 joined299_56_64
private theorem joined299_64_72 : Span 299 64 72 := Span.join sectorKC sectorKD
private theorem joined299_72_80 : Span 299 72 80 := Span.join sectorKE sectorKF
private theorem joined299_64_80 : Span 299 64 80 := Span.join joined299_64_72 joined299_72_80
private theorem joined299_48_80 : Span 299 48 80 := Span.join joined299_48_64 joined299_64_80
private theorem joined299_80_88 : Span 299 80 88 := Span.join sectorKG sectorKH
private theorem joined299_88_96 : Span 299 88 96 := Span.join sectorKI sectorKJ
private theorem joined299_80_96 : Span 299 80 96 := Span.join joined299_80_88 joined299_88_96
private theorem joined299_96_104 : Span 299 96 104 := Span.join sectorKK sectorKL
private theorem joined299_104_112 : Span 299 104 112 := Span.join sectorKM sectorKN
private theorem joined299_96_112 : Span 299 96 112 := Span.join joined299_96_104 joined299_104_112
private theorem joined299_80_112 : Span 299 80 112 := Span.join joined299_80_96 joined299_96_112
private theorem joined299_48_112 : Span 299 48 112 := Span.join joined299_48_80 joined299_80_112
private theorem joined299_0_112 : Span 299 0 112 := Span.join joined299_0_48 joined299_48_112
private theorem joined299_112_120 : Span 299 112 120 := Span.join sectorKO sectorKP
private theorem joined299_120_128 : Span 299 120 128 := Span.join sectorKQ sectorKR
private theorem joined299_112_128 : Span 299 112 128 := Span.join joined299_112_120 joined299_120_128
private theorem joined299_128_136 : Span 299 128 136 := Span.join sectorIW sectorIX
private theorem joined299_136_144 : Span 299 136 144 := Span.join sectorIY sectorIZ
private theorem joined299_128_144 : Span 299 128 144 := Span.join joined299_128_136 joined299_136_144
private theorem joined299_112_144 : Span 299 112 144 := Span.join joined299_112_128 joined299_128_144
private theorem joined299_144_152 : Span 299 144 152 := Span.join sectorJA sectorJB
private theorem joined299_152_160 : Span 299 152 160 := Span.join sectorJC sectorJD
private theorem joined299_144_160 : Span 299 144 160 := Span.join joined299_144_152 joined299_152_160
private theorem joined299_160_168 : Span 299 160 168 := Span.join sectorJE sectorJF
private theorem joined299_168_176 : Span 299 168 176 := Span.join sectorJG sectorJH
private theorem joined299_160_176 : Span 299 160 176 := Span.join joined299_160_168 joined299_168_176
private theorem joined299_144_176 : Span 299 144 176 := Span.join joined299_144_160 joined299_160_176
private theorem joined299_112_176 : Span 299 112 176 := Span.join joined299_112_144 joined299_144_176
private theorem joined299_176_184 : Span 299 176 184 := Span.join sectorJI sectorJJ
private theorem joined299_184_192 : Span 299 184 192 := Span.join sectorJK sectorJL
private theorem joined299_176_192 : Span 299 176 192 := Span.join joined299_176_184 joined299_184_192
private theorem joined299_192_200 : Span 299 192 200 := Span.join sectorJM sectorJN
private theorem joined299_200_208 : Span 299 200 208 := Span.join sectorJO sectorJP
private theorem joined299_192_208 : Span 299 192 208 := Span.join joined299_192_200 joined299_200_208
private theorem joined299_176_208 : Span 299 176 208 := Span.join joined299_176_192 joined299_192_208
private theorem joined299_208_216 : Span 299 208 216 := Span.join sectorJQ sectorJR
private theorem joined299_216_224 : Span 299 216 224 := Span.join sectorJS sectorJT
private theorem joined299_208_224 : Span 299 208 224 := Span.join joined299_208_216 joined299_216_224
private theorem joined299_224_232 : Span 299 224 232 := Span.join sectorJU sectorJV
private theorem joined299_236_244 : Span 299 236 244 := Span.join sectorJX sectorJY
private theorem joined299_232_244 : Span 299 232 244 := Span.join sectorJW joined299_236_244
private theorem joined299_224_244 : Span 299 224 244 := Span.join joined299_224_232 joined299_232_244
private theorem joined299_208_244 : Span 299 208 244 := Span.join joined299_208_224 joined299_224_244
private theorem joined299_176_244 : Span 299 176 244 := Span.join joined299_176_208 joined299_208_244
private theorem joined299_112_244 : Span 299 112 244 := Span.join joined299_112_176 joined299_176_244
private theorem joined299_0_244 : Span 299 0 244 := Span.join joined299_0_112 joined299_112_244
private theorem joined299_244_252 : Span 299 244 252 := Span.join sectorJZ sectorKA
private theorem joined299_252_260 : Span 299 252 260 := Span.join sectorKB sectorGK
private theorem joined299_244_260 : Span 299 244 260 := Span.join joined299_244_252 joined299_252_260
private theorem joined299_260_268 : Span 299 260 268 := Span.join sectorGL sectorGM
private theorem joined299_268_276 : Span 299 268 276 := Span.join sectorGN sectorGO
private theorem joined299_260_276 : Span 299 260 276 := Span.join joined299_260_268 joined299_268_276
private theorem joined299_244_276 : Span 299 244 276 := Span.join joined299_244_260 joined299_260_276
private theorem joined299_276_284 : Span 299 276 284 := Span.join sectorGP sectorGQ
private theorem joined299_284_292 : Span 299 284 292 := Span.join sectorGR sectorGS
private theorem joined299_276_292 : Span 299 276 292 := Span.join joined299_276_284 joined299_284_292
private theorem joined299_292_300 : Span 299 292 300 := Span.join sectorGT sectorGU
private theorem joined299_300_308 : Span 299 300 308 := Span.join sectorGV sectorGW
private theorem joined299_292_308 : Span 299 292 308 := Span.join joined299_292_300 joined299_300_308
private theorem joined299_276_308 : Span 299 276 308 := Span.join joined299_276_292 joined299_292_308
private theorem joined299_244_308 : Span 299 244 308 := Span.join joined299_244_276 joined299_276_308
private theorem joined299_308_316 : Span 299 308 316 := Span.join sectorGX sectorGY
private theorem joined299_316_324 : Span 299 316 324 := Span.join sectorGZ sectorHA
private theorem joined299_308_324 : Span 299 308 324 := Span.join joined299_308_316 joined299_316_324
private theorem joined299_324_332 : Span 299 324 332 := Span.join sectorHB sectorHC
private theorem joined299_332_340 : Span 299 332 340 := Span.join sectorHD sectorHE
private theorem joined299_324_340 : Span 299 324 340 := Span.join joined299_324_332 joined299_332_340
private theorem joined299_308_340 : Span 299 308 340 := Span.join joined299_308_324 joined299_324_340
private theorem joined299_340_348 : Span 299 340 348 := Span.join sectorHF sectorHG
private theorem joined299_348_356 : Span 299 348 356 := Span.join sectorHH sectorHI
private theorem joined299_340_356 : Span 299 340 356 := Span.join joined299_340_348 joined299_348_356
private theorem joined299_356_364 : Span 299 356 364 := Span.join sectorHJ sectorHK
private theorem joined299_364_372 : Span 299 364 372 := Span.join sectorHL sectorHM
private theorem joined299_356_372 : Span 299 356 372 := Span.join joined299_356_364 joined299_364_372
private theorem joined299_340_372 : Span 299 340 372 := Span.join joined299_340_356 joined299_356_372
private theorem joined299_308_372 : Span 299 308 372 := Span.join joined299_308_340 joined299_340_372
private theorem joined299_244_372 : Span 299 244 372 := Span.join joined299_244_308 joined299_308_372
private theorem joined299_372_380 : Span 299 372 380 := Span.join sectorHN sectorHO
private theorem joined299_380_388 : Span 299 380 388 := Span.join sectorHP sectorHQ
private theorem joined299_372_388 : Span 299 372 388 := Span.join joined299_372_380 joined299_380_388
private theorem joined299_388_396 : Span 299 388 396 := Span.join sectorHR sectorHS
private theorem joined299_396_404 : Span 299 396 404 := Span.join sectorHT sectorHU
private theorem joined299_388_404 : Span 299 388 404 := Span.join joined299_388_396 joined299_396_404
private theorem joined299_372_404 : Span 299 372 404 := Span.join joined299_372_388 joined299_388_404
private theorem joined299_404_412 : Span 299 404 412 := Span.join sectorHV sectorHW
private theorem joined299_412_420 : Span 299 412 420 := Span.join sectorHX sectorHY
private theorem joined299_404_420 : Span 299 404 420 := Span.join joined299_404_412 joined299_412_420
private theorem joined299_420_428 : Span 299 420 428 := Span.join sectorHZ sectorIA
private theorem joined299_428_436 : Span 299 428 436 := Span.join sectorIB sectorIC
private theorem joined299_420_436 : Span 299 420 436 := Span.join joined299_420_428 joined299_428_436
private theorem joined299_404_436 : Span 299 404 436 := Span.join joined299_404_420 joined299_420_436
private theorem joined299_372_436 : Span 299 372 436 := Span.join joined299_372_404 joined299_404_436
private theorem joined299_436_444 : Span 299 436 444 := Span.join sectorID sectorIE
private theorem joined299_444_452 : Span 299 444 452 := Span.join sectorIF sectorIG
private theorem joined299_436_452 : Span 299 436 452 := Span.join joined299_436_444 joined299_444_452
private theorem joined299_452_460 : Span 299 452 460 := Span.join sectorIH sectorII
private theorem joined299_460_468 : Span 299 460 468 := Span.join sectorIJ sectorIK
private theorem joined299_452_468 : Span 299 452 468 := Span.join joined299_452_460 joined299_460_468
private theorem joined299_436_468 : Span 299 436 468 := Span.join joined299_436_452 joined299_452_468
private theorem joined299_468_476 : Span 299 468 476 := Span.join sectorIL sectorIM
private theorem joined299_476_484 : Span 299 476 484 := Span.join sectorIN sectorIO
private theorem joined299_468_484 : Span 299 468 484 := Span.join joined299_468_476 joined299_476_484
private theorem joined299_484_492 : Span 299 484 492 := Span.join sectorIP sectorIQ
private theorem joined299_496_504 : Span 299 496 504 := Span.join sectorIS sectorIT
private theorem joined299_492_504 : Span 299 492 504 := Span.join sectorIR joined299_496_504
private theorem joined299_484_504 : Span 299 484 504 := Span.join joined299_484_492 joined299_492_504
private theorem joined299_468_504 : Span 299 468 504 := Span.join joined299_468_484 joined299_484_504
private theorem joined299_436_504 : Span 299 436 504 := Span.join joined299_436_468 joined299_468_504
private theorem joined299_372_504 : Span 299 372 504 := Span.join joined299_372_436 joined299_436_504
private theorem joined299_244_504 : Span 299 244 504 := Span.join joined299_244_372 joined299_372_504
private theorem joined299_0_504 : Span 299 0 504 := Span.join joined299_0_244 joined299_244_504
private theorem joined299_504_512 : Span 299 504 512 := Span.join sectorIU sectorIV
private theorem joined299_512_528 : Span 299 512 528 := Span.join sectorDY sectorDZ
private theorem joined299_504_528 : Span 299 504 528 := Span.join joined299_504_512 joined299_512_528
private theorem joined299_528_544 : Span 299 528 544 := Span.join sectorEA sectorEB
private theorem joined299_544_560 : Span 299 544 560 := Span.join sectorEC sectorED
private theorem joined299_528_560 : Span 299 528 560 := Span.join joined299_528_544 joined299_544_560
private theorem joined299_504_560 : Span 299 504 560 := Span.join joined299_504_528 joined299_528_560
private theorem joined299_560_576 : Span 299 560 576 := Span.join sectorEE sectorEF
private theorem joined299_576_592 : Span 299 576 592 := Span.join sectorEG sectorEH
private theorem joined299_560_592 : Span 299 560 592 := Span.join joined299_560_576 joined299_576_592
private theorem joined299_592_608 : Span 299 592 608 := Span.join sectorEI sectorEJ
private theorem joined299_608_624 : Span 299 608 624 := Span.join sectorEK sectorEL
private theorem joined299_592_624 : Span 299 592 624 := Span.join joined299_592_608 joined299_608_624
private theorem joined299_560_624 : Span 299 560 624 := Span.join joined299_560_592 joined299_592_624
private theorem joined299_504_624 : Span 299 504 624 := Span.join joined299_504_560 joined299_560_624
private theorem joined299_624_640 : Span 299 624 640 := Span.join sectorEM sectorEN
private theorem joined299_640_656 : Span 299 640 656 := Span.join sectorEO sectorEP
private theorem joined299_624_656 : Span 299 624 656 := Span.join joined299_624_640 joined299_640_656
private theorem joined299_656_672 : Span 299 656 672 := Span.join sectorEQ sectorER
private theorem joined299_672_688 : Span 299 672 688 := Span.join sectorES sectorET
private theorem joined299_656_688 : Span 299 656 688 := Span.join joined299_656_672 joined299_672_688
private theorem joined299_624_688 : Span 299 624 688 := Span.join joined299_624_656 joined299_656_688
private theorem joined299_688_704 : Span 299 688 704 := Span.join sectorEU sectorEV
private theorem joined299_704_720 : Span 299 704 720 := Span.join sectorEW sectorEX
private theorem joined299_688_720 : Span 299 688 720 := Span.join joined299_688_704 joined299_704_720
private theorem joined299_720_736 : Span 299 720 736 := Span.join sectorEY sectorEZ
private theorem joined299_736_752 : Span 299 736 752 := Span.join sectorFA sectorFB
private theorem joined299_720_752 : Span 299 720 752 := Span.join joined299_720_736 joined299_736_752
private theorem joined299_688_752 : Span 299 688 752 := Span.join joined299_688_720 joined299_720_752
private theorem joined299_624_752 : Span 299 624 752 := Span.join joined299_624_688 joined299_688_752
private theorem joined299_504_752 : Span 299 504 752 := Span.join joined299_504_624 joined299_624_752
private theorem joined299_752_768 : Span 299 752 768 := Span.join sectorFC sectorFD
private theorem joined299_768_784 : Span 299 768 784 := Span.join sectorFE sectorFF
private theorem joined299_752_784 : Span 299 752 784 := Span.join joined299_752_768 joined299_768_784
private theorem joined299_784_800 : Span 299 784 800 := Span.join sectorFG sectorFH
private theorem joined299_800_816 : Span 299 800 816 := Span.join sectorFI sectorFJ
private theorem joined299_784_816 : Span 299 784 816 := Span.join joined299_784_800 joined299_800_816
private theorem joined299_752_816 : Span 299 752 816 := Span.join joined299_752_784 joined299_784_816
private theorem joined299_816_832 : Span 299 816 832 := Span.join sectorFK sectorFL
private theorem joined299_832_848 : Span 299 832 848 := Span.join sectorFM sectorFN
private theorem joined299_816_848 : Span 299 816 848 := Span.join joined299_816_832 joined299_832_848
private theorem joined299_848_864 : Span 299 848 864 := Span.join sectorFO sectorFP
private theorem joined299_864_880 : Span 299 864 880 := Span.join sectorFQ sectorFR
private theorem joined299_848_880 : Span 299 848 880 := Span.join joined299_848_864 joined299_864_880
private theorem joined299_816_880 : Span 299 816 880 := Span.join joined299_816_848 joined299_848_880
private theorem joined299_752_880 : Span 299 752 880 := Span.join joined299_752_816 joined299_816_880
private theorem joined299_880_896 : Span 299 880 896 := Span.join sectorFS sectorFT
private theorem joined299_896_912 : Span 299 896 912 := Span.join sectorFU sectorFV
private theorem joined299_880_912 : Span 299 880 912 := Span.join joined299_880_896 joined299_896_912
private theorem joined299_912_928 : Span 299 912 928 := Span.join sectorFW sectorFX
private theorem joined299_928_944 : Span 299 928 944 := Span.join sectorFY sectorFZ
private theorem joined299_912_944 : Span 299 912 944 := Span.join joined299_912_928 joined299_928_944
private theorem joined299_880_944 : Span 299 880 944 := Span.join joined299_880_912 joined299_912_944
private theorem joined299_944_960 : Span 299 944 960 := Span.join sectorGA sectorGB
private theorem joined299_960_976 : Span 299 960 976 := Span.join sectorGC sectorGD
private theorem joined299_944_976 : Span 299 944 976 := Span.join joined299_944_960 joined299_960_976
private theorem joined299_976_992 : Span 299 976 992 := Span.join sectorGE sectorGF
private theorem joined299_1000_1016 : Span 299 1000 1016 := Span.join sectorGH sectorGI
private theorem joined299_992_1016 : Span 299 992 1016 := Span.join sectorGG joined299_1000_1016
private theorem joined299_976_1016 : Span 299 976 1016 := Span.join joined299_976_992 joined299_992_1016
private theorem joined299_944_1016 : Span 299 944 1016 := Span.join joined299_944_976 joined299_976_1016
private theorem joined299_880_1016 : Span 299 880 1016 := Span.join joined299_880_944 joined299_944_1016
private theorem joined299_752_1016 : Span 299 752 1016 := Span.join joined299_752_880 joined299_880_1016
private theorem joined299_504_1016 : Span 299 504 1016 := Span.join joined299_504_752 joined299_752_1016
private theorem joined299_1016_1040 : Span 299 1016 1040 := Span.join sectorGJ sectorBM
private theorem joined299_1040_1072 : Span 299 1040 1072 := Span.join sectorBN sectorBO
private theorem joined299_1016_1072 : Span 299 1016 1072 := Span.join joined299_1016_1040 joined299_1040_1072
private theorem joined299_1072_1104 : Span 299 1072 1104 := Span.join sectorBP sectorBQ
private theorem joined299_1104_1136 : Span 299 1104 1136 := Span.join sectorBR sectorBS
private theorem joined299_1072_1136 : Span 299 1072 1136 := Span.join joined299_1072_1104 joined299_1104_1136
private theorem joined299_1016_1136 : Span 299 1016 1136 := Span.join joined299_1016_1072 joined299_1072_1136
private theorem joined299_1136_1168 : Span 299 1136 1168 := Span.join sectorBT sectorBU
private theorem joined299_1168_1200 : Span 299 1168 1200 := Span.join sectorBV sectorBW
private theorem joined299_1136_1200 : Span 299 1136 1200 := Span.join joined299_1136_1168 joined299_1168_1200
private theorem joined299_1200_1232 : Span 299 1200 1232 := Span.join sectorBX sectorBY
private theorem joined299_1232_1264 : Span 299 1232 1264 := Span.join sectorBZ sectorCA
private theorem joined299_1200_1264 : Span 299 1200 1264 := Span.join joined299_1200_1232 joined299_1232_1264
private theorem joined299_1136_1264 : Span 299 1136 1264 := Span.join joined299_1136_1200 joined299_1200_1264
private theorem joined299_1016_1264 : Span 299 1016 1264 := Span.join joined299_1016_1136 joined299_1136_1264
private theorem joined299_1264_1296 : Span 299 1264 1296 := Span.join sectorCB sectorCC
private theorem joined299_1296_1328 : Span 299 1296 1328 := Span.join sectorCD sectorCE
private theorem joined299_1264_1328 : Span 299 1264 1328 := Span.join joined299_1264_1296 joined299_1296_1328
private theorem joined299_1328_1360 : Span 299 1328 1360 := Span.join sectorCF sectorCG
private theorem joined299_1360_1392 : Span 299 1360 1392 := Span.join sectorCH sectorCI
private theorem joined299_1328_1392 : Span 299 1328 1392 := Span.join joined299_1328_1360 joined299_1360_1392
private theorem joined299_1264_1392 : Span 299 1264 1392 := Span.join joined299_1264_1328 joined299_1328_1392
private theorem joined299_1392_1424 : Span 299 1392 1424 := Span.join sectorCJ sectorCK
private theorem joined299_1424_1456 : Span 299 1424 1456 := Span.join sectorCL sectorCM
private theorem joined299_1392_1456 : Span 299 1392 1456 := Span.join joined299_1392_1424 joined299_1424_1456
private theorem joined299_1456_1488 : Span 299 1456 1488 := Span.join sectorCN sectorCO
private theorem joined299_1488_1520 : Span 299 1488 1520 := Span.join sectorCP sectorCQ
private theorem joined299_1456_1520 : Span 299 1456 1520 := Span.join joined299_1456_1488 joined299_1488_1520
private theorem joined299_1392_1520 : Span 299 1392 1520 := Span.join joined299_1392_1456 joined299_1456_1520
private theorem joined299_1264_1520 : Span 299 1264 1520 := Span.join joined299_1264_1392 joined299_1392_1520
private theorem joined299_1016_1520 : Span 299 1016 1520 := Span.join joined299_1016_1264 joined299_1264_1520
private theorem joined299_1520_1552 : Span 299 1520 1552 := Span.join sectorCR sectorCS
private theorem joined299_1552_1584 : Span 299 1552 1584 := Span.join sectorCT sectorCU
private theorem joined299_1520_1584 : Span 299 1520 1584 := Span.join joined299_1520_1552 joined299_1552_1584
private theorem joined299_1584_1616 : Span 299 1584 1616 := Span.join sectorCV sectorCW
private theorem joined299_1616_1648 : Span 299 1616 1648 := Span.join sectorCX sectorCY
private theorem joined299_1584_1648 : Span 299 1584 1648 := Span.join joined299_1584_1616 joined299_1616_1648
private theorem joined299_1520_1648 : Span 299 1520 1648 := Span.join joined299_1520_1584 joined299_1584_1648
private theorem joined299_1648_1680 : Span 299 1648 1680 := Span.join sectorCZ sectorDA
private theorem joined299_1680_1712 : Span 299 1680 1712 := Span.join sectorDB sectorDC
private theorem joined299_1648_1712 : Span 299 1648 1712 := Span.join joined299_1648_1680 joined299_1680_1712
private theorem joined299_1712_1744 : Span 299 1712 1744 := Span.join sectorDD sectorDE
private theorem joined299_1744_1776 : Span 299 1744 1776 := Span.join sectorDF sectorDG
private theorem joined299_1712_1776 : Span 299 1712 1776 := Span.join joined299_1712_1744 joined299_1744_1776
private theorem joined299_1648_1776 : Span 299 1648 1776 := Span.join joined299_1648_1712 joined299_1712_1776
private theorem joined299_1520_1776 : Span 299 1520 1776 := Span.join joined299_1520_1648 joined299_1648_1776
private theorem joined299_1776_1808 : Span 299 1776 1808 := Span.join sectorDH sectorDI
private theorem joined299_1808_1840 : Span 299 1808 1840 := Span.join sectorDJ sectorDK
private theorem joined299_1776_1840 : Span 299 1776 1840 := Span.join joined299_1776_1808 joined299_1808_1840
private theorem joined299_1840_1872 : Span 299 1840 1872 := Span.join sectorDL sectorDM
private theorem joined299_1872_1904 : Span 299 1872 1904 := Span.join sectorDN sectorDO
private theorem joined299_1840_1904 : Span 299 1840 1904 := Span.join joined299_1840_1872 joined299_1872_1904
private theorem joined299_1776_1904 : Span 299 1776 1904 := Span.join joined299_1776_1840 joined299_1840_1904
private theorem joined299_1904_1936 : Span 299 1904 1936 := Span.join sectorDP sectorDQ
private theorem joined299_1936_1968 : Span 299 1936 1968 := Span.join sectorDR sectorDS
private theorem joined299_1904_1968 : Span 299 1904 1968 := Span.join joined299_1904_1936 joined299_1936_1968
private theorem joined299_1968_2000 : Span 299 1968 2000 := Span.join sectorDT sectorDU
private theorem joined299_2016_2048 : Span 299 2016 2048 := Span.join sectorDW sectorDX
private theorem joined299_2000_2048 : Span 299 2000 2048 := Span.join sectorDV joined299_2016_2048
private theorem joined299_1968_2048 : Span 299 1968 2048 := Span.join joined299_1968_2000 joined299_2000_2048
private theorem joined299_1904_2048 : Span 299 1904 2048 := Span.join joined299_1904_1968 joined299_1968_2048
private theorem joined299_1776_2048 : Span 299 1776 2048 := Span.join joined299_1776_1904 joined299_1904_2048
private theorem joined299_1520_2048 : Span 299 1520 2048 := Span.join joined299_1520_1776 joined299_1776_2048
private theorem joined299_1016_2048 : Span 299 1016 2048 := Span.join joined299_1016_1520 joined299_1520_2048
private theorem joined299_504_2048 : Span 299 504 2048 := Span.join joined299_504_1016 joined299_1016_2048
private theorem joined299_0_2048 : Span 299 0 2048 := Span.join joined299_0_504 joined299_504_2048

theorem lower : Span 299 0 2048 := joined299_0_2048

end CollatzLocal.Narrow.Delayed.Window
end
