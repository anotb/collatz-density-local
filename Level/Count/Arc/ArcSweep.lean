module

public import Level.Count.Arc.ArcDepthTen
public import Level.Count.ArcChecks.ArcProofBIG
public import Level.Count.ArcChecks.ArcProofA
public import Level.Count.ArcChecks.ArcProofB
public import Level.Count.ArcChecks.ArcProofC
public import Level.Count.ArcChecks.ArcProofD
public import Level.Count.ArcChecks.ArcProofE
public import Level.Count.ArcChecks.ArcProofF
public import Level.Count.ArcChecks.ArcProofG
public import Level.Count.ArcChecks.ArcProofH
public import Level.Count.ArcChecks.ArcProofI
public import Level.Count.ArcChecks.ArcProofJ
public import Level.Count.ArcChecks.ArcProofK
public import Level.Count.ArcChecks.ArcProofL
public import Level.Count.ArcChecks.ArcProofM
public import Level.Count.ArcChecks.ArcProofN
public import Level.Count.ArcChecks.ArcProofO
public import Level.Count.ArcChecks.ArcProofP
public import Level.Count.ArcChecks.ArcProofQ
public import Level.Count.ArcChecks.ArcProofR
public import Level.Count.ArcChecks.ArcProofS
public import Level.Count.ArcChecks.ArcProofT
public import Level.Count.ArcChecks.ArcProofU
public import Level.Count.ArcChecks.ArcProofV
public import Level.Count.ArcChecks.ArcProofW
public import Level.Count.ArcChecks.ArcProofX
public import Level.Count.ArcChecks.ArcProofY
public import Level.Count.ArcChecks.ArcProofZ
public import Level.Count.ArcChecks.ArcProofAA
public import Level.Count.ArcChecks.ArcProofAB
public import Level.Count.ArcChecks.ArcProofAC

/-! The parent of two intervals inherits their common skips. -/

@[expose] public section
namespace CollatzLocal.Narrow.Trace

set_option linter.style.longLine false

private theorem sweepNode0 : Region 0 10 0x92492492492490100000000 :=
  Region.union sweepPiece15 sweepPiece16 (by decide +kernel)

private theorem sweepNode1 : Region 0 10 0x92492492492492490100000000 :=
  Region.union sweepNode0 sweepPiece17 (by decide +kernel)

private theorem sweepNode2 : Region 0 10 0x12492492492492492490100000000 :=
  Region.union sweepNode1 sweepPiece18 (by decide +kernel)

private theorem sweepNode3 : Region 0 10 0x92492492492492492490100000000 :=
  Region.union sweepNode2 sweepPiece19 (by decide +kernel)

private theorem sweepNode4 : Region 0 10 0x492492492492492492490100000000 :=
  Region.union sweepNode3 sweepPiece20 (by decide +kernel)

private theorem sweepNode5 : Region 0 10 0x2492492492492492492490100000000 :=
  Region.union sweepNode4 sweepPiece21 (by decide +kernel)

private theorem sweepNode6 : Region 0 10 0x92492492492492492492490100000000 :=
  Region.union sweepNode5 sweepPiece22 (by decide +kernel)

private theorem sweepNode7 : Region 0 10 0x2492492492492492492492490100000000 :=
  Region.union sweepNode6 sweepPiece23 (by decide +kernel)

private theorem sweepNode8 : Region 0 10 0x80002492492492492492492492490100000000 :=
  Region.union sweepNode7 sweepPiece24 (by decide +kernel)

private theorem sweepNode9 : Region 1 10 0x2492492492492490100000000 :=
  Region.union sweepPiece25 sweepPiece26 (by decide +kernel)

private theorem sweepNode10 : Region 1 10 0x2492492492492492490100000000 :=
  Region.union sweepNode9 sweepPiece27 (by decide +kernel)

private theorem sweepNode11 : Region 1 10 0x492492492492492492490100000000 :=
  Region.union sweepNode10 sweepPiece28 (by decide +kernel)

private theorem sweepNode12 : Region 1 10 0x12492492492492492492490100000000 :=
  Region.union sweepNode11 sweepPiece29 (by decide +kernel)

private theorem sweepNode13 : Region 1 10 0x492492492492492492492490100000000 :=
  Region.union sweepNode12 sweepPiece30 (by decide +kernel)

private theorem sweepNode14 : Region 1 10 0x80002492492492492492492492490100000000 :=
  Region.union sweepNode13 sweepPiece31 (by decide +kernel)

private theorem sweepNode15 : Region 0 9 0x80002492492492492492492492490100000000 :=
  Region.up (by decide) sweepNode8 sweepNode14 (by decide +kernel)

private theorem sweepNode16 : Region 0 9 0x8000249249249249249249249249fffff00000 :=
  Region.union sweepNode15 sweepPiece13 (by decide +kernel)

private theorem sweepNode17 : Region 0 9 0x8040249249249249249249249249fffff00000 :=
  Region.union sweepNode16 sweepPiece14 (by decide +kernel)

private theorem sweepNode18 : Region 2 10 0x4024000004900000920112c0000000 :=
  Region.union sweepPiece43 sweepPiece44 (by decide +kernel)

private theorem sweepNode19 : Region 3 10 0x4024000004900000920112c0000000 :=
  Region.union sweepPiece45 sweepPiece46 (by decide +kernel)

private theorem sweepNode20 : Region 1 9 0x4024000004900000920112c0000000 :=
  Region.up (by decide) sweepNode18 sweepNode19 (by decide +kernel)

private theorem sweepNode21 : Region 1 9 0x40240000049000049249fffff00000 :=
  Region.union sweepNode20 sweepPiece32 (by decide +kernel)

private theorem sweepNode22 : Region 1 9 0x40240000249249249249fffff00000 :=
  Region.union sweepNode21 sweepPiece33 (by decide +kernel)

private theorem sweepNode23 : Region 1 9 0x40240249249249249249fffff00000 :=
  Region.union sweepNode22 sweepPiece34 (by decide +kernel)

private theorem sweepNode24 : Region 1 9 0x41249249249249249249fffff00000 :=
  Region.union sweepNode23 sweepPiece35 (by decide +kernel)

private theorem sweepNode25 : Region 1 9 0x49249249249249249249fffff00000 :=
  Region.union sweepNode24 sweepPiece36 (by decide +kernel)

private theorem sweepNode26 : Region 1 9 0x249249249249249249249fffff00000 :=
  Region.union sweepNode25 sweepPiece37 (by decide +kernel)

private theorem sweepNode27 : Region 1 9 0x9249249249249249249249fffff00000 :=
  Region.union sweepNode26 sweepPiece38 (by decide +kernel)

private theorem sweepNode28 : Region 1 9 0x49249249249249249249249fffff00000 :=
  Region.union sweepNode27 sweepPiece39 (by decide +kernel)

private theorem sweepNode29 : Region 1 9 0x249249249249249249249249fffff00000 :=
  Region.union sweepNode28 sweepPiece40 (by decide +kernel)

private theorem sweepNode30 : Region 1 9 0x40249249249249249249249249fffff00000 :=
  Region.union sweepNode29 sweepPiece41 (by decide +kernel)

private theorem sweepNode31 : Region 1 9 0x8040249249249249249249249249fffff00000 :=
  Region.union sweepNode30 sweepPiece42 (by decide +kernel)

private theorem sweepNode32 : Region 0 8 0x8040249249249249249249249249fffff00000 :=
  Region.up (by decide) sweepNode17 sweepNode31 (by decide +kernel)

private theorem sweepNode33 : Region 0 8 0x8040249249249249249249249249fffffff800 :=
  Region.union sweepNode32 sweepPiece6 (by decide +kernel)

private theorem sweepNode34 : Region 0 8 0x100008040249249249249249249249249fffffff800 :=
  Region.union sweepNode33 sweepPiece7 (by decide +kernel)

private theorem sweepNode35 : Region 0 8 0x2000100008040249249249249249249249249fffffff800 :=
  Region.union sweepNode34 sweepPiece8 (by decide +kernel)

private theorem sweepNode36 : Region 0 8 0x40002000100008040249249249249249249249249fffffff800 :=
  Region.union sweepNode35 sweepPiece9 (by decide +kernel)

private theorem sweepNode37 : Region 0 8 0x10000000040002000100008040249249249249249249249249fffffff800 :=
  Region.union sweepNode36 sweepPiece10 (by decide +kernel)

private theorem sweepNode38 : Region 0 8 0x200010000000040002000100008040249249249249249249249249fffffff800 :=
  Region.union sweepNode37 sweepPiece11 (by decide +kernel)

private theorem sweepNode39 : Region 0 8 0x4000200010000000040002000100008040249249249249249249249249fffffff800 :=
  Region.union sweepNode38 stressSingle (by decide +kernel)

private theorem sweepNode40 : Region 4 10 0x80000090000092000492fec000000 :=
  Region.union sweepPiece62 sweepPiece63 (by decide +kernel)

private theorem sweepNode41 : Region 4 10 0x2480000090000092000492fec000000 :=
  Region.union sweepNode40 sweepPiece64 (by decide +kernel)

private theorem sweepNode42 : Region 4 10 0x12480000090000092000492fec000000 :=
  Region.union sweepNode41 sweepPiece65 (by decide +kernel)

private theorem sweepNode43 : Region 5 10 0x480000090000092000492fec000000 :=
  Region.union sweepPiece66 sweepPiece67 (by decide +kernel)

private theorem sweepNode44 : Region 5 10 0x12480000090000092000492fec000000 :=
  Region.union sweepNode43 sweepPiece68 (by decide +kernel)

private theorem sweepNode45 : Region 2 9 0x12480000090000092000492fec000000 :=
  Region.up (by decide) sweepNode42 sweepNode44 (by decide +kernel)

private theorem sweepNode46 : Region 2 9 0x1248000009000049249249fffffc0000 :=
  Region.union sweepNode45 sweepPiece54 (by decide +kernel)

private theorem sweepNode47 : Region 2 9 0x1248000049249249249249fffffc0000 :=
  Region.union sweepNode46 sweepPiece55 (by decide +kernel)

private theorem sweepNode48 : Region 2 9 0x1248009249249249249249fffffc0000 :=
  Region.union sweepNode47 sweepPiece56 (by decide +kernel)

private theorem sweepNode49 : Region 2 9 0x1249249249249249249249fffffc0000 :=
  Region.union sweepNode48 sweepPiece57 (by decide +kernel)

private theorem sweepNode50 : Region 2 9 0x9249249249249249249249fffffc0000 :=
  Region.union sweepNode49 sweepPiece58 (by decide +kernel)

private theorem sweepNode51 : Region 2 9 0x49249249249249249249249fffffc0000 :=
  Region.union sweepNode50 sweepPiece59 (by decide +kernel)

private theorem sweepNode52 : Region 2 9 0x249249249249249249249249fffffc0000 :=
  Region.union sweepNode51 sweepPiece60 (by decide +kernel)

private theorem sweepNode53 : Region 2 9 0x8000249249249249249249249249fffffc0000 :=
  Region.union sweepNode52 sweepPiece61 (by decide +kernel)

private theorem sweepNode54 : Region 3 9 0x92da4000000 :=
  Region.up (by decide) sweepPiece78 sweepPiece79 (by decide +kernel)

private theorem sweepNode55 : Region 3 9 0x49249fffffc0000 :=
  Region.union sweepNode54 sweepPiece69 (by decide +kernel)

private theorem sweepNode56 : Region 3 9 0x249249249249fffffc0000 :=
  Region.union sweepNode55 sweepPiece70 (by decide +kernel)

private theorem sweepNode57 : Region 3 9 0x1249249249249249fffffc0000 :=
  Region.union sweepNode56 sweepPiece71 (by decide +kernel)

private theorem sweepNode58 : Region 3 9 0x1249249249249249249fffffc0000 :=
  Region.union sweepNode57 sweepPiece72 (by decide +kernel)

private theorem sweepNode59 : Region 3 9 0x49249249249249249249fffffc0000 :=
  Region.union sweepNode58 sweepPiece73 (by decide +kernel)

private theorem sweepNode60 : Region 3 9 0x249249249249249249249fffffc0000 :=
  Region.union sweepNode59 sweepPiece74 (by decide +kernel)

private theorem sweepNode61 : Region 3 9 0x9249249249249249249249fffffc0000 :=
  Region.union sweepNode60 sweepPiece75 (by decide +kernel)

private theorem sweepNode62 : Region 3 9 0x249249249249249249249249fffffc0000 :=
  Region.union sweepNode61 sweepPiece76 (by decide +kernel)

private theorem sweepNode63 : Region 3 9 0x8000249249249249249249249249fffffc0000 :=
  Region.union sweepNode62 sweepPiece77 (by decide +kernel)

private theorem sweepNode64 : Region 1 8 0x8000249249249249249249249249fffffc0000 :=
  Region.up (by decide) sweepNode53 sweepNode63 (by decide +kernel)

private theorem sweepNode65 : Region 1 8 0x8040249249249249249249249249fffffff800 :=
  Region.union sweepNode64 sweepPiece47 (by decide +kernel)

private theorem sweepNode66 : Region 1 8 0x100008040249249249249249249249249fffffff800 :=
  Region.union sweepNode65 sweepPiece48 (by decide +kernel)

private theorem sweepNode67 : Region 1 8 0x2000100008040249249249249249249249249fffffff800 :=
  Region.union sweepNode66 sweepPiece49 (by decide +kernel)

private theorem sweepNode68 : Region 1 8 0x40002000100008040249249249249249249249249fffffff800 :=
  Region.union sweepNode67 sweepPiece50 (by decide +kernel)

private theorem sweepNode69 : Region 1 8 0x10000000040002000100008040249249249249249249249249fffffff800 :=
  Region.union sweepNode68 sweepPiece51 (by decide +kernel)

private theorem sweepNode70 : Region 1 8 0x200010000000040002000100008040249249249249249249249249fffffff800 :=
  Region.union sweepNode69 sweepPiece52 (by decide +kernel)

private theorem sweepNode71 : Region 1 8 0x4000200010000000040002000100008040249249249249249249249249fffffff800 :=
  Region.union sweepNode70 sweepPiece53 (by decide +kernel)

private theorem sweepNode72 : Region 0 7 0x4000200010000000040002000100008040249249249249249249249249fffffff800 :=
  Region.up (by decide) sweepNode39 sweepNode71 (by decide +kernel)

private theorem sweepNode73 : Region 0 7 0x4000200010000000040002000100008040249249249249249249249249ffffffff00 :=
  Region.union sweepNode72 sweepPiece4 (by decide +kernel)

private theorem sweepNode74 : Region 0 7 0x4000200010000800040002000100008040249249249249249249249249ffffffff00 :=
  Region.union sweepNode73 sweepPiece5 (by decide +kernel)

private theorem sweepNode75 : Region 8 10 0x12000002400012495fff000000 :=
  Region.union sweepPiece97 sweepPiece98 (by decide +kernel)

private theorem sweepNode76 : Region 8 10 0x80000012000002400012495fff000000 :=
  Region.union sweepNode75 sweepPiece99 (by decide +kernel)

private theorem sweepNode77 : Region 9 10 0x12000002400012495fff000000 :=
  Region.union sweepPiece100 sweepPiece101 (by decide +kernel)

private theorem sweepNode78 : Region 9 10 0x80000012000002400012495fff000000 :=
  Region.union sweepNode77 sweepPiece102 (by decide +kernel)

private theorem sweepNode79 : Region 4 9 0x80000012000002400012495fff000000 :=
  Region.up (by decide) sweepNode76 sweepNode78 (by decide +kernel)

private theorem sweepNode80 : Region 4 9 0x8000001200000249249249ffffffe000 :=
  Region.union sweepNode79 sweepPiece91 (by decide +kernel)

private theorem sweepNode81 : Region 4 9 0x8000001209249249249249ffffffe000 :=
  Region.union sweepNode80 sweepPiece92 (by decide +kernel)

private theorem sweepNode82 : Region 4 9 0x8000249209249249249249ffffffe000 :=
  Region.union sweepNode81 sweepPiece93 (by decide +kernel)

private theorem sweepNode83 : Region 4 9 0x8049249209249249249249ffffffe000 :=
  Region.union sweepNode82 sweepPiece94 (by decide +kernel)

private theorem sweepNode84 : Region 4 9 0x48249249209249249249249ffffffe000 :=
  Region.union sweepNode83 sweepPiece95 (by decide +kernel)

private theorem sweepNode85 : Region 4 9 0x248249249209249249249249ffffffe000 :=
  Region.union sweepNode84 sweepPiece96 (by decide +kernel)

private theorem sweepNode86 : Region 5 9 0x2495fdb400000 :=
  Region.up (by decide) sweepPiece110 sweepPiece111 (by decide +kernel)

private theorem sweepNode87 : Region 5 9 0x9249249ffffffe000 :=
  Region.union sweepNode86 sweepPiece103 (by decide +kernel)

private theorem sweepNode88 : Region 5 9 0x1249249249249ffffffe000 :=
  Region.union sweepNode87 sweepPiece104 (by decide +kernel)

private theorem sweepNode89 : Region 5 9 0x9209249249249249ffffffe000 :=
  Region.union sweepNode88 sweepPiece105 (by decide +kernel)

private theorem sweepNode90 : Region 5 9 0x1249209249249249249ffffffe000 :=
  Region.union sweepNode89 sweepPiece106 (by decide +kernel)

private theorem sweepNode91 : Region 5 9 0x249249209249249249249ffffffe000 :=
  Region.union sweepNode90 sweepPiece107 (by decide +kernel)

private theorem sweepNode92 : Region 5 9 0x48249249209249249249249ffffffe000 :=
  Region.union sweepNode91 sweepPiece108 (by decide +kernel)

private theorem sweepNode93 : Region 5 9 0x248249249209249249249249ffffffe000 :=
  Region.union sweepNode92 sweepPiece109 (by decide +kernel)

private theorem sweepNode94 : Region 2 8 0x248249249209249249249249ffffffe000 :=
  Region.up (by decide) sweepNode85 sweepNode93 (by decide +kernel)

private theorem sweepNode95 : Region 2 8 0x249249249249249249249249fffffffc00 :=
  Region.union sweepNode94 sweepPiece87 (by decide +kernel)

private theorem sweepNode96 : Region 2 8 0x40249249249249249249249249fffffffc00 :=
  Region.union sweepNode95 sweepPiece88 (by decide +kernel)

private theorem sweepNode97 : Region 2 8 0x8040249249249249249249249249fffffffc00 :=
  Region.union sweepNode96 sweepPiece89 (by decide +kernel)

private theorem sweepNode98 : Region 2 8 0x100008040249249249249249249249249fffffffc00 :=
  Region.union sweepNode97 sweepPiece90 (by decide +kernel)

private theorem sweepNode99 : Region 6 9 0x495fdb400000 :=
  Region.up (by decide) sweepPiece123 sweepPiece124 (by decide +kernel)

private theorem sweepNode100 : Region 6 9 0x40049249fffffff000 :=
  Region.union sweepNode99 sweepPiece120 (by decide +kernel)

private theorem sweepNode101 : Region 6 9 0x1200001240049249fffffff000 :=
  Region.union sweepNode100 sweepPiece121 (by decide +kernel)

private theorem sweepNode102 : Region 6 9 0x8000001200001240049249fffffff000 :=
  Region.union sweepNode101 sweepPiece122 (by decide +kernel)

private theorem sweepNode103 : Region 7 9 0x480bcb400000 :=
  Region.up (by decide) sweepPiece128 sweepPiece129 (by decide +kernel)

private theorem sweepNode104 : Region 7 9 0x9249fffffff000 :=
  Region.union sweepNode103 sweepPiece125 (by decide +kernel)

private theorem sweepNode105 : Region 7 9 0x1200001240049249fffffff000 :=
  Region.union sweepNode104 sweepPiece126 (by decide +kernel)

private theorem sweepNode106 : Region 7 9 0x8000001200001240049249fffffff000 :=
  Region.union sweepNode105 sweepPiece127 (by decide +kernel)

private theorem sweepNode107 : Region 3 8 0x8000001200001240049249fffffff000 :=
  Region.up (by decide) sweepNode102 sweepNode106 (by decide +kernel)

private theorem sweepNode108 : Region 3 8 0x8000001201249249249249fffffffc00 :=
  Region.union sweepNode107 sweepPiece112 (by decide +kernel)

private theorem sweepNode109 : Region 3 8 0x8000049249249249249249fffffffc00 :=
  Region.union sweepNode108 sweepPiece113 (by decide +kernel)

private theorem sweepNode110 : Region 3 8 0x8009249249249249249249fffffffc00 :=
  Region.union sweepNode109 sweepPiece114 (by decide +kernel)

private theorem sweepNode111 : Region 3 8 0x8249249249249249249249fffffffc00 :=
  Region.union sweepNode110 sweepPiece115 (by decide +kernel)

private theorem sweepNode112 : Region 3 8 0x49249249249249249249249fffffffc00 :=
  Region.union sweepNode111 sweepPiece116 (by decide +kernel)

private theorem sweepNode113 : Region 3 8 0x40249249249249249249249249fffffffc00 :=
  Region.union sweepNode112 sweepPiece117 (by decide +kernel)

private theorem sweepNode114 : Region 3 8 0x8040249249249249249249249249fffffffc00 :=
  Region.union sweepNode113 sweepPiece118 (by decide +kernel)

private theorem sweepNode115 : Region 3 8 0x100008040249249249249249249249249fffffffc00 :=
  Region.union sweepNode114 sweepPiece119 (by decide +kernel)

private theorem sweepNode116 : Region 1 7 0x100008040249249249249249249249249fffffffc00 :=
  Region.up (by decide) sweepNode98 sweepNode115 (by decide +kernel)

private theorem sweepNode117 : Region 1 7 0x100008040249249249249249249249249ffffffff00 :=
  Region.union sweepNode116 sweepPiece80 (by decide +kernel)

private theorem sweepNode118 : Region 1 7 0x2000100008040249249249249249249249249ffffffff00 :=
  Region.union sweepNode117 sweepPiece81 (by decide +kernel)

private theorem sweepNode119 : Region 1 7 0x40002000100008040249249249249249249249249ffffffff00 :=
  Region.union sweepNode118 sweepPiece82 (by decide +kernel)

private theorem sweepNode120 : Region 1 7 0x800040002000100008040249249249249249249249249ffffffff00 :=
  Region.union sweepNode119 sweepPiece83 (by decide +kernel)

private theorem sweepNode121 : Region 1 7 0x10000800040002000100008040249249249249249249249249ffffffff00 :=
  Region.union sweepNode120 sweepPiece84 (by decide +kernel)

private theorem sweepNode122 : Region 1 7 0x200010000800040002000100008040249249249249249249249249ffffffff00 :=
  Region.union sweepNode121 sweepPiece85 (by decide +kernel)

private theorem sweepNode123 : Region 1 7 0x4000200010000800040002000100008040249249249249249249249249ffffffff00 :=
  Region.union sweepNode122 sweepPiece86 (by decide +kernel)

private theorem sweepNode124 : Region 0 6 0x4000200010000800040002000100008040249249249249249249249249ffffffff00 :=
  Region.up (by decide) sweepNode74 sweepNode123 (by decide +kernel)

private theorem sweepNode125 : Region 0 6 0x4000200010000800040002000100008040249249249249249249249249ffffffffc1 :=
  Region.union sweepNode124 sweepPiece3 (by decide +kernel)

private theorem sweepNode126 : Region 16 10 0x10091fffb20000 :=
  Region.union sweepPiece148 sweepPiece149 (by decide +kernel)

private theorem sweepNode127 : Region 17 10 0x10091fffb20000 :=
  Region.union sweepPiece150 sweepPiece151 (by decide +kernel)

private theorem sweepNode128 : Region 8 9 0x10091fffb20000 :=
  Region.up (by decide) sweepNode126 sweepNode127 (by decide +kernel)

private theorem sweepNode129 : Region 8 9 0x49249fffffff800 :=
  Region.union sweepNode128 sweepPiece144 (by decide +kernel)

private theorem sweepNode130 : Region 8 9 0x1248009249249fffffff800 :=
  Region.union sweepNode129 sweepPiece145 (by decide +kernel)

private theorem sweepNode131 : Region 8 9 0x9200001248009249249fffffff800 :=
  Region.union sweepNode130 sweepPiece146 (by decide +kernel)

private theorem sweepNode132 : Region 8 9 0x209200001248009249249fffffff800 :=
  Region.union sweepNode131 sweepPiece147 (by decide +kernel)

private theorem sweepNode133 : Region 9 9 0x100902bfa24000 :=
  Region.up (by decide) sweepPiece156 sweepPiece157 (by decide +kernel)

private theorem sweepNode134 : Region 9 9 0x1049fffffff800 :=
  Region.union sweepNode133 sweepPiece152 (by decide +kernel)

private theorem sweepNode135 : Region 9 9 0x1248009249249fffffff800 :=
  Region.union sweepNode134 sweepPiece153 (by decide +kernel)

private theorem sweepNode136 : Region 9 9 0x9200001248009249249fffffff800 :=
  Region.union sweepNode135 sweepPiece154 (by decide +kernel)

private theorem sweepNode137 : Region 9 9 0x209200001248009249249fffffff800 :=
  Region.union sweepNode136 sweepPiece155 (by decide +kernel)

private theorem sweepNode138 : Region 4 8 0x209200001248009249249fffffff800 :=
  Region.up (by decide) sweepNode132 sweepNode137 (by decide +kernel)

private theorem sweepNode139 : Region 4 8 0x209200049249249249249fffffffc00 :=
  Region.union sweepNode138 sweepPiece138 (by decide +kernel)

private theorem sweepNode140 : Region 4 8 0x209249249249249249249fffffffc00 :=
  Region.union sweepNode139 sweepPiece139 (by decide +kernel)

private theorem sweepNode141 : Region 4 8 0x1249249249249249249249fffffffc00 :=
  Region.union sweepNode140 sweepPiece140 (by decide +kernel)

private theorem sweepNode142 : Region 4 8 0x49249249249249249249249fffffffc00 :=
  Region.union sweepNode141 sweepPiece141 (by decide +kernel)

private theorem sweepNode143 : Region 4 8 0x40249249249249249249249249fffffffc00 :=
  Region.union sweepNode142 sweepPiece142 (by decide +kernel)

private theorem sweepNode144 : Region 4 8 0x8040249249249249249249249249fffffffc00 :=
  Region.union sweepNode143 sweepPiece143 (by decide +kernel)

private theorem sweepNode145 : Region 10 9 0x102b7a24000 :=
  Region.up (by decide) sweepPiece167 sweepPiece168 (by decide +kernel)

private theorem sweepNode146 : Region 10 9 0x49fffffff800 :=
  Region.union sweepNode145 sweepPiece165 (by decide +kernel)

private theorem sweepNode147 : Region 10 9 0x8000049249fffffff800 :=
  Region.union sweepNode146 sweepPiece166 (by decide +kernel)

private theorem sweepNode148 : Region 11 9 0x102b6b56000 :=
  Region.up (by decide) sweepPiece171 sweepPiece172 (by decide +kernel)

private theorem sweepNode149 : Region 11 9 0x1249fffffff800 :=
  Region.union sweepNode148 sweepPiece169 (by decide +kernel)

private theorem sweepNode150 : Region 11 9 0x8000049249fffffff800 :=
  Region.union sweepNode149 sweepPiece170 (by decide +kernel)

private theorem sweepNode151 : Region 5 8 0x8000049249fffffff800 :=
  Region.up (by decide) sweepNode147 sweepNode150 (by decide +kernel)

private theorem sweepNode152 : Region 5 8 0x249249249249fffffffc00 :=
  Region.union sweepNode151 sweepPiece158 (by decide +kernel)

private theorem sweepNode153 : Region 5 8 0x9249249249249249fffffffc00 :=
  Region.union sweepNode152 sweepPiece159 (by decide +kernel)

private theorem sweepNode154 : Region 5 8 0x1249249249249249249fffffffc00 :=
  Region.union sweepNode153 sweepPiece160 (by decide +kernel)

private theorem sweepNode155 : Region 5 8 0x249249249249249249249fffffffc00 :=
  Region.union sweepNode154 sweepPiece161 (by decide +kernel)

private theorem sweepNode156 : Region 5 8 0x49249249249249249249249fffffffc00 :=
  Region.union sweepNode155 sweepPiece162 (by decide +kernel)

private theorem sweepNode157 : Region 5 8 0x40249249249249249249249249fffffffc00 :=
  Region.union sweepNode156 sweepPiece163 (by decide +kernel)

private theorem sweepNode158 : Region 5 8 0x8040249249249249249249249249fffffffc00 :=
  Region.union sweepNode157 sweepPiece164 (by decide +kernel)

private theorem sweepNode159 : Region 2 7 0x8040249249249249249249249249fffffffc00 :=
  Region.up (by decide) sweepNode144 sweepNode158 (by decide +kernel)

private theorem sweepNode160 : Region 2 7 0x100008040249249249249249249249249ffffffff00 :=
  Region.union sweepNode159 sweepPiece135 (by decide +kernel)

private theorem sweepNode161 : Region 2 7 0x2000100008040249249249249249249249249ffffffff00 :=
  Region.union sweepNode160 sweepPiece136 (by decide +kernel)

private theorem sweepNode162 : Region 2 7 0x4000000000000000000002000100008040249249249249249249249249ffffffff00 :=
  Region.union sweepNode161 sweepPiece137 (by decide +kernel)

private theorem sweepNode163 : Region 12 9 0x10096b46000 :=
  Region.up (by decide) sweepPiece187 sweepPiece188 (by decide +kernel)

private theorem sweepNode164 : Region 12 9 0x49fffffff800 :=
  Region.union sweepNode163 sweepPiece185 (by decide +kernel)

private theorem sweepNode165 : Region 12 9 0x1049fffffff800 :=
  Region.union sweepNode164 sweepPiece186 (by decide +kernel)

private theorem sweepNode166 : Region 13 9 0x1294e000 :=
  Region.up (by decide) sweepPiece191 sweepPiece192 (by decide +kernel)

private theorem sweepNode167 : Region 13 9 0x9fffffff800 :=
  Region.union sweepNode166 sweepPiece189 (by decide +kernel)

private theorem sweepNode168 : Region 13 9 0x1049fffffff800 :=
  Region.union sweepNode167 sweepPiece190 (by decide +kernel)

private theorem sweepNode169 : Region 6 8 0x1049fffffff800 :=
  Region.up (by decide) sweepNode165 sweepNode168 (by decide +kernel)

private theorem sweepNode170 : Region 6 8 0x248049249249fffffffe00 :=
  Region.union sweepNode169 sweepPiece182 (by decide +kernel)

private theorem sweepNode171 : Region 6 8 0x9200001248049249249fffffffe00 :=
  Region.union sweepNode170 sweepPiece183 (by decide +kernel)

private theorem sweepNode172 : Region 6 8 0x209200001248049249249fffffffe00 :=
  Region.union sweepNode171 sweepPiece184 (by decide +kernel)

private theorem sweepNode173 : Region 14 9 0x16a800 :=
  Region.up (by decide) sweepPiece197 sweepPiece198 (by decide +kernel)

private theorem sweepNode174 : Region 14 9 0x1bffffff800 :=
  Region.union sweepNode173 sweepPiece195 (by decide +kernel)

private theorem sweepNode175 : Region 14 9 0x9bffffff800 :=
  Region.union sweepNode174 sweepPiece196 (by decide +kernel)

private theorem sweepNode176 : Region 15 9 0x16a800 :=
  Region.up (by decide) sweepPiece200 sweepPiece201 (by decide +kernel)

private theorem sweepNode177 : Region 15 9 0x9bffffff800 :=
  Region.union sweepNode176 sweepPiece199 (by decide +kernel)

private theorem sweepNode178 : Region 7 8 0x9bffffff800 :=
  Region.up (by decide) sweepNode175 sweepNode177 (by decide +kernel)

private theorem sweepNode179 : Region 7 8 0x248049249249fffffffe00 :=
  Region.union sweepNode178 sweepPiece193 (by decide +kernel)

private theorem sweepNode180 : Region 7 8 0x209200001248049249249fffffffe00 :=
  Region.union sweepNode179 sweepPiece194 (by decide +kernel)

private theorem sweepNode181 : Region 3 7 0x209200001248049249249fffffffe00 :=
  Region.up (by decide) sweepNode172 sweepNode180 (by decide +kernel)

private theorem sweepNode182 : Region 3 7 0x209200249249249249249ffffffff00 :=
  Region.union sweepNode181 sweepPiece173 (by decide +kernel)

private theorem sweepNode183 : Region 3 7 0x209249249249249249249ffffffff00 :=
  Region.union sweepNode182 sweepPiece174 (by decide +kernel)

private theorem sweepNode184 : Region 3 7 0x1249249249249249249249ffffffff00 :=
  Region.union sweepNode183 sweepPiece175 (by decide +kernel)

private theorem sweepNode185 : Region 3 7 0x49249249249249249249249ffffffff00 :=
  Region.union sweepNode184 sweepPiece176 (by decide +kernel)

private theorem sweepNode186 : Region 3 7 0x40249249249249249249249249ffffffff00 :=
  Region.union sweepNode185 sweepPiece177 (by decide +kernel)

private theorem sweepNode187 : Region 3 7 0x8040249249249249249249249249ffffffff00 :=
  Region.union sweepNode186 sweepPiece178 (by decide +kernel)

private theorem sweepNode188 : Region 3 7 0x100008040249249249249249249249249ffffffff00 :=
  Region.union sweepNode187 sweepPiece179 (by decide +kernel)

private theorem sweepNode189 : Region 3 7 0x2000100008040249249249249249249249249ffffffff00 :=
  Region.union sweepNode188 sweepPiece180 (by decide +kernel)

private theorem sweepNode190 : Region 3 7 0x4000000000000000000002000100008040249249249249249249249249ffffffff00 :=
  Region.union sweepNode189 sweepPiece181 (by decide +kernel)

private theorem sweepNode191 : Region 1 6 0x4000000000000000000002000100008040249249249249249249249249ffffffff00 :=
  Region.up (by decide) sweepNode162 sweepNode190 (by decide +kernel)

private theorem sweepNode192 : Region 1 6 0x4000000000000000000002000100008040249249249249249249249249ffffffffc1 :=
  Region.union sweepNode191 sweepPiece130 (by decide +kernel)

private theorem sweepNode193 : Region 1 6 0x4000000000000000040002000100008040249249249249249249249249ffffffffc1 :=
  Region.union sweepNode192 sweepPiece131 (by decide +kernel)

private theorem sweepNode194 : Region 1 6 0x4000000000000800040002000100008040249249249249249249249249ffffffffc1 :=
  Region.union sweepNode193 sweepPiece132 (by decide +kernel)

private theorem sweepNode195 : Region 1 6 0x4000000010000800040002000100008040249249249249249249249249ffffffffc1 :=
  Region.union sweepNode194 sweepPiece133 (by decide +kernel)

private theorem sweepNode196 : Region 1 6 0x4000200010000800040002000100008040249249249249249249249249ffffffffc1 :=
  Region.union sweepNode195 sweepPiece134 (by decide +kernel)

private theorem sweepNode197 : Region 0 5 0x4000200010000800040002000100008040249249249249249249249249ffffffffc1 :=
  Region.up (by decide) sweepNode125 sweepNode196 (by decide +kernel)

private theorem sweepNode198 : Region 0 5 0x4000200010000800040002000100008040249249249249249249249249fffffffff1 :=
  Region.union sweepNode197 sweepPiece2 (by decide +kernel)

private theorem sweepNode199 : Region 16 9 0x17b800 :=
  Region.up (by decide) sweepPiece221 sweepPiece222 (by decide +kernel)

private theorem sweepNode200 : Region 16 9 0x1ffffff800 :=
  Region.union sweepNode199 sweepPiece219 (by decide +kernel)

private theorem sweepNode201 : Region 16 9 0x497ffffff800 :=
  Region.union sweepNode200 sweepPiece220 (by decide +kernel)

private theorem sweepNode202 : Region 34 10 0x8000 :=
  Region.up (by decide) sweepPiece226 sweepPiece227 (by decide +kernel)

private theorem sweepNode203 : Region 34 10 0x6b800 :=
  Region.union sweepNode202 sweepPiece225 (by decide +kernel)

private theorem sweepNode204 : Region 17 9 0x6b800 :=
  Region.up (by decide) sweepNode203 sweepPiece228 (by decide +kernel)

private theorem sweepNode205 : Region 17 9 0x1ffffff800 :=
  Region.union sweepNode204 sweepPiece223 (by decide +kernel)

private theorem sweepNode206 : Region 17 9 0x497ffffff800 :=
  Region.union sweepNode205 sweepPiece224 (by decide +kernel)

private theorem sweepNode207 : Region 8 8 0x497ffffff800 :=
  Region.up (by decide) sweepNode201 sweepNode206 (by decide +kernel)

private theorem sweepNode208 : Region 8 8 0x48000249009249fffffffc00 :=
  Region.union sweepNode207 sweepPiece216 (by decide +kernel)

private theorem sweepNode209 : Region 8 8 0x240000248000249009249fffffffc00 :=
  Region.union sweepNode208 sweepPiece217 (by decide +kernel)

private theorem sweepNode210 : Region 8 8 0x1240000248000249009249fffffffc00 :=
  Region.union sweepNode209 sweepPiece218 (by decide +kernel)

private theorem sweepNode211 : Region 18 9 0x6f000 :=
  Region.up (by decide) sweepPiece233 sweepPiece234 (by decide +kernel)

private theorem sweepNode212 : Region 18 9 0x90ffffffc00 :=
  Region.union sweepNode211 sweepPiece232 (by decide +kernel)

private theorem sweepNode213 : Region 39 10 0x1000 :=
  Region.up (by decide) sweepPiece238 sweepPiece239 (by decide +kernel)

private theorem sweepNode214 : Region 39 10 0x2f000 :=
  Region.union sweepNode213 sweepPiece237 (by decide +kernel)

private theorem sweepNode215 : Region 19 9 0x2f000 :=
  Region.up (by decide) sweepPiece236 sweepNode214 (by decide +kernel)

private theorem sweepNode216 : Region 19 9 0x90ffffffc00 :=
  Region.union sweepNode215 sweepPiece235 (by decide +kernel)

private theorem sweepNode217 : Region 9 8 0x90ffffffc00 :=
  Region.up (by decide) sweepNode212 sweepNode216 (by decide +kernel)

private theorem sweepNode218 : Region 9 8 0x8000249009249fffffffc00 :=
  Region.union sweepNode217 sweepPiece229 (by decide +kernel)

private theorem sweepNode219 : Region 9 8 0x240000248000249009249fffffffc00 :=
  Region.union sweepNode218 sweepPiece230 (by decide +kernel)

private theorem sweepNode220 : Region 9 8 0x1240000248000249009249fffffffc00 :=
  Region.union sweepNode219 sweepPiece231 (by decide +kernel)

private theorem sweepNode221 : Region 4 7 0x1240000248000249009249fffffffc00 :=
  Region.up (by decide) sweepNode210 sweepNode220 (by decide +kernel)

private theorem sweepNode222 : Region 4 7 0x1240000249249249249249ffffffff00 :=
  Region.union sweepNode221 sweepPiece211 (by decide +kernel)

private theorem sweepNode223 : Region 4 7 0x1240249249249249249249ffffffff00 :=
  Region.union sweepNode222 sweepPiece212 (by decide +kernel)

private theorem sweepNode224 : Region 4 7 0x9249249249249249249249ffffffff00 :=
  Region.union sweepNode223 sweepPiece213 (by decide +kernel)

private theorem sweepNode225 : Region 4 7 0x249249249249249249249249ffffffff00 :=
  Region.union sweepNode224 sweepPiece214 (by decide +kernel)

private theorem sweepNode226 : Region 4 7 0x8000249249249249249249249249ffffffff00 :=
  Region.union sweepNode225 sweepPiece215 (by decide +kernel)

private theorem sweepNode227 : Region 40 10 0x1000 :=
  Region.up (by decide) sweepPiece249 sweepPiece250 (by decide +kernel)

private theorem sweepNode228 : Region 40 10 0x2f000 :=
  Region.union sweepNode227 sweepPiece248 (by decide +kernel)

private theorem sweepNode229 : Region 41 10 0x1000 :=
  Region.up (by decide) sweepPiece252 sweepPiece253 (by decide +kernel)

private theorem sweepNode230 : Region 41 10 0x2f000 :=
  Region.union sweepNode229 sweepPiece251 (by decide +kernel)

private theorem sweepNode231 : Region 20 9 0x2f000 :=
  Region.up (by decide) sweepNode228 sweepNode230 (by decide +kernel)

private theorem sweepNode232 : Region 20 9 0x9057ffffc00 :=
  Region.union sweepNode231 sweepPiece247 (by decide +kernel)

private theorem sweepNode233 : Region 42 10 0x1000 :=
  Region.up (by decide) sweepPiece256 sweepPiece257 (by decide +kernel)

private theorem sweepNode234 : Region 42 10 0x2f000 :=
  Region.union sweepNode233 sweepPiece255 (by decide +kernel)

private theorem sweepNode235 : Region 43 10 0x1000 :=
  Region.up (by decide) sweepPiece259 sweepPiece260 (by decide +kernel)

private theorem sweepNode236 : Region 43 10 0x2f000 :=
  Region.union sweepNode235 sweepPiece258 (by decide +kernel)

private theorem sweepNode237 : Region 21 9 0x2f000 :=
  Region.up (by decide) sweepNode234 sweepNode236 (by decide +kernel)

private theorem sweepNode238 : Region 21 9 0x9057ffffc00 :=
  Region.union sweepNode237 sweepPiece254 (by decide +kernel)

private theorem sweepNode239 : Region 10 8 0x9057ffffc00 :=
  Region.up (by decide) sweepNode232 sweepNode238 (by decide +kernel)

private theorem sweepNode240 : Region 10 8 0x1249fffffffc00 :=
  Region.union sweepNode239 sweepPiece246 (by decide +kernel)

private theorem sweepNode241 : Region 44 10 0x1000 :=
  Region.up (by decide) sweepPiece264 sweepPiece265 (by decide +kernel)

private theorem sweepNode242 : Region 44 10 0x2f000 :=
  Region.union sweepNode241 sweepPiece263 (by decide +kernel)

private theorem sweepNode243 : Region 45 10 0x1000 :=
  Region.up (by decide) sweepPiece267 sweepPiece268 (by decide +kernel)

private theorem sweepNode244 : Region 45 10 0x2f000 :=
  Region.union sweepNode243 sweepPiece266 (by decide +kernel)

private theorem sweepNode245 : Region 22 9 0x2f000 :=
  Region.up (by decide) sweepNode242 sweepNode244 (by decide +kernel)

private theorem sweepNode246 : Region 22 9 0x1012f7ffc00 :=
  Region.union sweepNode245 sweepPiece262 (by decide +kernel)

private theorem sweepNode247 : Region 46 10 0x1000 :=
  Region.up (by decide) sweepPiece271 sweepPiece272 (by decide +kernel)

private theorem sweepNode248 : Region 46 10 0xf000 :=
  Region.union sweepNode247 sweepPiece270 (by decide +kernel)

private theorem sweepNode249 : Region 47 10 0x1000 :=
  Region.up (by decide) sweepPiece274 sweepPiece275 (by decide +kernel)

private theorem sweepNode250 : Region 47 10 0xf000 :=
  Region.union sweepNode249 sweepPiece273 (by decide +kernel)

private theorem sweepNode251 : Region 23 9 0xf000 :=
  Region.up (by decide) sweepNode248 sweepNode250 (by decide +kernel)

private theorem sweepNode252 : Region 23 9 0x1012f7ffc00 :=
  Region.union sweepNode251 sweepPiece269 (by decide +kernel)

private theorem sweepNode253 : Region 11 8 0x1012f7ffc00 :=
  Region.up (by decide) sweepNode246 sweepNode252 (by decide +kernel)

private theorem sweepNode254 : Region 11 8 0x1249fffffffc00 :=
  Region.union sweepNode253 sweepPiece261 (by decide +kernel)

private theorem sweepNode255 : Region 5 7 0x1249fffffffc00 :=
  Region.up (by decide) sweepNode240 sweepNode254 (by decide +kernel)

private theorem sweepNode256 : Region 5 7 0x249249249249ffffffff00 :=
  Region.union sweepNode255 sweepPiece240 (by decide +kernel)

private theorem sweepNode257 : Region 5 7 0x49249249249249249ffffffff00 :=
  Region.union sweepNode256 sweepPiece241 (by decide +kernel)

private theorem sweepNode258 : Region 5 7 0x49249249249249249249ffffffff00 :=
  Region.union sweepNode257 sweepPiece242 (by decide +kernel)

private theorem sweepNode259 : Region 5 7 0x9249249249249249249249ffffffff00 :=
  Region.union sweepNode258 sweepPiece243 (by decide +kernel)

private theorem sweepNode260 : Region 5 7 0x249249249249249249249249ffffffff00 :=
  Region.union sweepNode259 sweepPiece244 (by decide +kernel)

private theorem sweepNode261 : Region 5 7 0x8000249249249249249249249249ffffffff00 :=
  Region.union sweepNode260 sweepPiece245 (by decide +kernel)

private theorem sweepNode262 : Region 2 6 0x8000249249249249249249249249ffffffff00 :=
  Region.up (by decide) sweepNode226 sweepNode261 (by decide +kernel)

private theorem sweepNode263 : Region 2 6 0x8040249249249249249249249249ffffffffc1 :=
  Region.union sweepNode262 sweepPiece203 (by decide +kernel)

private theorem sweepNode264 : Region 2 6 0x100008040249249249249249249249249ffffffffc1 :=
  Region.union sweepNode263 sweepPiece204 (by decide +kernel)

private theorem sweepNode265 : Region 2 6 0x2000100008040249249249249249249249249ffffffffc1 :=
  Region.union sweepNode264 sweepPiece205 (by decide +kernel)

private theorem sweepNode266 : Region 2 6 0x40002000100008040249249249249249249249249ffffffffc1 :=
  Region.union sweepNode265 sweepPiece206 (by decide +kernel)

private theorem sweepNode267 : Region 2 6 0x800040002000100008040249249249249249249249249ffffffffc1 :=
  Region.union sweepNode266 sweepPiece207 (by decide +kernel)

private theorem sweepNode268 : Region 2 6 0x10000800040002000100008040249249249249249249249249ffffffffc1 :=
  Region.union sweepNode267 sweepPiece208 (by decide +kernel)

private theorem sweepNode269 : Region 2 6 0x200010000800040002000100008040249249249249249249249249ffffffffc1 :=
  Region.union sweepNode268 sweepPiece209 (by decide +kernel)

private theorem sweepNode270 : Region 2 6 0x4000200010000800040002000100008040249249249249249249249249ffffffffc1 :=
  Region.union sweepNode269 sweepPiece210 (by decide +kernel)

private theorem sweepNode271 : Region 48 10 0x1000 :=
  Region.up (by decide) sweepPiece293 sweepPiece294 (by decide +kernel)

private theorem sweepNode272 : Region 48 10 0xf000 :=
  Region.union sweepNode271 sweepPiece292 (by decide +kernel)

private theorem sweepNode273 : Region 49 10 0x1000 :=
  Region.up (by decide) sweepPiece296 sweepPiece297 (by decide +kernel)

private theorem sweepNode274 : Region 49 10 0xf000 :=
  Region.union sweepNode273 sweepPiece295 (by decide +kernel)

private theorem sweepNode275 : Region 24 9 0xf000 :=
  Region.up (by decide) sweepNode272 sweepNode274 (by decide +kernel)

private theorem sweepNode276 : Region 24 9 0x257ffc00 :=
  Region.union sweepNode275 sweepPiece291 (by decide +kernel)

private theorem sweepNode277 : Region 50 10 0x1000 :=
  Region.up (by decide) sweepPiece300 sweepPiece301 (by decide +kernel)

private theorem sweepNode278 : Region 50 10 0xd000 :=
  Region.union sweepNode277 sweepPiece299 (by decide +kernel)

private theorem sweepNode279 : Region 51 10 0x1000 :=
  Region.up (by decide) sweepPiece303 sweepPiece304 (by decide +kernel)

private theorem sweepNode280 : Region 51 10 0xd000 :=
  Region.union sweepNode279 sweepPiece302 (by decide +kernel)

private theorem sweepNode281 : Region 25 9 0xd000 :=
  Region.up (by decide) sweepNode278 sweepNode280 (by decide +kernel)

private theorem sweepNode282 : Region 25 9 0x257ffc00 :=
  Region.union sweepNode281 sweepPiece298 (by decide +kernel)

private theorem sweepNode283 : Region 12 8 0x257ffc00 :=
  Region.up (by decide) sweepNode276 sweepNode282 (by decide +kernel)

private theorem sweepNode284 : Region 12 8 0x497ffffffe00 :=
  Region.union sweepNode283 sweepPiece290 (by decide +kernel)

private theorem sweepNode285 : Region 52 10 0x1000 :=
  Region.up (by decide) sweepPiece308 sweepPiece309 (by decide +kernel)

private theorem sweepNode286 : Region 52 10 0x5000 :=
  Region.union sweepNode285 sweepPiece307 (by decide +kernel)

private theorem sweepNode287 : Region 53 10 0x1000 :=
  Region.up (by decide) sweepPiece311 sweepPiece312 (by decide +kernel)

private theorem sweepNode288 : Region 53 10 0x5000 :=
  Region.union sweepNode287 sweepPiece310 (by decide +kernel)

private theorem sweepNode289 : Region 26 9 0x5000 :=
  Region.up (by decide) sweepNode286 sweepNode288 (by decide +kernel)

private theorem sweepNode290 : Region 26 9 0x2ffc00 :=
  Region.union sweepNode289 sweepPiece306 (by decide +kernel)

private theorem sweepNode291 : Region 54 10 0x1000 :=
  Region.up (by decide) sweepPiece315 sweepPiece316 (by decide +kernel)

private theorem sweepNode292 : Region 54 10 0x5000 :=
  Region.union sweepNode291 sweepPiece314 (by decide +kernel)

private theorem sweepNode293 : Region 55 10 0x1000 :=
  Region.up (by decide) sweepPiece318 sweepPiece319 (by decide +kernel)

private theorem sweepNode294 : Region 55 10 0x5000 :=
  Region.union sweepNode293 sweepPiece317 (by decide +kernel)

private theorem sweepNode295 : Region 27 9 0x5000 :=
  Region.up (by decide) sweepNode292 sweepNode294 (by decide +kernel)

private theorem sweepNode296 : Region 27 9 0x2ffc00 :=
  Region.union sweepNode295 sweepPiece313 (by decide +kernel)

private theorem sweepNode297 : Region 13 8 0x2ffc00 :=
  Region.up (by decide) sweepNode290 sweepNode296 (by decide +kernel)

private theorem sweepNode298 : Region 13 8 0x497ffffffe00 :=
  Region.union sweepNode297 sweepPiece305 (by decide +kernel)

private theorem sweepNode299 : Region 6 7 0x497ffffffe00 :=
  Region.up (by decide) sweepNode284 sweepNode298 (by decide +kernel)

private theorem sweepNode300 : Region 6 7 0x48001249249249ffffffff01 :=
  Region.union sweepNode299 sweepPiece288 (by decide +kernel)

private theorem sweepNode301 : Region 6 7 0x1240000248001249249249ffffffff01 :=
  Region.union sweepNode300 sweepPiece289 (by decide +kernel)

private theorem sweepNode302 : Region 56 10 0x1000 :=
  Region.up (by decide) sweepPiece325 sweepPiece326 (by decide +kernel)

private theorem sweepNode303 : Region 56 10 0x5000 :=
  Region.union sweepNode302 sweepPiece324 (by decide +kernel)

private theorem sweepNode304 : Region 57 10 0x1000 :=
  Region.up (by decide) sweepPiece328 sweepPiece329 (by decide +kernel)

private theorem sweepNode305 : Region 57 10 0x5000 :=
  Region.union sweepNode304 sweepPiece327 (by decide +kernel)

private theorem sweepNode306 : Region 28 9 0x5000 :=
  Region.up (by decide) sweepNode303 sweepNode305 (by decide +kernel)

private theorem sweepNode307 : Region 28 9 0x2ffc00 :=
  Region.union sweepNode306 sweepPiece323 (by decide +kernel)

private theorem sweepNode308 : Region 58 10 0x1000 :=
  Region.up (by decide) sweepPiece332 sweepPiece333 (by decide +kernel)

private theorem sweepNode309 : Region 58 10 0x5000 :=
  Region.union sweepNode308 sweepPiece331 (by decide +kernel)

private theorem sweepNode310 : Region 59 10 0x1000 :=
  Region.up (by decide) sweepPiece335 sweepPiece336 (by decide +kernel)

private theorem sweepNode311 : Region 59 10 0x5000 :=
  Region.union sweepNode310 sweepPiece334 (by decide +kernel)

private theorem sweepNode312 : Region 29 9 0x5000 :=
  Region.up (by decide) sweepNode309 sweepNode311 (by decide +kernel)

private theorem sweepNode313 : Region 29 9 0x2ffc00 :=
  Region.union sweepNode312 sweepPiece330 (by decide +kernel)

private theorem sweepNode314 : Region 14 8 0x2ffc00 :=
  Region.up (by decide) sweepNode307 sweepNode313 (by decide +kernel)

private theorem sweepNode315 : Region 14 8 0x90f7ffffe00 :=
  Region.union sweepNode314 sweepPiece322 (by decide +kernel)

private theorem sweepNode316 : Region 30 9 0x5000 :=
  Region.up (by decide) sweepPiece339 sweepPiece340 (by decide +kernel)

private theorem sweepNode317 : Region 30 9 0x2ff800 :=
  Region.union sweepNode316 sweepPiece338 (by decide +kernel)

private theorem sweepNode318 : Region 31 9 0x7000 :=
  Region.up (by decide) sweepPiece342 sweepPiece343 (by decide +kernel)

private theorem sweepNode319 : Region 31 9 0x2ff800 :=
  Region.union sweepNode318 sweepPiece341 (by decide +kernel)

private theorem sweepNode320 : Region 15 8 0x2ff800 :=
  Region.up (by decide) sweepNode317 sweepNode319 (by decide +kernel)

private theorem sweepNode321 : Region 15 8 0x90f7ffffe00 :=
  Region.union sweepNode320 sweepPiece337 (by decide +kernel)

private theorem sweepNode322 : Region 7 7 0x90f7ffffe00 :=
  Region.up (by decide) sweepNode315 sweepNode321 (by decide +kernel)

private theorem sweepNode323 : Region 7 7 0x48001249249249ffffffff01 :=
  Region.union sweepNode322 sweepPiece320 (by decide +kernel)

private theorem sweepNode324 : Region 7 7 0x1240000248001249249249ffffffff01 :=
  Region.union sweepNode323 sweepPiece321 (by decide +kernel)

private theorem sweepNode325 : Region 3 6 0x1240000248001249249249ffffffff01 :=
  Region.up (by decide) sweepNode301 sweepNode324 (by decide +kernel)

private theorem sweepNode326 : Region 3 6 0x1240001249249249249249ffffffffc1 :=
  Region.union sweepNode325 sweepPiece276 (by decide +kernel)

private theorem sweepNode327 : Region 3 6 0x1240249249249249249249ffffffffc1 :=
  Region.union sweepNode326 sweepPiece277 (by decide +kernel)

private theorem sweepNode328 : Region 3 6 0x9249249249249249249249ffffffffc1 :=
  Region.union sweepNode327 sweepPiece278 (by decide +kernel)

private theorem sweepNode329 : Region 3 6 0x249249249249249249249249ffffffffc1 :=
  Region.union sweepNode328 sweepPiece279 (by decide +kernel)

private theorem sweepNode330 : Region 3 6 0x8040249249249249249249249249ffffffffc1 :=
  Region.union sweepNode329 sweepPiece280 (by decide +kernel)

private theorem sweepNode331 : Region 3 6 0x100008040249249249249249249249249ffffffffc1 :=
  Region.union sweepNode330 sweepPiece281 (by decide +kernel)

private theorem sweepNode332 : Region 3 6 0x2000100008040249249249249249249249249ffffffffc1 :=
  Region.union sweepNode331 sweepPiece282 (by decide +kernel)

private theorem sweepNode333 : Region 3 6 0x40002000100008040249249249249249249249249ffffffffc1 :=
  Region.union sweepNode332 sweepPiece283 (by decide +kernel)

private theorem sweepNode334 : Region 3 6 0x800040002000100008040249249249249249249249249ffffffffc1 :=
  Region.union sweepNode333 sweepPiece284 (by decide +kernel)

private theorem sweepNode335 : Region 3 6 0x10000800040002000100008040249249249249249249249249ffffffffc1 :=
  Region.union sweepNode334 sweepPiece285 (by decide +kernel)

private theorem sweepNode336 : Region 3 6 0x200010000800040002000100008040249249249249249249249249ffffffffc1 :=
  Region.union sweepNode335 sweepPiece286 (by decide +kernel)

private theorem sweepNode337 : Region 3 6 0x4000200010000800040002000100008040249249249249249249249249ffffffffc1 :=
  Region.union sweepNode336 sweepPiece287 (by decide +kernel)

private theorem sweepNode338 : Region 1 5 0x4000200010000800040002000100008040249249249249249249249249ffffffffc1 :=
  Region.up (by decide) sweepNode270 sweepNode337 (by decide +kernel)

private theorem sweepNode339 : Region 1 5 0x4000200010000800040002000100008040249249249249249249249249fffffffff1 :=
  Region.union sweepNode338 sweepPiece202 (by decide +kernel)

private theorem sweepNode340 : Region 0 4 0x4000200010000800040002000100008040249249249249249249249249fffffffff1 :=
  Region.up (by decide) sweepNode198 sweepNode339 (by decide +kernel)

private theorem sweepNode341 : Region 0 4 0x4000200010000800040002000100008040249249249249249249249249fffffffffd :=
  Region.union sweepNode340 sweepPiece1 (by decide +kernel)

private theorem sweepNode342 : Region 32 9 0x17800 :=
  Region.up (by decide) sweepPiece361 sweepPiece362 (by decide +kernel)

private theorem sweepNode343 : Region 32 9 0xff800 :=
  Region.union sweepNode342 sweepPiece360 (by decide +kernel)

private theorem sweepNode344 : Region 33 9 0x17800 :=
  Region.up (by decide) sweepPiece364 sweepPiece365 (by decide +kernel)

private theorem sweepNode345 : Region 33 9 0xff800 :=
  Region.union sweepNode344 sweepPiece363 (by decide +kernel)

private theorem sweepNode346 : Region 16 8 0xff800 :=
  Region.up (by decide) sweepNode343 sweepNode345 (by decide +kernel)

private theorem sweepNode347 : Region 16 8 0xafffffe00 :=
  Region.union sweepNode346 sweepPiece359 (by decide +kernel)

private theorem sweepNode348 : Region 34 9 0x17000 :=
  Region.up (by decide) sweepPiece368 sweepPiece369 (by decide +kernel)

private theorem sweepNode349 : Region 34 9 0xff800 :=
  Region.union sweepNode348 sweepPiece367 (by decide +kernel)

private theorem sweepNode350 : Region 71 10 0x1000 :=
  Region.up (by decide) sweepPiece373 sweepPiece374 (by decide +kernel)

private theorem sweepNode351 : Region 71 10 0x7000 :=
  Region.union sweepNode350 sweepPiece372 (by decide +kernel)

private theorem sweepNode352 : Region 35 9 0x7000 :=
  Region.up (by decide) sweepPiece371 sweepNode351 (by decide +kernel)

private theorem sweepNode353 : Region 35 9 0xff800 :=
  Region.union sweepNode352 sweepPiece370 (by decide +kernel)

private theorem sweepNode354 : Region 17 8 0xff800 :=
  Region.up (by decide) sweepNode349 sweepNode353 (by decide +kernel)

private theorem sweepNode355 : Region 17 8 0xafffffe00 :=
  Region.union sweepNode354 sweepPiece366 (by decide +kernel)

private theorem sweepNode356 : Region 8 7 0xafffffe00 :=
  Region.up (by decide) sweepNode347 sweepNode355 (by decide +kernel)

private theorem sweepNode357 : Region 8 7 0x49249ffffffff01 :=
  Region.union sweepNode356 sweepPiece358 (by decide +kernel)

private theorem sweepNode358 : Region 36 9 0x7000 :=
  Region.up (by decide) sweepPiece378 sweepPiece379 (by decide +kernel)

private theorem sweepNode359 : Region 36 9 0x5f800 :=
  Region.union sweepNode358 sweepPiece377 (by decide +kernel)

private theorem sweepNode360 : Region 37 9 0x2000 :=
  Region.up (by decide) sweepPiece381 sweepPiece382 (by decide +kernel)

private theorem sweepNode361 : Region 37 9 0x5f800 :=
  Region.union sweepNode360 sweepPiece380 (by decide +kernel)

private theorem sweepNode362 : Region 18 8 0x5f800 :=
  Region.up (by decide) sweepNode359 sweepNode361 (by decide +kernel)

private theorem sweepNode363 : Region 18 8 0x5ffffe00 :=
  Region.union sweepNode362 sweepPiece376 (by decide +kernel)

private theorem sweepNode364 : Region 38 9 0x2000 :=
  Region.up (by decide) sweepPiece385 sweepPiece386 (by decide +kernel)

private theorem sweepNode365 : Region 38 9 0x1f800 :=
  Region.union sweepNode364 sweepPiece384 (by decide +kernel)

private theorem sweepNode366 : Region 39 9 0x2000 :=
  Region.up (by decide) sweepPiece388 sweepPiece389 (by decide +kernel)

private theorem sweepNode367 : Region 39 9 0x1f800 :=
  Region.union sweepNode366 sweepPiece387 (by decide +kernel)

private theorem sweepNode368 : Region 19 8 0x1f800 :=
  Region.up (by decide) sweepNode365 sweepNode367 (by decide +kernel)

private theorem sweepNode369 : Region 19 8 0x5ffffe00 :=
  Region.union sweepNode368 sweepPiece383 (by decide +kernel)

private theorem sweepNode370 : Region 9 7 0x5ffffe00 :=
  Region.up (by decide) sweepNode363 sweepNode369 (by decide +kernel)

private theorem sweepNode371 : Region 9 7 0x49249ffffffff01 :=
  Region.union sweepNode370 sweepPiece375 (by decide +kernel)

private theorem sweepNode372 : Region 4 6 0x49249ffffffff01 :=
  Region.up (by decide) sweepNode357 sweepNode371 (by decide +kernel)

private theorem sweepNode373 : Region 4 6 0x249249249249ffffffffc1 :=
  Region.union sweepNode372 sweepPiece352 (by decide +kernel)

private theorem sweepNode374 : Region 4 6 0x9249249249249249ffffffffc1 :=
  Region.union sweepNode373 sweepPiece353 (by decide +kernel)

private theorem sweepNode375 : Region 4 6 0x9249249249249249249ffffffffc1 :=
  Region.union sweepNode374 sweepPiece354 (by decide +kernel)

private theorem sweepNode376 : Region 4 6 0x9249249249249249249249ffffffffc1 :=
  Region.union sweepNode375 sweepPiece355 (by decide +kernel)

private theorem sweepNode377 : Region 4 6 0x40249249249249249249249249ffffffffc1 :=
  Region.union sweepNode376 sweepPiece356 (by decide +kernel)

private theorem sweepNode378 : Region 4 6 0x100008040249249249249249249249249ffffffffc1 :=
  Region.union sweepNode377 sweepPiece357 (by decide +kernel)

private theorem sweepNode379 : Region 40 9 0x2000 :=
  Region.up (by decide) sweepPiece397 sweepPiece398 (by decide +kernel)

private theorem sweepNode380 : Region 40 9 0x1f800 :=
  Region.union sweepNode379 sweepPiece396 (by decide +kernel)

private theorem sweepNode381 : Region 41 9 0x2000 :=
  Region.up (by decide) sweepPiece400 sweepPiece401 (by decide +kernel)

private theorem sweepNode382 : Region 41 9 0x1f800 :=
  Region.union sweepNode381 sweepPiece399 (by decide +kernel)

private theorem sweepNode383 : Region 20 8 0x1f800 :=
  Region.up (by decide) sweepNode380 sweepNode382 (by decide +kernel)

private theorem sweepNode384 : Region 20 8 0x2fffe00 :=
  Region.union sweepNode383 sweepPiece395 (by decide +kernel)

private theorem sweepNode385 : Region 42 9 0x2000 :=
  Region.up (by decide) sweepPiece404 sweepPiece405 (by decide +kernel)

private theorem sweepNode386 : Region 42 9 0x1f800 :=
  Region.union sweepNode385 sweepPiece403 (by decide +kernel)

private theorem sweepNode387 : Region 43 9 0x2000 :=
  Region.up (by decide) sweepPiece407 sweepPiece408 (by decide +kernel)

private theorem sweepNode388 : Region 43 9 0x1f800 :=
  Region.union sweepNode387 sweepPiece406 (by decide +kernel)

private theorem sweepNode389 : Region 21 8 0x1f800 :=
  Region.up (by decide) sweepNode386 sweepNode388 (by decide +kernel)

private theorem sweepNode390 : Region 21 8 0x2fffe00 :=
  Region.union sweepNode389 sweepPiece402 (by decide +kernel)

private theorem sweepNode391 : Region 10 7 0x2fffe00 :=
  Region.up (by decide) sweepNode384 sweepNode390 (by decide +kernel)

private theorem sweepNode392 : Region 10 7 0x249ffffffff01 :=
  Region.union sweepNode391 sweepPiece394 (by decide +kernel)

private theorem sweepNode393 : Region 44 9 0x2000 :=
  Region.up (by decide) sweepPiece412 sweepPiece413 (by decide +kernel)

private theorem sweepNode394 : Region 44 9 0xf800 :=
  Region.union sweepNode393 sweepPiece411 (by decide +kernel)

private theorem sweepNode395 : Region 45 9 0x2000 :=
  Region.up (by decide) sweepPiece415 sweepPiece416 (by decide +kernel)

private theorem sweepNode396 : Region 45 9 0xf800 :=
  Region.union sweepNode395 sweepPiece414 (by decide +kernel)

private theorem sweepNode397 : Region 22 8 0xf800 :=
  Region.up (by decide) sweepNode394 sweepNode396 (by decide +kernel)

private theorem sweepNode398 : Region 22 8 0x1ffc01 :=
  Region.union sweepNode397 sweepPiece410 (by decide +kernel)

private theorem sweepNode399 : Region 23 8 0xf000 :=
  Region.up (by decide) sweepPiece418 sweepPiece419 (by decide +kernel)

private theorem sweepNode400 : Region 23 8 0x1ffc01 :=
  Region.union sweepNode399 sweepPiece417 (by decide +kernel)

private theorem sweepNode401 : Region 11 7 0x1ffc01 :=
  Region.up (by decide) sweepNode398 sweepNode400 (by decide +kernel)

private theorem sweepNode402 : Region 11 7 0x249ffffffff01 :=
  Region.union sweepNode401 sweepPiece409 (by decide +kernel)

private theorem sweepNode403 : Region 5 6 0x249ffffffff01 :=
  Region.up (by decide) sweepNode392 sweepNode402 (by decide +kernel)

private theorem sweepNode404 : Region 5 6 0x249249249249249ffffffffc1 :=
  Region.union sweepNode403 sweepPiece390 (by decide +kernel)

private theorem sweepNode405 : Region 5 6 0x249249249249249249249ffffffffc1 :=
  Region.union sweepNode404 sweepPiece391 (by decide +kernel)

private theorem sweepNode406 : Region 5 6 0x40249249249249249249249249ffffffffc1 :=
  Region.union sweepNode405 sweepPiece392 (by decide +kernel)

private theorem sweepNode407 : Region 5 6 0x100008040249249249249249249249249ffffffffc1 :=
  Region.union sweepNode406 sweepPiece393 (by decide +kernel)

private theorem sweepNode408 : Region 2 5 0x100008040249249249249249249249249ffffffffc1 :=
  Region.up (by decide) sweepNode378 sweepNode407 (by decide +kernel)

private theorem sweepNode409 : Region 2 5 0x100008040249249249249249249249249fffffffff1 :=
  Region.union sweepNode408 sweepPiece345 (by decide +kernel)

private theorem sweepNode410 : Region 2 5 0x2000100008040249249249249249249249249fffffffff1 :=
  Region.union sweepNode409 sweepPiece346 (by decide +kernel)

private theorem sweepNode411 : Region 2 5 0x40002000100008040249249249249249249249249fffffffff1 :=
  Region.union sweepNode410 sweepPiece347 (by decide +kernel)

private theorem sweepNode412 : Region 2 5 0x800040002000100008040249249249249249249249249fffffffff1 :=
  Region.union sweepNode411 sweepPiece348 (by decide +kernel)

private theorem sweepNode413 : Region 2 5 0x10000800040002000100008040249249249249249249249249fffffffff1 :=
  Region.union sweepNode412 sweepPiece349 (by decide +kernel)

private theorem sweepNode414 : Region 2 5 0x200010000800040002000100008040249249249249249249249249fffffffff1 :=
  Region.union sweepNode413 sweepPiece350 (by decide +kernel)

private theorem sweepNode415 : Region 2 5 0x4000200010000800040002000100008040249249249249249249249249fffffffff1 :=
  Region.union sweepNode414 sweepPiece351 (by decide +kernel)

private theorem sweepNode416 : Region 24 8 0xf000 :=
  Region.up (by decide) sweepPiece436 sweepPiece437 (by decide +kernel)

private theorem sweepNode417 : Region 24 8 0x1ffc01 :=
  Region.union sweepNode416 sweepPiece435 (by decide +kernel)

private theorem sweepNode418 : Region 25 8 0xb000 :=
  Region.up (by decide) sweepPiece439 sweepPiece440 (by decide +kernel)

private theorem sweepNode419 : Region 25 8 0x1ffc01 :=
  Region.union sweepNode418 sweepPiece438 (by decide +kernel)

private theorem sweepNode420 : Region 12 7 0x1ffc01 :=
  Region.up (by decide) sweepNode417 sweepNode419 (by decide +kernel)

private theorem sweepNode421 : Region 12 7 0xaffffff01 :=
  Region.union sweepNode420 sweepPiece434 (by decide +kernel)

private theorem sweepNode422 : Region 26 8 0x3800 :=
  Region.up (by decide) sweepPiece443 sweepPiece444 (by decide +kernel)

private theorem sweepNode423 : Region 26 8 0xffc01 :=
  Region.union sweepNode422 sweepPiece442 (by decide +kernel)

private theorem sweepNode424 : Region 27 8 0x3801 :=
  Region.up (by decide) sweepPiece446 sweepPiece447 (by decide +kernel)

private theorem sweepNode425 : Region 27 8 0xffc01 :=
  Region.union sweepNode424 sweepPiece445 (by decide +kernel)

private theorem sweepNode426 : Region 13 7 0xffc01 :=
  Region.up (by decide) sweepNode423 sweepNode425 (by decide +kernel)

private theorem sweepNode427 : Region 13 7 0xaffffff01 :=
  Region.union sweepNode426 sweepPiece441 (by decide +kernel)

private theorem sweepNode428 : Region 6 6 0xaffffff01 :=
  Region.up (by decide) sweepNode421 sweepNode427 (by decide +kernel)

private theorem sweepNode429 : Region 6 6 0x1200249249ffffffffe1 :=
  Region.union sweepNode428 sweepPiece433 (by decide +kernel)

private theorem sweepNode430 : Region 28 8 0x2801 :=
  Region.up (by decide) sweepPiece451 sweepPiece452 (by decide +kernel)

private theorem sweepNode431 : Region 28 8 0x3f801 :=
  Region.union sweepNode430 sweepPiece450 (by decide +kernel)

private theorem sweepNode432 : Region 29 8 0x1 :=
  Region.up (by decide) sweepPiece454 sweepPiece455 (by decide +kernel)

private theorem sweepNode433 : Region 29 8 0x3f801 :=
  Region.union sweepNode432 sweepPiece453 (by decide +kernel)

private theorem sweepNode434 : Region 14 7 0x3f801 :=
  Region.up (by decide) sweepNode431 sweepNode433 (by decide +kernel)

private theorem sweepNode435 : Region 14 7 0xaffff01 :=
  Region.union sweepNode434 sweepPiece449 (by decide +kernel)

private theorem sweepNode436 : Region 60 9 0x1 :=
  Region.up (by decide) sweepPiece458 sweepPiece459 (by decide +kernel)

private theorem sweepNode437 : Region 123 10 0x1 :=
  Region.up (by decide) sweepPiece461 sweepPiece462 (by decide +kernel)

private theorem sweepNode438 : Region 61 9 0x1 :=
  Region.up (by decide) sweepPiece460 sweepNode437 (by decide +kernel)

private theorem sweepNode439 : Region 30 8 0x1 :=
  Region.up (by decide) sweepNode436 sweepNode438 (by decide +kernel)

private theorem sweepNode440 : Region 30 8 0x3f001 :=
  Region.union sweepNode439 sweepPiece457 (by decide +kernel)

private theorem sweepNode441 : Region 249 11 0x1 :=
  Region.up (by decide) sweepPiece465 sweepPiece466 (by decide +kernel)

private theorem sweepNode442 : Region 124 10 0x1 :=
  Region.up (by decide) sweepPiece464 sweepNode441 (by decide +kernel)

private theorem sweepNode443 : Region 501 12 0x1 :=
  Region.up (by decide) sweepPiece468 sweepPiece469 (by decide +kernel)

private theorem sweepNode444 : Region 250 11 0x1 :=
  Region.up (by decide) sweepPiece467 sweepNode443 (by decide +kernel)

private theorem sweepNode445 : Region 502 12 0x1 :=
  Region.up (by decide) sweepPiece470 sweepPiece471 (by decide +kernel)

private theorem sweepNode446 : Region 503 12 0x1 :=
  Region.up (by decide) sweepPiece472 sweepPiece473 (by decide +kernel)

private theorem sweepNode447 : Region 251 11 0x1 :=
  Region.up (by decide) sweepNode445 sweepNode446 (by decide +kernel)

private theorem sweepNode448 : Region 125 10 0x1 :=
  Region.up (by decide) sweepNode444 sweepNode447 (by decide +kernel)

private theorem sweepNode449 : Region 62 9 0x1 :=
  Region.up (by decide) sweepNode442 sweepNode448 (by decide +kernel)

private theorem sweepNode450 : Region 252 11 0x1 :=
  Region.up (by decide) sweepPiece474 sweepPiece475 (by decide +kernel)

private theorem sweepNode451 : Region 253 11 0x1 :=
  Region.up (by decide) sweepPiece476 sweepPiece477 (by decide +kernel)

private theorem sweepNode452 : Region 126 10 0x1 :=
  Region.up (by decide) sweepNode450 sweepNode451 (by decide +kernel)

private theorem sweepNode453 : Region 254 11 0x1 :=
  Region.up (by decide) sweepPiece478 sweepPiece479 (by decide +kernel)

private theorem sweepNode454 : Region 127 10 0x1 :=
  Region.up (by decide) sweepNode453 sweepPiece480 (by decide +kernel)

private theorem sweepNode455 : Region 63 9 0x1 :=
  Region.up (by decide) sweepNode452 sweepNode454 (by decide +kernel)

private theorem sweepNode456 : Region 31 8 0x1 :=
  Region.up (by decide) sweepNode449 sweepNode455 (by decide +kernel)

private theorem sweepNode457 : Region 31 8 0x3f001 :=
  Region.union sweepNode456 sweepPiece463 (by decide +kernel)

private theorem sweepNode458 : Region 15 7 0x3f001 :=
  Region.up (by decide) sweepNode440 sweepNode457 (by decide +kernel)

private theorem sweepNode459 : Region 15 7 0xaffff01 :=
  Region.union sweepNode458 sweepPiece456 (by decide +kernel)

private theorem sweepNode460 : Region 7 6 0xaffff01 :=
  Region.up (by decide) sweepNode435 sweepNode459 (by decide +kernel)

private theorem sweepNode461 : Region 7 6 0x1200249249ffffffffe1 :=
  Region.union sweepNode460 sweepPiece448 (by decide +kernel)

private theorem sweepNode462 : Region 3 5 0x1200249249ffffffffe1 :=
  Region.up (by decide) sweepNode429 sweepNode461 (by decide +kernel)

private theorem sweepNode463 : Region 3 5 0x9249249249249fffffffff1 :=
  Region.union sweepNode462 sweepPiece420 (by decide +kernel)

private theorem sweepNode464 : Region 3 5 0x9249249249249249fffffffff1 :=
  Region.union sweepNode463 sweepPiece421 (by decide +kernel)

private theorem sweepNode465 : Region 3 5 0x9249249249249249249fffffffff1 :=
  Region.union sweepNode464 sweepPiece422 (by decide +kernel)

private theorem sweepNode466 : Region 3 5 0x1249249249249249249249fffffffff1 :=
  Region.union sweepNode465 sweepPiece423 (by decide +kernel)

private theorem sweepNode467 : Region 3 5 0x249249249249249249249249fffffffff1 :=
  Region.union sweepNode466 sweepPiece424 (by decide +kernel)

private theorem sweepNode468 : Region 3 5 0x8040249249249249249249249249fffffffff1 :=
  Region.union sweepNode467 sweepPiece425 (by decide +kernel)

private theorem sweepNode469 : Region 3 5 0x100008040249249249249249249249249fffffffff1 :=
  Region.union sweepNode468 sweepPiece426 (by decide +kernel)

private theorem sweepNode470 : Region 3 5 0x2000100008040249249249249249249249249fffffffff1 :=
  Region.union sweepNode469 sweepPiece427 (by decide +kernel)

private theorem sweepNode471 : Region 3 5 0x40002000100008040249249249249249249249249fffffffff1 :=
  Region.union sweepNode470 sweepPiece428 (by decide +kernel)

private theorem sweepNode472 : Region 3 5 0x800040002000100008040249249249249249249249249fffffffff1 :=
  Region.union sweepNode471 sweepPiece429 (by decide +kernel)

private theorem sweepNode473 : Region 3 5 0x10000800040002000100008040249249249249249249249249fffffffff1 :=
  Region.union sweepNode472 sweepPiece430 (by decide +kernel)

private theorem sweepNode474 : Region 3 5 0x200010000800040002000100008040249249249249249249249249fffffffff1 :=
  Region.union sweepNode473 sweepPiece431 (by decide +kernel)

private theorem sweepNode475 : Region 3 5 0x4000200010000800040002000100008040249249249249249249249249fffffffff1 :=
  Region.union sweepNode474 sweepPiece432 (by decide +kernel)

private theorem sweepNode476 : Region 1 4 0x4000200010000800040002000100008040249249249249249249249249fffffffff1 :=
  Region.up (by decide) sweepNode415 sweepNode475 (by decide +kernel)

private theorem sweepNode477 : Region 1 4 0x4000200010000800040002000100008040249249249249249249249249fffffffffd :=
  Region.union sweepNode476 sweepPiece344 (by decide +kernel)

private theorem sweepNode478 : Region 0 3 0x4000200010000800040002000100008040249249249249249249249249fffffffffd :=
  Region.up (by decide) sweepNode341 sweepNode477 (by decide +kernel)

private theorem sweepNode479 : Region 0 3 0x4000200010000800040002000100008040249249249249249249249249ffffffffff :=
  Region.union sweepNode478 sweepPiece0 (by decide +kernel)

private theorem sweepNode480 : Region 128 10 0x1 :=
  Region.up (by decide) sweepPiece494 sweepPiece495 (by decide +kernel)

private theorem sweepNode481 : Region 129 10 0x1 :=
  Region.up (by decide) sweepPiece496 sweepPiece497 (by decide +kernel)

private theorem sweepNode482 : Region 64 9 0x1 :=
  Region.up (by decide) sweepNode480 sweepNode481 (by decide +kernel)

private theorem sweepNode483 : Region 65 9 0x1 :=
  Region.up (by decide) sweepPiece498 sweepPiece499 (by decide +kernel)

private theorem sweepNode484 : Region 32 8 0x1 :=
  Region.up (by decide) sweepNode482 sweepNode483 (by decide +kernel)

private theorem sweepNode485 : Region 32 8 0x2f001 :=
  Region.union sweepNode484 sweepPiece493 (by decide +kernel)

private theorem sweepNode486 : Region 66 9 0x1 :=
  Region.up (by decide) sweepPiece501 sweepPiece502 (by decide +kernel)

private theorem sweepNode487 : Region 67 9 0x1 :=
  Region.up (by decide) sweepPiece503 sweepPiece504 (by decide +kernel)

private theorem sweepNode488 : Region 33 8 0x1 :=
  Region.up (by decide) sweepNode486 sweepNode487 (by decide +kernel)

private theorem sweepNode489 : Region 33 8 0x2f001 :=
  Region.union sweepNode488 sweepPiece500 (by decide +kernel)

private theorem sweepNode490 : Region 16 7 0x2f001 :=
  Region.up (by decide) sweepNode485 sweepNode489 (by decide +kernel)

private theorem sweepNode491 : Region 16 7 0x7fff01 :=
  Region.union sweepNode490 sweepPiece492 (by decide +kernel)

private theorem sweepNode492 : Region 34 8 0x1 :=
  Region.up (by decide) sweepPiece507 sweepPiece508 (by decide +kernel)

private theorem sweepNode493 : Region 34 8 0xf001 :=
  Region.union sweepNode492 sweepPiece506 (by decide +kernel)

private theorem sweepNode494 : Region 35 8 0x1 :=
  Region.up (by decide) sweepPiece510 sweepPiece511 (by decide +kernel)

private theorem sweepNode495 : Region 35 8 0xf001 :=
  Region.union sweepNode494 sweepPiece509 (by decide +kernel)

private theorem sweepNode496 : Region 17 7 0xf001 :=
  Region.up (by decide) sweepNode493 sweepNode495 (by decide +kernel)

private theorem sweepNode497 : Region 17 7 0x7fff01 :=
  Region.union sweepNode496 sweepPiece505 (by decide +kernel)

private theorem sweepNode498 : Region 8 6 0x7fff01 :=
  Region.up (by decide) sweepNode491 sweepNode497 (by decide +kernel)

private theorem sweepNode499 : Region 8 6 0x49ffffffffe1 :=
  Region.union sweepNode498 sweepPiece491 (by decide +kernel)

private theorem sweepNode500 : Region 36 8 0x1 :=
  Region.up (by decide) sweepPiece515 sweepPiece516 (by decide +kernel)

private theorem sweepNode501 : Region 36 8 0xf001 :=
  Region.union sweepNode500 sweepPiece514 (by decide +kernel)

private theorem sweepNode502 : Region 18 7 0xf001 :=
  Region.up (by decide) sweepNode501 sweepPiece517 (by decide +kernel)

private theorem sweepNode503 : Region 18 7 0x3ffe01 :=
  Region.union sweepNode502 sweepPiece513 (by decide +kernel)

private theorem sweepNode504 : Region 19 7 0x4001 :=
  Region.up (by decide) sweepPiece519 sweepPiece520 (by decide +kernel)

private theorem sweepNode505 : Region 19 7 0x3ffe01 :=
  Region.union sweepNode504 sweepPiece518 (by decide +kernel)

private theorem sweepNode506 : Region 9 6 0x3ffe01 :=
  Region.up (by decide) sweepNode503 sweepNode505 (by decide +kernel)

private theorem sweepNode507 : Region 9 6 0x49ffffffffe1 :=
  Region.union sweepNode506 sweepPiece512 (by decide +kernel)

private theorem sweepNode508 : Region 4 5 0x49ffffffffe1 :=
  Region.up (by decide) sweepNode499 sweepNode507 (by decide +kernel)

private theorem sweepNode509 : Region 4 5 0x9249249249249fffffffff9 :=
  Region.union sweepNode508 sweepPiece483 (by decide +kernel)

private theorem sweepNode510 : Region 4 5 0x49249249249249249249fffffffff9 :=
  Region.union sweepNode509 sweepPiece484 (by decide +kernel)

private theorem sweepNode511 : Region 4 5 0x40249249249249249249249249fffffffff9 :=
  Region.union sweepNode510 sweepPiece485 (by decide +kernel)

private theorem sweepNode512 : Region 4 5 0x2000100008040249249249249249249249249fffffffff9 :=
  Region.union sweepNode511 sweepPiece486 (by decide +kernel)

private theorem sweepNode513 : Region 4 5 0x800040002000100008040249249249249249249249249fffffffff9 :=
  Region.union sweepNode512 sweepPiece487 (by decide +kernel)

private theorem sweepNode514 : Region 4 5 0x10000800040002000100008040249249249249249249249249fffffffff9 :=
  Region.union sweepNode513 sweepPiece488 (by decide +kernel)

private theorem sweepNode515 : Region 4 5 0x200010000800040002000100008040249249249249249249249249fffffffff9 :=
  Region.union sweepNode514 sweepPiece489 (by decide +kernel)

private theorem sweepNode516 : Region 4 5 0x4000200010000800040002000100008040249249249249249249249249fffffffff9 :=
  Region.union sweepNode515 sweepPiece490 (by decide +kernel)

private theorem sweepNode517 : Region 20 7 0x1 :=
  Region.up (by decide) sweepPiece529 sweepPiece530 (by decide +kernel)

private theorem sweepNode518 : Region 20 7 0xffc01 :=
  Region.union sweepNode517 sweepPiece528 (by decide +kernel)

private theorem sweepNode519 : Region 10 6 0xffc01 :=
  Region.up (by decide) sweepNode518 sweepPiece531 (by decide +kernel)

private theorem sweepNode520 : Region 10 6 0xbfffffe1 :=
  Region.union sweepNode519 sweepPiece527 (by decide +kernel)

private theorem sweepNode521 : Region 11 6 0x7fc01 :=
  Region.up (by decide) sweepPiece533 sweepPiece534 (by decide +kernel)

private theorem sweepNode522 : Region 11 6 0xbfffffe1 :=
  Region.union sweepNode521 sweepPiece532 (by decide +kernel)

private theorem sweepNode523 : Region 5 5 0xbfffffe1 :=
  Region.up (by decide) sweepNode520 sweepNode522 (by decide +kernel)

private theorem sweepNode524 : Region 5 5 0x1249249249249fffffffff9 :=
  Region.union sweepNode523 sweepPiece521 (by decide +kernel)

private theorem sweepNode525 : Region 5 5 0x249249249249249249249249fffffffff9 :=
  Region.union sweepNode524 sweepPiece522 (by decide +kernel)

private theorem sweepNode526 : Region 5 5 0x40002000100008040249249249249249249249249fffffffff9 :=
  Region.union sweepNode525 sweepPiece523 (by decide +kernel)

private theorem sweepNode527 : Region 5 5 0x10000800040002000100008040249249249249249249249249fffffffff9 :=
  Region.union sweepNode526 sweepPiece524 (by decide +kernel)

private theorem sweepNode528 : Region 5 5 0x200010000800040002000100008040249249249249249249249249fffffffff9 :=
  Region.union sweepNode527 sweepPiece525 (by decide +kernel)

private theorem sweepNode529 : Region 5 5 0x4000200010000800040002000100008040249249249249249249249249fffffffff9 :=
  Region.union sweepNode528 sweepPiece526 (by decide +kernel)

private theorem sweepNode530 : Region 2 4 0x4000200010000800040002000100008040249249249249249249249249fffffffff9 :=
  Region.up (by decide) sweepNode516 sweepNode529 (by decide +kernel)

private theorem sweepNode531 : Region 2 4 0x4000200010000800040002000100008040249249249249249249249249fffffffffd :=
  Region.union sweepNode530 sweepPiece482 (by decide +kernel)

private theorem sweepNode532 : Region 12 6 0x1f001 :=
  Region.up (by decide) sweepPiece549 sweepPiece550 (by decide +kernel)

private theorem sweepNode533 : Region 12 6 0xbffff1 :=
  Region.union sweepNode532 sweepPiece548 (by decide +kernel)

private theorem sweepNode534 : Region 13 6 0x7000 :=
  Region.up (by decide) sweepPiece552 sweepPiece553 (by decide +kernel)

private theorem sweepNode535 : Region 13 6 0xbffff1 :=
  Region.union sweepNode534 sweepPiece551 (by decide +kernel)

private theorem sweepNode536 : Region 6 5 0xbffff1 :=
  Region.up (by decide) sweepNode533 sweepNode535 (by decide +kernel)

private theorem sweepNode537 : Region 6 5 0x40009249249fffffffff9 :=
  Region.union sweepNode536 sweepPiece547 (by decide +kernel)

private theorem sweepNode538 : Region 14 6 0x1000 :=
  Region.up (by decide) sweepPiece556 sweepPiece557 (by decide +kernel)

private theorem sweepNode539 : Region 14 6 0x3fffb1 :=
  Region.union sweepNode538 sweepPiece555 (by decide +kernel)

private theorem sweepNode540 : Region 7 5 0x3fffb1 :=
  Region.up (by decide) sweepNode539 sweepPiece558 (by decide +kernel)

private theorem sweepNode541 : Region 7 5 0x40009249249fffffffff9 :=
  Region.union sweepNode540 sweepPiece554 (by decide +kernel)

private theorem sweepNode542 : Region 3 4 0x40009249249fffffffff9 :=
  Region.up (by decide) sweepNode537 sweepNode541 (by decide +kernel)

private theorem sweepNode543 : Region 3 4 0x49249249249249fffffffffd :=
  Region.union sweepNode542 sweepPiece535 (by decide +kernel)

private theorem sweepNode544 : Region 3 4 0x1249249249249249249fffffffffd :=
  Region.union sweepNode543 sweepPiece536 (by decide +kernel)

private theorem sweepNode545 : Region 3 4 0x249249249249249249249fffffffffd :=
  Region.union sweepNode544 sweepPiece537 (by decide +kernel)

private theorem sweepNode546 : Region 3 4 0x249249249249249249249249fffffffffd :=
  Region.union sweepNode545 sweepPiece538 (by decide +kernel)

private theorem sweepNode547 : Region 3 4 0x8040249249249249249249249249fffffffffd :=
  Region.union sweepNode546 sweepPiece539 (by decide +kernel)

private theorem sweepNode548 : Region 3 4 0x100008040249249249249249249249249fffffffffd :=
  Region.union sweepNode547 sweepPiece540 (by decide +kernel)

private theorem sweepNode549 : Region 3 4 0x2000100008040249249249249249249249249fffffffffd :=
  Region.union sweepNode548 sweepPiece541 (by decide +kernel)

private theorem sweepNode550 : Region 3 4 0x40002000100008040249249249249249249249249fffffffffd :=
  Region.union sweepNode549 sweepPiece542 (by decide +kernel)

private theorem sweepNode551 : Region 3 4 0x800040002000100008040249249249249249249249249fffffffffd :=
  Region.union sweepNode550 sweepPiece543 (by decide +kernel)

private theorem sweepNode552 : Region 3 4 0x10000800040002000100008040249249249249249249249249fffffffffd :=
  Region.union sweepNode551 sweepPiece544 (by decide +kernel)

private theorem sweepNode553 : Region 3 4 0x200010000800040002000100008040249249249249249249249249fffffffffd :=
  Region.union sweepNode552 sweepPiece545 (by decide +kernel)

private theorem sweepNode554 : Region 3 4 0x4000200010000800040002000100008040249249249249249249249249fffffffffd :=
  Region.union sweepNode553 sweepPiece546 (by decide +kernel)

private theorem sweepNode555 : Region 1 3 0x4000200010000800040002000100008040249249249249249249249249fffffffffd :=
  Region.up (by decide) sweepNode531 sweepNode554 (by decide +kernel)

private theorem sweepNode556 : Region 1 3 0x4000200010000800040002000100008040249249249249249249249249ffffffffff :=
  Region.union sweepNode555 sweepPiece481 (by decide +kernel)

private theorem sweepNode557 : Region 0 2 0x4000200010000800040002000100008040249249249249249249249249ffffffffff :=
  Region.up (by decide) sweepNode479 sweepNode556 (by decide +kernel)

private theorem sweepNode558 : Region 8 5 0x3ffff1 :=
  Region.up (by decide) sweepPiece566 sweepPiece567 (by decide +kernel)

private theorem sweepNode559 : Region 8 5 0x97ffffffffd :=
  Region.union sweepNode558 sweepPiece565 (by decide +kernel)

private theorem sweepNode560 : Region 9 5 0x7f841 :=
  Region.up (by decide) sweepPiece569 sweepPiece570 (by decide +kernel)

private theorem sweepNode561 : Region 9 5 0x97ffffffffd :=
  Region.union sweepNode560 sweepPiece568 (by decide +kernel)

private theorem sweepNode562 : Region 4 4 0x97ffffffffd :=
  Region.up (by decide) sweepNode559 sweepNode561 (by decide +kernel)

private theorem sweepNode563 : Region 4 4 0x9249249249249249ffffffffff :=
  Region.union sweepNode562 sweepPiece559 (by decide +kernel)

private theorem sweepNode564 : Region 4 4 0x40249249249249249249249249ffffffffff :=
  Region.union sweepNode563 sweepPiece560 (by decide +kernel)

private theorem sweepNode565 : Region 4 4 0x40002000100008040249249249249249249249249ffffffffff :=
  Region.union sweepNode564 sweepPiece561 (by decide +kernel)

private theorem sweepNode566 : Region 4 4 0x10000800040002000100008040249249249249249249249249ffffffffff :=
  Region.union sweepNode565 sweepPiece562 (by decide +kernel)

private theorem sweepNode567 : Region 4 4 0x200010000800040002000100008040249249249249249249249249ffffffffff :=
  Region.union sweepNode566 sweepPiece563 (by decide +kernel)

private theorem sweepNode568 : Region 4 4 0x4000200010000800040002000100008040249249249249249249249249ffffffffff :=
  Region.union sweepNode567 sweepPiece564 (by decide +kernel)

private theorem sweepNode569 : Region 10 5 0x7f859 :=
  Region.up (by decide) sweepPiece575 sweepPiece576 (by decide +kernel)

private theorem sweepNode570 : Region 10 5 0x3fffffd :=
  Region.union sweepNode569 sweepPiece574 (by decide +kernel)

private theorem sweepNode571 : Region 11 5 0x1d009 :=
  Region.up (by decide) sweepPiece578 sweepPiece579 (by decide +kernel)

private theorem sweepNode572 : Region 11 5 0x3fffffd :=
  Region.union sweepNode571 sweepPiece577 (by decide +kernel)

private theorem sweepNode573 : Region 5 4 0x3fffffd :=
  Region.up (by decide) sweepNode570 sweepNode572 (by decide +kernel)

private theorem sweepNode574 : Region 5 4 0x249249249249249249249249ffffffffff :=
  Region.union sweepNode573 sweepPiece571 (by decide +kernel)

private theorem sweepNode575 : Region 5 4 0x200010000800040002000100008040249249249249249249249249ffffffffff :=
  Region.union sweepNode574 sweepPiece572 (by decide +kernel)

private theorem sweepNode576 : Region 5 4 0x4000200010000800040002000100008040249249249249249249249249ffffffffff :=
  Region.union sweepNode575 sweepPiece573 (by decide +kernel)

private theorem sweepNode577 : Region 2 3 0x4000200010000800040002000100008040249249249249249249249249ffffffffff :=
  Region.up (by decide) sweepNode568 sweepNode576 (by decide +kernel)

private theorem sweepNode578 : Region 12 5 0x1e009 :=
  Region.up (by decide) sweepPiece583 sweepPiece584 (by decide +kernel)

private theorem sweepNode579 : Region 12 5 0x17ffffd :=
  Region.union sweepNode578 sweepPiece582 (by decide +kernel)

private theorem sweepNode580 : Region 13 5 0x1e009 :=
  Region.up (by decide) sweepPiece586 sweepPiece587 (by decide +kernel)

private theorem sweepNode581 : Region 13 5 0x17ffffd :=
  Region.union sweepNode580 sweepPiece585 (by decide +kernel)

private theorem sweepNode582 : Region 6 4 0x17ffffd :=
  Region.up (by decide) sweepNode579 sweepNode581 (by decide +kernel)

private theorem sweepNode583 : Region 6 4 0x800040002000100008040249249249249249249249249ffffffffff :=
  Region.union sweepNode582 sweepPiece580 (by decide +kernel)

private theorem sweepNode584 : Region 6 4 0x4000200010000800040002000100008040249249249249249249249249ffffffffff :=
  Region.union sweepNode583 sweepPiece581 (by decide +kernel)

private theorem sweepNode585 : Region 14 5 0x1 :=
  Region.up (by decide) sweepPiece590 sweepPiece591 (by decide +kernel)

private theorem sweepNode586 : Region 14 5 0xffffd :=
  Region.union sweepNode585 sweepPiece589 (by decide +kernel)

private theorem sweepNode587 : Region 15 5 0x1 :=
  Region.up (by decide) sweepPiece593 sweepPiece594 (by decide +kernel)

private theorem sweepNode588 : Region 15 5 0xffffd :=
  Region.union sweepNode587 sweepPiece592 (by decide +kernel)

private theorem sweepNode589 : Region 7 4 0xffffd :=
  Region.up (by decide) sweepNode586 sweepNode588 (by decide +kernel)

private theorem sweepNode590 : Region 7 4 0x4000200010000800040002000100008040249249249249249249249249ffffffffff :=
  Region.union sweepNode589 sweepPiece588 (by decide +kernel)

private theorem sweepNode591 : Region 3 3 0x4000200010000800040002000100008040249249249249249249249249ffffffffff :=
  Region.up (by decide) sweepNode584 sweepNode590 (by decide +kernel)

private theorem sweepNode592 : Region 1 2 0x4000200010000800040002000100008040249249249249249249249249ffffffffff :=
  Region.up (by decide) sweepNode577 sweepNode591 (by decide +kernel)

private theorem sweepNode593 : Region 0 1 0x4000200010000800040002000100008040249249249249249249249249ffffffffff :=
  Region.up (by decide) sweepNode557 sweepNode592 (by decide +kernel)

theorem checked_sweep : Sweep := Region.sweep sweepNode593

theorem arc_cover : ArcCover := Sweep.cover ArcInteger.Low.low_checked checked_sweep

open CollatzPosDens

theorem primitive_short_arc {s : ℕ} {θ : ℝ} (hθ : |θ| ≤ 0.25)
    (x : ResidueGroup s) (hx : IsUnit x) :
    ‖Five.Marked.dft s x (fun n => Complex.exp (Complex.I * θ) ^ n)‖ ≤
      5.65 / localWeight (min 180 (s+4)) := arc_cover.short_arc hθ x hx

end CollatzLocal.Narrow.Trace
end
