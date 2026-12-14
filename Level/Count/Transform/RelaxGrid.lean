module

public import Level.Count.Transform.RelaxBounds
public import Level.Count.Power.PowerBound

/-!
# Seven scalar moment blocks and the cover above depth 285

All blocks use the existing signed orbit for degree fifteen. The
rectangles cover the admissible large skips through depth 1157.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Relax.Tile
noncomputable section

set_option maxRecDepth 8000

def block115 : Block :=
  ⟨115, (fun i => [
    20259370019,
    905095349421,
    14141847593577,
    536516171785813,
    4619952022612052,
    30636974405871263,
    161815848268746450,
    695339209987794965,
    2463134758116936690,
    7243295744671442189,
    17708482828384853596,
    35831140779558538488,
    59258213165975687985,
    78077111317188461278,
    77709982672479921564,
    50847104342846744021].getD i 0),
  (fun i => [
    492633483436415167304816344,
    274260117086629426774575281,
    92288859654483122212771741,
    108513517152285988936601078,
    37805104809276131418233137,
    12541940005324085837548085,
    3957658237786068039201505,
    1184151016070779496424468,
    334284037569417647258985,
    88414424521636606691227,
    21698476299007322825346,
    4874468594321650196447,
    982467301983826879856,
    172076206243306780356,
    24698450476383659629,
    2516454225351759908].getD i 0),
  (fun i => [
    46405393299877346194460372042844773804,
    846429683636683014365070897,
    2009087682666957938257915,
    79030953002579272437053].getD i 0)⟩

def block175 : Block :=
  ⟨175, (fun i => [
    16882054712,
    930242472341,
    18142604424860,
    857215161086024,
    9187672442233417,
    75892749803306205,
    499915188202800186,
    2682965541952308106,
    11888289971255247063,
    43800713754757375212,
    134389211082280238033,
    341842040340470354262,
    711960741642667297637,
    1183452102917247442392,
    1488727645397054438558,
    1233454399873255200269].getD i 0),
  (fun i => [
    4533213211964744985766874501,
    2046173294290521405746879557,
    551616675919270968886606519,
    520784919363080431663058169,
    145768603969018048913104012,
    38823250126264452544304254,
    9823010242250995385610077,
    2353262113172001078260437,
    531087412578960317050894,
    112113972422186201613322,
    21924402894067285138896,
    3917815913733382584058,
    627035596812520440712,
    87051339845760733492,
    9885823500812625034,
    795451578628170079].getD i 0),
  (fun i => [
    698152818360810302557825924626685177506081223,
    49768443371457450135209098803,
    5077963893275291094252031,
    36829562940139428746143].getD i 0)⟩

def block230 : Block :=
  ⟨230, (fun i => [
    15490217115,
    971355722467,
    21883422886731,
    1193228236272954,
    14738632804886418,
    140275252979183189,
    1064979268119284197,
    6590928782024620564,
    33697800186493874369,
    143351187368350633052,
    508188576601491510246,
    1494650448479191887308,
    3602015564358080636938,
    6933368306165543219406,
    10107590264901007950091,
    9712577579059667520892].getD i 0),
  (fun i => [
    37448131671091760456600019709,
    14853078772537818533779652182,
    3466394414365538125167590118,
    2835834829832913883248505013,
    688760939462664702297356737,
    159208895334586360467231932,
    34950708647807466888331903,
    7260975807440990805699088,
    1420169096201961207329632,
    259654494666642945829200,
    43946418904076273387950,
    6791818506740402611397,
    939417981933670506794,
    112625851021863288784,
    11036635205602897753,
    765699840599305120].getD i 0),
  (fun i => [
    3240799190583460256007173105729921271183785266754710,
    2859344472615476964257822069192,
    16484462751890813097623398,
    25382082824227487734763].getD i 0)⟩

def block265 : Block :=
  ⟨265, (fun i => [
    14932193451,
    998011902534,
    24218580039835,
    1422808349246862,
    18916425122605566,
    193717097489583732,
    1582473347864830292,
    10539410907219707729,
    58001578053323475553,
    265654403202675897517,
    1014229029246083463144,
    3213439945630290114454,
    8344953704631903868789,
    17314190139737661773778,
    27215708011749297573344,
    28207038620148332418921].getD i 0),
  (fun i => [
    146658404135976360896043492664,
    54576033548078296255430704686,
    11824627140483234499411489462,
    8978441381029911259537924240,
    2025953838109760209144950196,
    435234525344581536528584398,
    88798092651153126258893651,
    17142263802413148725494861,
    3114904251872133542817943,
    528960232797173632827195,
    83129516653335903997093,
    11926099360460192181056,
    1530817523057351368548,
    170264095835481903300,
    15474177779944340627,
    995356064260364379].getD i 0),
  (fun i => [
    59168940838400846699820903052385354718049076147249210135,
    40752314952772415705941996217392,
    37932889647827165609098772,
    21787803720917271576000].getD i 0)⟩

def block285 : Block :=
  ⟨285, (fun i => [
    14680249677,
    1012792640424,
    25527564940524,
    1558434862136308,
    21518910691747286,
    228810989385688477,
    1940686317277539326,
    13420424551927276905,
    76693498474530045165,
    364796888543594574425,
    1446562494324956556253,
    4760948184488600953221,
    12844781128423540285804,
    27691319167498889729624,
    45233517379649340283059,
    48725825656192645858599].getD i 0),
  (fun i => [
    321657417396425077814912404462,
    115961440871379025941567096807,
    24189293942612364798387884968,
    17674826191451976948275067760,
    3840119843453200285522725718,
    794531030145084958857076466,
    156128126328832966967839622,
    29027839044090180134245571,
    5079516928362267062685489,
    830587452974770013372312,
    125675476737673592499030,
    17356877822385348067058,
    2144455794424214502838,
    229550405189975547641,
    20075358474283351478,
    1242433643377749337].getD i 0),
  (fun i => [
    16264745758143759433712545544713520226414904561706191201122,
    189472063118833036289568954916263,
    62311532242042836097101869,
    20373761925299432011218].getD i 0)⟩

def block360 : Block :=
  ⟨360, (fun i => [
    14003449560,
    1063861004526,
    30232022033232,
    2088760089617200,
    32582574717499934,
    390921776728717195,
    3739868903371389919,
    29171522039887338450,
    188069156051309348971,
    1009452048695078100833,
    4518315493576072930775,
    16791108469504335611111,
    51169300247304488443918,
    124646394472311455892757,
    230149939788509382402474,
    280342526636715187625788].getD i 0),
  (fun i => [
    6268885840497302950257311599739,
    2052332060704153135788982896266,
    379720257087668392068144016080,
    245162265435668950585211472864,
    47149603120264643209640226994,
    8645622289780209082952659180,
    1506185606042463244858599528,
    248267717729126492639440275,
    38508957830128574874396430,
    5580192459885058115291070,
    748013730172553300280206,
    91492200729725865076540,
    10007663834510602859950,
    948069921544680302075,
    73351868870965609150,
    4014595622614663074].getD i 0),
  (fun i => [
    23685264916179306073410125273229260722685080281061519872080720226467,
    65485016916719494490417552517208072,
    439364209884889484290307953,
    17373450190679556608068].getD i 0)⟩

def block400 : Block :=
  ⟨400, (fun i => [
    13754135438,
    1088060898434,
    32593561635768,
    2381433601158813,
    39259780026682575,
    497452309944528681,
    5024406874885878013,
    41373333757372765312,
    281592682488172372960,
    1595738821283640255410,
    7541647685669720477751,
    29595844991451937401902,
    95252238900587338756164,
    245084354947614219336573,
    478051878224720086006789,
    615235467391326784681720].getD i 0),
  (fun i => [
    30916559590537360483549740328244,
    9720271149087447707794776685645,
    1706075336721508938753608695295,
    1041604321007481185768909353269,
    189546008215550412868953738921,
    32910443403665761843173756735,
    5430616488712100176347386858,
    847925874280322407458769324,
    124582499403497084241760107,
    17099055595328969424575034,
    2170795663600186284079504,
    251438490424165595271900,
    26041503672667273836841,
    2335627411307762525251,
    171059060913183440716,
    8861117376044713311].getD i 0),
  (fun i => [
    1854875142292353283246713233035925641232242214127447202768510953886998322,
    1536526556597793670243375193567349793,
    1300308277387120272128951586,
    16669399161967509370808].getD i 0)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
-- The certificate compares four integer moments across sixteen signed rows.
theorem ready115 : block115.fee.Ready :=
  Block.sound (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
-- The certificate compares four integer moments across sixteen signed rows.
theorem ready175 : block175.fee.Ready :=
  Block.sound (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
-- The certificate compares four integer moments across sixteen signed rows.
theorem ready230 : block230.fee.Ready :=
  Block.sound (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
-- The certificate compares four integer moments across sixteen signed rows.
theorem ready265 : block265.fee.Ready :=
  Block.sound (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
-- The certificate compares four integer moments across sixteen signed rows.
theorem ready285 : block285.fee.Ready :=
  Block.sound (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
-- The certificate compares four integer moments across sixteen signed rows.
theorem ready360 : block360.fee.Ready :=
  Block.sound (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
-- The certificate compares four integer moments across sixteen signed rows.
theorem ready400 : block400.fee.Ready :=
  Block.sound (by decide +kernel)

private theorem cell000 (h : block175.fee.Ready) : Defended 286 313 324 353 :=
  leaf h ⟨286, 313, 324, 353, 268713, 145, 162500, 89, 66381115⟩ (by decide +kernel)

private theorem cell001 (h : block175.fee.Ready) : Defended 286 299 354 368 :=
  leaf h ⟨286, 299, 354, 368, 207890, 145, 162500, 107, 69943697⟩ (by decide +kernel)

private theorem cell002 (h : block230.fee.Ready) : Defended 286 299 369 383 :=
  leaf h ⟨286, 299, 369, 383, 207890, 145, 162500, 82, 77185051⟩ (by decide +kernel)

private theorem cell003 (h : block175.fee.Ready) : Defended 300 313 354 383 :=
  leaf h ⟨300, 313, 354, 383, 268713, 145, 162500, 107, 69800424⟩ (by decide +kernel)

private theorem cell004 (h : block175.fee.Ready) : Defended 314 340 324 383 :=
  leaf h ⟨314, 340, 324, 383, 440794, 145, 162500, 89, 71211613⟩ (by decide +kernel)

private theorem cell005 (h : block230.fee.Ready) : Defended 286 313 384 413 :=
  leaf h ⟨286, 313, 384, 413, 268713, 145, 162500, 91, 262201880⟩ (by decide +kernel)

private theorem cell006 (h : block230.fee.Ready) : Defended 286 299 414 428 :=
  leaf h ⟨286, 299, 414, 428, 207890, 145, 162500, 110, 355947708⟩ (by decide +kernel)

private theorem cell007 (h : block265.fee.Ready) : Defended 286 299 429 442 :=
  leaf h ⟨286, 299, 429, 442, 207890, 145, 162500, 98, 558116324⟩ (by decide +kernel)

private theorem cell008 (h : block230.fee.Ready) : Defended 300 313 414 442 :=
  leaf h ⟨300, 313, 414, 442, 268713, 145, 162500, 110, 277500820⟩ (by decide +kernel)

private theorem cell009 (h : block230.fee.Ready) : Defended 314 340 384 442 :=
  leaf h ⟨314, 340, 384, 442, 440794, 145, 162500, 91, 184010522⟩ (by decide +kernel)

private theorem cell010 (h : block115.fee.Ready) : Defended 341 394 324 383 :=
  leaf h ⟨341, 394, 324, 383, 1186128, 145, 162500, 127, 157973752⟩ (by decide +kernel)

private theorem cell011 (h : block175.fee.Ready) : Defended 341 394 384 442 :=
  leaf h ⟨341, 394, 384, 442, 1186128, 145, 162500, 126, 211881086⟩ (by decide +kernel)

private theorem cell012 (h : block265.fee.Ready) : Defended 286 292 443 450 :=
  leaf h ⟨286, 292, 443, 450, 182855, 145, 162500, 106, 720330535⟩ (by decide +kernel)

private theorem cell013 (h : block265.fee.Ready) : Defended 286 286 451 452 :=
  leaf h ⟨286, 286, 451, 452, 163810, 145, 162500, 111, 725529827⟩ (by decide +kernel)

private theorem cell014 (h : block265.fee.Ready) : Defended 287 287 451 452 :=
  leaf h ⟨287, 287, 451, 452, 166841, 145, 162500, 111, 660736064⟩ (by decide +kernel)

private theorem cell015 (h : block265.fee.Ready) : Defended 286 287 453 454 :=
  leaf h ⟨287, 287, 453, 453, 166841, 145, 162500, 113, 699981728⟩ (by decide +kernel)

private theorem cell016 (h : block265.fee.Ready) : Defended 288 289 451 454 :=
  leaf h ⟨288, 289, 451, 454, 173071, 145, 162500, 111, 689158352⟩ (by decide +kernel)

private theorem cell017 (h : block265.fee.Ready) : Defended 286 288 455 456 :=
  leaf h ⟨288, 288, 455, 455, 169927, 145, 162500, 114, 717358076⟩ (by decide +kernel)

private theorem cell018 (h : block265.fee.Ready) : Defended 289 289 455 456 :=
  leaf h ⟨289, 289, 455, 456, 173071, 145, 162500, 114, 693043020⟩ (by decide +kernel)

private theorem cell019 (h : block265.fee.Ready) : Defended 286 289 457 457 :=
  leaf h ⟨289, 289, 457, 457, 173071, 145, 162500, 115, 735308959⟩ (by decide +kernel)

private theorem cell020 (h : block265.fee.Ready) : Defended 290 292 451 457 :=
  leaf h ⟨290, 292, 451, 457, 182855, 145, 162500, 111, 695809441⟩ (by decide +kernel)

private theorem cell021 (h : block265.fee.Ready) : Defended 293 299 443 457 :=
  leaf h ⟨293, 299, 443, 457, 207890, 145, 162500, 106, 594018425⟩ (by decide +kernel)

private theorem cell022 (h : block265.fee.Ready) : Defended 286 290 458 459 :=
  leaf h ⟨290, 290, 458, 458, 176273, 145, 162500, 116, 709965093⟩ (by decide +kernel)

private theorem cell023 (h : block265.fee.Ready) : Defended 291 291 458 459 :=
  leaf h ⟨291, 291, 458, 459, 179534, 145, 162500, 116, 686775197⟩ (by decide +kernel)

private theorem cell024 (h : block265.fee.Ready) : Defended 286 291 460 560 :=
  leaf h ⟨291, 291, 460, 460, 179534, 145, 162500, 117, 727427729⟩ (by decide +kernel)

private theorem cell025 (h : block265.fee.Ready) : Defended 292 292 458 560 :=
  leaf h ⟨292, 292, 458, 461, 182855, 145, 162500, 116, 703279357⟩ (by decide +kernel)

private theorem cell026 (h : block265.fee.Ready) : Defended 293 294 458 461 :=
  leaf h ⟨293, 294, 458, 461, 189683, 145, 162500, 116, 657725159⟩ (by decide +kernel)

private theorem cell027 (h : block265.fee.Ready) : Defended 293 294 462 463 :=
  leaf h ⟨293, 294, 462, 463, 189683, 145, 162500, 118, 733624301⟩ (by decide +kernel)

private theorem cell028 (h : block265.fee.Ready) : Defended 293 294 464 560 :=
  leaf h ⟨294, 294, 464, 464, 189683, 145, 162500, 119, 697245174⟩ (by decide +kernel)

private theorem cell029 (h : block265.fee.Ready) : Defended 295 299 458 465 :=
  leaf h ⟨295, 299, 458, 465, 207890, 145, 162500, 116, 727451525⟩ (by decide +kernel)

private theorem cell030 (h : block265.fee.Ready) : Defended 295 296 466 467 :=
  leaf h ⟨295, 296, 466, 467, 196766, 145, 162500, 121, 769958210⟩ (by decide +kernel)

private theorem cell031 (h : block265.fee.Ready) : Defended 295 296 468 560 :=
  leaf h ⟨296, 296, 468, 468, 196766, 145, 162500, 122, 730991894⟩ (by decide +kernel)

private theorem cell032 (h : block265.fee.Ready) : Defended 297 297 466 560 :=
  leaf h ⟨297, 297, 466, 469, 200407, 145, 162500, 121, 708062746⟩ (by decide +kernel)

private theorem cell033 (h : block265.fee.Ready) : Defended 298 299 466 560 :=
  leaf h ⟨298, 299, 466, 472, 207890, 145, 162500, 121, 781059115⟩ (by decide +kernel)

private theorem cell034 (h : block265.fee.Ready) : Defended 300 313 443 469 :=
  leaf h ⟨300, 313, 443, 469, 268713, 145, 162500, 106, 715570075⟩ (by decide +kernel)

private theorem cell035 (h : block265.fee.Ready) : Defended 300 303 470 473 :=
  leaf h ⟨300, 303, 470, 473, 223706, 145, 162500, 123, 721098352⟩ (by decide +kernel)

private theorem cell036 (h : block265.fee.Ready) : Defended 300 301 474 475 :=
  leaf h ⟨300, 301, 474, 475, 215653, 145, 162500, 126, 773882716⟩ (by decide +kernel)

private theorem cell037 (h : block265.fee.Ready) : Defended 300 301 476 477 :=
  leaf h ⟨301, 301, 476, 476, 215653, 145, 162500, 127, 736097035⟩ (by decide +kernel)

private theorem cell038 (h : block265.fee.Ready) : Defended 302 303 474 477 :=
  leaf h ⟨302, 303, 474, 477, 223706, 145, 162500, 126, 727421783⟩ (by decide +kernel)

private theorem cell039 (h : block265.fee.Ready) : Defended 304 306 470 477 :=
  leaf h ⟨304, 306, 470, 477, 236353, 145, 162500, 123, 636799287⟩ (by decide +kernel)

private theorem cell040 (h : block265.fee.Ready) : Defended 300 304 478 481 :=
  leaf h ⟨303, 304, 478, 480, 227845, 145, 162500, 128, 785648601⟩ (by decide +kernel)

private theorem cell041 (h : block265.fee.Ready) : Defended 305 306 478 481 :=
  leaf h ⟨305, 306, 478, 481, 236353, 145, 162500, 128, 702919526⟩ (by decide +kernel)

private theorem cell042 (h : block265.fee.Ready) : Defended 300 306 482 483 :=
  leaf h ⟨305, 306, 482, 483, 236353, 145, 162500, 131, 779431758⟩ (by decide +kernel)

private theorem cell043 (h : block265.fee.Ready) : Defended 300 306 484 560 :=
  leaf h ⟨306, 306, 484, 484, 236353, 145, 162500, 132, 742620930⟩ (by decide +kernel)

private theorem cell044 (h : block265.fee.Ready) : Defended 307 313 470 482 :=
  leaf h ⟨307, 313, 470, 482, 268713, 145, 162500, 123, 697825771⟩ (by decide +kernel)

private theorem cell045 (h : block265.fee.Ready) : Defended 307 310 483 486 :=
  leaf h ⟨307, 310, 483, 486, 254335, 145, 162500, 131, 802742646⟩ (by decide +kernel)

private theorem cell046 (h : block265.fee.Ready) : Defended 307 309 487 489 :=
  leaf h ⟨308, 309, 487, 488, 249715, 145, 162500, 134, 791837338⟩ (by decide +kernel)

private theorem cell047 (h : block265.fee.Ready) : Defended 310 310 487 489 :=
  leaf h ⟨310, 310, 487, 489, 254335, 145, 162500, 134, 698857943⟩ (by decide +kernel)

private theorem cell048 (h : block265.fee.Ready) : Defended 311 313 483 489 :=
  leaf h ⟨311, 313, 483, 489, 268713, 145, 162500, 131, 674676541⟩ (by decide +kernel)

private theorem cell049 (h : block285.fee.Ready) : Defended 307 311 490 560 :=
  leaf h ⟨310, 311, 490, 491, 259040, 145, 162500, 123, 740107863⟩ (by decide +kernel)

private theorem cell050 (h : block285.fee.Ready) : Defended 312 313 490 560 :=
  leaf h ⟨312, 313, 490, 495, 268713, 145, 162500, 123, 774398087⟩ (by decide +kernel)

private theorem cell051 (h : block230.fee.Ready) : Defended 314 327 443 466 :=
  leaf h ⟨314, 327, 443, 466, 347330, 145, 162500, 128, 316835959⟩ (by decide +kernel)

private theorem cell052 (h : block265.fee.Ready) : Defended 314 327 467 490 :=
  leaf h ⟨314, 327, 467, 490, 347330, 145, 162500, 121, 707148418⟩ (by decide +kernel)

private theorem cell053 (h : block230.fee.Ready) : Defended 328 340 443 490 :=
  leaf h ⟨328, 340, 443, 490, 440794, 145, 162500, 128, 356100889⟩ (by decide +kernel)

private theorem cell054 (h : block265.fee.Ready) : Defended 314 320 491 497 :=
  leaf h ⟨314, 320, 491, 497, 305503, 145, 162500, 136, 852011989⟩ (by decide +kernel)

private theorem cell055 (h : block285.fee.Ready) : Defended 314 316 498 504 :=
  leaf h ⟨315, 316, 498, 499, 283904, 145, 162500, 128, 748563317⟩ (by decide +kernel)

private theorem cell056 (h : block285.fee.Ready) : Defended 317 317 498 504 :=
  leaf h ⟨317, 317, 498, 501, 289156, 145, 162500, 128, 697505154⟩ (by decide +kernel)

private theorem cell057 (h : block285.fee.Ready) : Defended 318 320 498 504 :=
  leaf h ⟨318, 320, 498, 504, 305503, 145, 162500, 128, 775648053⟩ (by decide +kernel)

private theorem cell058 (h : block265.fee.Ready) : Defended 321 327 491 504 :=
  leaf h ⟨321, 327, 491, 504, 347330, 145, 162500, 136, 718371828⟩ (by decide +kernel)

private theorem cell059 (h : block285.fee.Ready) : Defended 314 321 505 560 :=
  leaf h ⟨320, 321, 505, 507, 311155, 145, 162500, 133, 758173441⟩ (by decide +kernel)

private theorem cell060 (h : block285.fee.Ready) : Defended 322 323 505 560 :=
  leaf h ⟨322, 323, 505, 510, 322774, 145, 162500, 133, 755171032⟩ (by decide +kernel)

private theorem cell061 (h : block285.fee.Ready) : Defended 324 327 505 511 :=
  leaf h ⟨324, 327, 505, 511, 347330, 145, 162500, 133, 713445991⟩ (by decide +kernel)

private theorem cell062 (h : block285.fee.Ready) : Defended 324 325 512 560 :=
  leaf h ⟨324, 325, 512, 514, 334827, 145, 162500, 137, 788680508⟩ (by decide +kernel)

private theorem cell063 (h : block285.fee.Ready) : Defended 326 327 512 560 :=
  leaf h ⟨326, 327, 512, 517, 347330, 145, 162500, 137, 785630821⟩ (by decide +kernel)

private theorem cell064 (h : block265.fee.Ready) : Defended 328 340 491 514 :=
  leaf h ⟨328, 340, 491, 514, 440794, 145, 162500, 136, 782926902⟩ (by decide +kernel)

private theorem cell065 (h : block285.fee.Ready) : Defended 328 331 515 521 :=
  leaf h ⟨328, 331, 515, 521, 373755, 145, 162500, 139, 851094599⟩ (by decide +kernel)

private theorem cell066 (h : block285.fee.Ready) : Defended 332 334 515 521 :=
  leaf h ⟨332, 334, 515, 521, 394884, 145, 162500, 139, 640992667⟩ (by decide +kernel)

private theorem cell067 (h : block285.fee.Ready) : Defended 328 332 522 560 :=
  leaf h ⟨330, 332, 522, 525, 380669, 145, 162500, 143, 872975018⟩ (by decide +kernel)

private theorem cell068 (h : block285.fee.Ready) : Defended 333 334 522 560 :=
  leaf h ⟨333, 334, 522, 528, 394884, 145, 162500, 143, 795213959⟩ (by decide +kernel)

private theorem cell069 (h : block285.fee.Ready) : Defended 335 340 515 526 :=
  leaf h ⟨335, 340, 515, 526, 440794, 145, 162500, 139, 691001734⟩ (by decide +kernel)

private theorem cell070 (h : block285.fee.Ready) : Defended 335 340 527 532 :=
  leaf h ⟨335, 340, 527, 532, 440794, 145, 162500, 146, 892886270⟩ (by decide +kernel)

private theorem cell071 (h : block285.fee.Ready) : Defended 335 338 533 560 :=
  leaf h ⟨337, 338, 533, 534, 424927, 145, 162500, 150, 791700123⟩ (by decide +kernel)

private theorem cell072 (h : block285.fee.Ready) : Defended 339 340 533 560 :=
  leaf h ⟨339, 340, 533, 537, 440794, 145, 162500, 150, 790339380⟩ (by decide +kernel)

private theorem cell073 (h : block230.fee.Ready) : Defended 341 394 443 501 :=
  leaf h ⟨341, 394, 443, 501, 1186128, 145, 162500, 128, 594264193⟩ (by decide +kernel)

private theorem cell074 (h : block265.fee.Ready) : Defended 341 354 502 531 :=
  leaf h ⟨341, 354, 502, 531, 569758, 145, 162500, 143, 724397382⟩ (by decide +kernel)

private theorem cell075 (h : block230.fee.Ready) : Defended 355 367 502 531 :=
  leaf h ⟨355, 367, 502, 531, 723075, 145, 162500, 166, 392554310⟩ (by decide +kernel)

private theorem cell076 (h : block285.fee.Ready) : Defended 341 347 532 539 :=
  leaf h ⟨341, 347, 532, 539, 501145, 145, 162500, 150, 829105888⟩ (by decide +kernel)

private theorem cell077 (h : block285.fee.Ready) : Defended 341 344 540 546 :=
  leaf h ⟨342, 344, 540, 544, 474329, 145, 162500, 155, 895971269⟩ (by decide +kernel)

private theorem cell078 (h : block285.fee.Ready) : Defended 345 347 540 546 :=
  leaf h ⟨345, 347, 540, 546, 501145, 145, 162500, 155, 802214015⟩ (by decide +kernel)

private theorem cell079 (h : block285.fee.Ready) : Defended 348 354 532 546 :=
  leaf h ⟨348, 354, 532, 546, 569758, 145, 162500, 150, 719853799⟩ (by decide +kernel)

private theorem cell080 (h : block285.fee.Ready) : Defended 341 348 547 560 :=
  leaf h ⟨346, 348, 547, 550, 510416, 145, 162500, 159, 892121590⟩ (by decide +kernel)

private theorem cell081 (h : block285.fee.Ready) : Defended 349 350 547 560 :=
  leaf h ⟨349, 350, 547, 553, 529476, 145, 162500, 159, 820133310⟩ (by decide +kernel)

private theorem cell082 (h : block285.fee.Ready) : Defended 351 354 547 553 :=
  leaf h ⟨351, 354, 547, 553, 569758, 145, 162500, 159, 752952030⟩ (by decide +kernel)

private theorem cell083 (h : block285.fee.Ready) : Defended 351 354 554 557 :=
  leaf h ⟨351, 354, 554, 557, 569758, 145, 162500, 164, 886516003⟩ (by decide +kernel)

private theorem cell084 (h : block285.fee.Ready) : Defended 351 354 558 560 :=
  leaf h ⟨353, 354, 558, 560, 569758, 145, 162500, 166, 854028032⟩ (by decide +kernel)

private theorem cell085 (h : block265.fee.Ready) : Defended 355 367 532 546 :=
  leaf h ⟨355, 367, 532, 546, 723075, 145, 162500, 162, 578292108⟩ (by decide +kernel)

private theorem cell086 (h : block285.fee.Ready) : Defended 355 367 547 560 :=
  leaf h ⟨355, 367, 547, 560, 723075, 145, 162500, 159, 925137913⟩ (by decide +kernel)

private theorem cell087 (h : block230.fee.Ready) : Defended 368 394 502 560 :=
  leaf h ⟨368, 394, 502, 560, 1186128, 145, 162500, 166, 721337874⟩ (by decide +kernel)

private theorem cell088 (h : block115.fee.Ready) : Defended 395 449 324 442 :=
  leaf h ⟨395, 449, 324, 442, 2722240, 145, 162500, 127, 248736827⟩ (by decide +kernel)

private theorem cell089 (h : block115.fee.Ready) : Defended 450 463 324 353 :=
  leaf h ⟨450, 463, 324, 353, 2939429, 145, 162500, 127, 144232657⟩ (by decide +kernel)

private theorem cell090 (h : block115.fee.Ready) : Defended 464 476 324 338 :=
  leaf h ⟨464, 476, 324, 338, 3150126, 296, 196765, 126, 140529395⟩ (by decide +kernel)

private theorem cell091 (h : block115.fee.Ready) : Defended 464 476 339 353 :=
  leaf h ⟨464, 476, 339, 353, 3150126, 286, 163809, 136, 146098201⟩ (by decide +kernel)

private theorem cell092 (h : block115.fee.Ready) : Defended 450 476 354 383 :=
  leaf h ⟨450, 476, 354, 383, 3150126, 145, 162500, 145, 167206610⟩ (by decide +kernel)

private theorem cell093 (h : block115.fee.Ready) : Defended 477 503 324 353 :=
  leaf h ⟨477, 503, 324, 353, 3616017, 299, 207889, 126, 159190024⟩ (by decide +kernel)

private theorem cell094 (h : block115.fee.Ready) : Defended 477 503 354 383 :=
  leaf h ⟨477, 503, 354, 383, 3616017, 145, 162500, 145, 172052533⟩ (by decide +kernel)

private theorem cell095 (h : block115.fee.Ready) : Defended 450 503 384 442 :=
  leaf h ⟨450, 503, 384, 442, 3616017, 145, 162500, 164, 225287851⟩ (by decide +kernel)

private theorem cell096 (h : block175.fee.Ready) : Defended 395 449 443 501 :=
  leaf h ⟨395, 449, 443, 501, 2722240, 145, 162500, 163, 254795631⟩ (by decide +kernel)

private theorem cell097 (h : block230.fee.Ready) : Defended 395 449 502 560 :=
  leaf h ⟨395, 449, 502, 560, 2722240, 145, 162500, 166, 448807439⟩ (by decide +kernel)

private theorem cell098 (h : block115.fee.Ready) : Defended 450 503 443 560 :=
  leaf h ⟨450, 503, 443, 560, 3616017, 145, 162500, 202, 368793837⟩ (by decide +kernel)

private theorem cell099 (h : block285.fee.Ready) : Defended 286 357 561 1832 :=
  leaf h ⟨355, 357, 561, 564, 601968, 145, 162500, 168, 906363147⟩ (by decide +kernel)

private theorem cell100 (h : block285.fee.Ready) : Defended 358 359 561 1832 :=
  leaf h ⟨358, 359, 561, 568, 624447, 145, 162500, 168, 871120087⟩ (by decide +kernel)

private theorem cell101 (h : block285.fee.Ready) : Defended 360 364 561 568 :=
  leaf h ⟨360, 364, 561, 568, 684385, 145, 162500, 168, 816539756⟩ (by decide +kernel)

private theorem cell102 (h : block285.fee.Ready) : Defended 360 362 569 1832 :=
  leaf h ⟨360, 362, 569, 572, 659749, 145, 162500, 173, 924286802⟩ (by decide +kernel)

private theorem cell103 (h : block285.fee.Ready) : Defended 363 364 569 1832 :=
  leaf h ⟨363, 364, 569, 575, 684385, 145, 162500, 173, 854203791⟩ (by decide +kernel)

private theorem cell104 (h : block285.fee.Ready) : Defended 365 373 561 575 :=
  leaf h ⟨365, 373, 561, 575, 807142, 145, 162500, 168, 864475237⟩ (by decide +kernel)

private theorem cell105 (h : block285.fee.Ready) : Defended 365 367 576 1832 :=
  leaf h ⟨365, 367, 576, 580, 723075, 145, 162500, 177, 943262831⟩ (by decide +kernel)

private theorem cell106 (h : block285.fee.Ready) : Defended 368 369 576 1832 :=
  leaf h ⟨368, 369, 576, 583, 750077, 145, 162500, 177, 872974494⟩ (by decide +kernel)

private theorem cell107 (h : block285.fee.Ready) : Defended 370 373 576 583 :=
  leaf h ⟨370, 373, 576, 583, 807142, 145, 162500, 177, 807441347⟩ (by decide +kernel)

private theorem cell108 (h : block285.fee.Ready) : Defended 370 373 584 587 :=
  leaf h ⟨370, 373, 584, 587, 807142, 145, 162500, 182, 942878441⟩ (by decide +kernel)

private theorem cell109 (h : block285.fee.Ready) : Defended 370 373 588 1832 :=
  leaf h ⟨372, 373, 588, 590, 807142, 145, 162500, 185, 909812653⟩ (by decide +kernel)

private theorem cell110 (h : block285.fee.Ready) : Defended 374 383 561 590 :=
  leaf h ⟨374, 383, 561, 590, 969527, 145, 162500, 168, 939864964⟩ (by decide +kernel)

private theorem cell111 (h : block285.fee.Ready) : Defended 384 392 561 590 :=
  leaf h ⟨384, 392, 561, 590, 1143429, 145, 162500, 168, 553268212⟩ (by decide +kernel)

private theorem cell112 (h : block360.fee.Ready) : Defended 374 376 591 1832 :=
  leaf h ⟨374, 376, 591, 594, 852772, 145, 162500, 139, 810820696⟩ (by decide +kernel)

private theorem cell113 (h : block285.fee.Ready) : Defended 377 378 591 1832 :=
  leaf h ⟨377, 378, 591, 598, 884616, 145, 162500, 187, 930624765⟩ (by decide +kernel)

private theorem cell114 (h : block285.fee.Ready) : Defended 379 383 591 598 :=
  leaf h ⟨379, 383, 591, 598, 969527, 145, 162500, 187, 878629752⟩ (by decide +kernel)

private theorem cell115 (h : block360.fee.Ready) : Defended 379 381 599 1832 :=
  leaf h ⟨379, 381, 599, 602, 934626, 145, 162500, 144, 829021031⟩ (by decide +kernel)

private theorem cell116 (h : block360.fee.Ready) : Defended 382 383 599 1832 :=
  leaf h ⟨382, 383, 599, 606, 969527, 145, 162500, 144, 800061696⟩ (by decide +kernel)

private theorem cell117 (h : block285.fee.Ready) : Defended 384 392 591 605 :=
  leaf h ⟨384, 392, 591, 605, 1143429, 145, 162500, 187, 934149541⟩ (by decide +kernel)

private theorem cell118 (h : block360.fee.Ready) : Defended 384 386 606 1832 :=
  leaf h ⟨384, 386, 606, 610, 1024338, 145, 162500, 149, 848114925⟩ (by decide +kernel)

private theorem cell119 (h : block360.fee.Ready) : Defended 387 388 606 1832 :=
  leaf h ⟨387, 388, 606, 613, 1062589, 145, 162500, 149, 788568292⟩ (by decide +kernel)

private theorem cell120 (h : block360.fee.Ready) : Defended 389 392 606 613 :=
  leaf h ⟨389, 392, 606, 613, 1143429, 145, 162500, 149, 733212910⟩ (by decide +kernel)

private theorem cell121 (h : block360.fee.Ready) : Defended 389 392 614 617 :=
  leaf h ⟨389, 392, 614, 617, 1143429, 145, 162500, 154, 851281084⟩ (by decide +kernel)

private theorem cell122 (h : block360.fee.Ready) : Defended 389 392 618 1832 :=
  leaf h ⟨391, 392, 618, 620, 1143429, 145, 162500, 156, 822389521⟩ (by decide +kernel)

private theorem cell123 (h : block265.fee.Ready) : Defended 393 411 561 590 :=
  leaf h ⟨393, 411, 561, 590, 1619828, 145, 162500, 181, 491247367⟩ (by decide +kernel)

private theorem cell124 (h : block285.fee.Ready) : Defended 393 402 591 605 :=
  leaf h ⟨393, 402, 591, 605, 1373472, 145, 162500, 187, 609966786⟩ (by decide +kernel)

private theorem cell125 (h : block360.fee.Ready) : Defended 393 402 606 619 :=
  leaf h ⟨393, 402, 606, 619, 1373472, 145, 162500, 149, 823411164⟩ (by decide +kernel)

private theorem cell126 (h : block285.fee.Ready) : Defended 403 411 591 619 :=
  leaf h ⟨403, 411, 591, 619, 1619828, 145, 162500, 187, 603897204⟩ (by decide +kernel)

private theorem cell127 (h : block265.fee.Ready) : Defended 412 429 561 619 :=
  leaf h ⟨412, 429, 561, 619, 2253033, 145, 162500, 181, 553073439⟩ (by decide +kernel)

private theorem cell128 (h : block360.fee.Ready) : Defended 393 395 620 624 :=
  leaf h ⟨393, 395, 620, 624, 1208071, 145, 162500, 158, 871654788⟩ (by decide +kernel)

private theorem cell129 (h : block360.fee.Ready) : Defended 396 397 620 624 :=
  leaf h ⟨396, 397, 620, 624, 1253183, 145, 162500, 158, 727711904⟩ (by decide +kernel)

private theorem cell130 (h : block360.fee.Ready) : Defended 393 397 625 1832 :=
  leaf h ⟨395, 397, 625, 628, 1253183, 145, 162500, 161, 907110010⟩ (by decide +kernel)

private theorem cell131 (h : block360.fee.Ready) : Defended 398 402 620 628 :=
  leaf h ⟨398, 402, 620, 628, 1373472, 145, 162500, 158, 799935714⟩ (by decide +kernel)

private theorem cell132 (h : block360.fee.Ready) : Defended 398 400 629 1832 :=
  leaf h ⟨398, 400, 629, 632, 1324029, 145, 162500, 163, 893370879⟩ (by decide +kernel)

private theorem cell133 (h : block360.fee.Ready) : Defended 401 402 629 1832 :=
  leaf h ⟨401, 402, 629, 636, 1373472, 145, 162500, 163, 864532451⟩ (by decide +kernel)

private theorem cell134 (h : block360.fee.Ready) : Defended 403 411 620 635 :=
  leaf h ⟨403, 411, 620, 635, 1619828, 145, 162500, 158, 853156049⟩ (by decide +kernel)

private theorem cell135 (h : block360.fee.Ready) : Defended 403 405 636 640 :=
  leaf h ⟨403, 405, 636, 640, 1451118, 145, 162500, 168, 916218978⟩ (by decide +kernel)

private theorem cell136 (h : block360.fee.Ready) : Defended 406 407 636 640 :=
  leaf h ⟨406, 407, 636, 640, 1505306, 145, 162500, 168, 768485464⟩ (by decide +kernel)

private theorem cell137 (h : block360.fee.Ready) : Defended 403 407 641 1832 :=
  leaf h ⟨406, 407, 641, 644, 1505306, 145, 162500, 171, 887283919⟩ (by decide +kernel)

private theorem cell138 (h : block360.fee.Ready) : Defended 408 411 636 643 :=
  leaf h ⟨408, 411, 636, 643, 1619828, 145, 162500, 168, 800547672⟩ (by decide +kernel)

private theorem cell139 (h : block360.fee.Ready) : Defended 408 411 644 647 :=
  leaf h ⟨408, 411, 644, 647, 1619828, 145, 162500, 173, 923492087⟩ (by decide +kernel)

private theorem cell140 (h : block360.fee.Ready) : Defended 408 411 648 1832 :=
  leaf h ⟨410, 411, 648, 650, 1619828, 145, 162500, 175, 893393273⟩ (by decide +kernel)

private theorem cell141 (h : block285.fee.Ready) : Defended 412 420 620 634 :=
  leaf h ⟨412, 420, 620, 634, 1910373, 145, 162500, 205, 658167099⟩ (by decide +kernel)

private theorem cell142 (h : block360.fee.Ready) : Defended 412 420 635 649 :=
  leaf h ⟨412, 420, 635, 649, 1910373, 145, 162500, 167, 885361611⟩ (by decide +kernel)

private theorem cell143 (h : block285.fee.Ready) : Defended 421 429 620 649 :=
  leaf h ⟨421, 429, 620, 649, 2253033, 145, 162500, 205, 718979551⟩ (by decide +kernel)

private theorem cell144 (h : block360.fee.Ready) : Defended 412 414 650 652 :=
  leaf h ⟨412, 414, 650, 652, 1711402, 145, 162500, 177, 881325232⟩ (by decide +kernel)

private theorem cell145 (h : block360.fee.Ready) : Defended 412 414 653 654 :=
  leaf h ⟨413, 414, 653, 654, 1711402, 145, 162500, 178, 882607885⟩ (by decide +kernel)

private theorem cell146 (h : block360.fee.Ready) : Defended 415 416 650 654 :=
  leaf h ⟨415, 416, 650, 654, 1775310, 145, 162500, 177, 798115881⟩ (by decide +kernel)

private theorem cell147 (h : block360.fee.Ready) : Defended 412 415 655 1832 :=
  leaf h ⟨414, 415, 655, 656, 1743063, 145, 162500, 180, 900246237⟩ (by decide +kernel)

private theorem cell148 (h : block360.fee.Ready) : Defended 416 416 655 1832 :=
  leaf h ⟨416, 416, 655, 658, 1775310, 145, 162500, 180, 856850098⟩ (by decide +kernel)

private theorem cell149 (h : block360.fee.Ready) : Defended 417 420 650 657 :=
  leaf h ⟨417, 420, 650, 657, 1910373, 145, 162500, 177, 832110305⟩ (by decide +kernel)

private theorem cell150 (h : block360.fee.Ready) : Defended 417 418 658 661 :=
  leaf h ⟨417, 418, 658, 661, 1841604, 145, 162500, 182, 922021218⟩ (by decide +kernel)

private theorem cell151 (h : block360.fee.Ready) : Defended 419 420 658 661 :=
  leaf h ⟨419, 420, 658, 661, 1910373, 145, 162500, 182, 834430851⟩ (by decide +kernel)

private theorem cell152 (h : block360.fee.Ready) : Defended 417 420 662 1832 :=
  leaf h ⟨419, 420, 662, 664, 1910373, 145, 162500, 184, 926010064⟩ (by decide +kernel)

private theorem cell153 (h : block360.fee.Ready) : Defended 421 425 650 664 :=
  leaf h ⟨421, 425, 650, 664, 2093743, 145, 162500, 177, 886245704⟩ (by decide +kernel)

private theorem cell154 (h : block360.fee.Ready) : Defended 426 429 650 664 :=
  leaf h ⟨426, 429, 650, 664, 2253033, 145, 162500, 177, 692536494⟩ (by decide +kernel)

private theorem cell155 (h : block360.fee.Ready) : Defended 421 423 665 667 :=
  leaf h ⟨421, 423, 665, 667, 2018372, 145, 162500, 186, 947421382⟩ (by decide +kernel)

private theorem cell156 (h : block360.fee.Ready) : Defended 421 423 668 1832 :=
  leaf h ⟨423, 423, 668, 669, 2018372, 145, 162500, 188, 886539855⟩ (by decide +kernel)

private theorem cell157 (h : block360.fee.Ready) : Defended 424 425 665 1832 :=
  leaf h ⟨424, 425, 665, 672, 2093743, 145, 162500, 186, 953272001⟩ (by decide +kernel)

private theorem cell158 (h : block360.fee.Ready) : Defended 426 429 665 671 :=
  leaf h ⟨426, 429, 665, 671, 2253033, 145, 162500, 186, 867936091⟩ (by decide +kernel)

private theorem cell159 (h : block360.fee.Ready) : Defended 426 427 672 675 :=
  leaf h ⟨426, 427, 672, 675, 2171928, 145, 162500, 190, 958003105⟩ (by decide +kernel)

private theorem cell160 (h : block360.fee.Ready) : Defended 428 429 672 675 :=
  leaf h ⟨428, 429, 672, 675, 2253033, 145, 162500, 190, 870283851⟩ (by decide +kernel)

private theorem cell161 (h : block360.fee.Ready) : Defended 426 429 676 1832 :=
  leaf h ⟨428, 429, 676, 678, 2253033, 145, 162500, 193, 962973065⟩ (by decide +kernel)

private theorem cell162 (h : block265.fee.Ready) : Defended 430 466 561 619 :=
  leaf h ⟨430, 466, 561, 619, 2987276, 145, 162500, 181, 362090511⟩ (by decide +kernel)

private theorem cell163 (h : block285.fee.Ready) : Defended 430 448 620 649 :=
  leaf h ⟨430, 448, 620, 649, 2707108, 145, 162500, 205, 548319459⟩ (by decide +kernel)

private theorem cell164 (h : block360.fee.Ready) : Defended 430 439 650 664 :=
  leaf h ⟨430, 439, 650, 664, 2573190, 145, 162500, 177, 625574193⟩ (by decide +kernel)

private theorem cell165 (h : block360.fee.Ready) : Defended 430 434 665 678 :=
  leaf h ⟨430, 434, 665, 678, 2469293, 145, 162500, 186, 925179748⟩ (by decide +kernel)

private theorem cell166 (h : block360.fee.Ready) : Defended 435 439 665 678 :=
  leaf h ⟨435, 439, 665, 678, 2573190, 145, 162500, 186, 707684602⟩ (by decide +kernel)

private theorem cell167 (h : block360.fee.Ready) : Defended 440 448 650 678 :=
  leaf h ⟨440, 448, 650, 678, 2707108, 145, 162500, 177, 563666299⟩ (by decide +kernel)

private theorem cell168 (h : block285.fee.Ready) : Defended 449 466 620 678 :=
  leaf h ⟨449, 466, 620, 678, 2987276, 145, 162500, 205, 505709874⟩ (by decide +kernel)

private theorem cell169 (h : block265.fee.Ready) : Defended 467 503 561 678 :=
  leaf h ⟨467, 503, 561, 678, 3616017, 145, 162500, 181, 355580765⟩ (by decide +kernel)

private theorem cell170 (h : block360.fee.Ready) : Defended 430 431 679 681 :=
  leaf h ⟨430, 431, 679, 681, 2337166, 145, 162500, 195, 968188974⟩ (by decide +kernel)

private theorem cell171 (h : block360.fee.Ready) : Defended 432 432 679 681 :=
  leaf h ⟨432, 432, 679, 681, 2380404, 145, 162500, 195, 865307308⟩ (by decide +kernel)

private theorem cell172 (h : block400.fee.Ready) : Defended 430 431 682 1832 :=
  leaf h ⟨431, 431, 682, 682, 2337166, 145, 162500, 171, 867022271⟩ (by decide +kernel)

private theorem cell173 (h : block400.fee.Ready) : Defended 432 432 682 1832 :=
  leaf h ⟨432, 432, 682, 683, 2380404, 145, 162500, 171, 854852913⟩ (by decide +kernel)

private theorem cell174 (h : block360.fee.Ready) : Defended 433 434 679 682 :=
  leaf h ⟨433, 434, 679, 682, 2469293, 145, 162500, 195, 869948798⟩ (by decide +kernel)

private theorem cell175 (h : block400.fee.Ready) : Defended 433 434 683 684 :=
  leaf h ⟨433, 434, 683, 684, 2469293, 145, 162500, 172, 858665545⟩ (by decide +kernel)

private theorem cell176 (h : block400.fee.Ready) : Defended 433 433 685 1832 :=
  leaf h ⟨433, 433, 685, 685, 2424441, 145, 162500, 173, 871858274⟩ (by decide +kernel)

private theorem cell177 (h : block400.fee.Ready) : Defended 434 434 685 1832 :=
  leaf h ⟨434, 434, 685, 686, 2469293, 145, 162500, 173, 859830116⟩ (by decide +kernel)

private theorem cell178 (h : block360.fee.Ready) : Defended 435 439 679 686 :=
  leaf h ⟨435, 439, 679, 686, 2573190, 145, 162500, 195, 908947033⟩ (by decide +kernel)

private theorem cell179 (h : block400.fee.Ready) : Defended 435 436 687 689 :=
  leaf h ⟨435, 436, 687, 689, 2529454, 145, 162500, 175, 912114423⟩ (by decide +kernel)

private theorem cell180 (h : block400.fee.Ready) : Defended 437 437 687 689 :=
  leaf h ⟨437, 437, 687, 689, 2543983, 145, 162500, 175, 805478803⟩ (by decide +kernel)

private theorem cell181 (h : block400.fee.Ready) : Defended 435 437 690 1832 :=
  leaf h ⟨436, 437, 690, 691, 2543983, 145, 162500, 176, 918610656⟩ (by decide +kernel)

private theorem cell182 (h : block400.fee.Ready) : Defended 438 439 687 1832 :=
  leaf h ⟨438, 439, 687, 694, 2573190, 145, 162500, 175, 900886299⟩ (by decide +kernel)

private theorem cell183 (h : block360.fee.Ready) : Defended 440 448 679 694 :=
  leaf h ⟨440, 448, 679, 694, 2707108, 145, 162500, 195, 902411685⟩ (by decide +kernel)

private theorem cell184 (h : block400.fee.Ready) : Defended 440 442 695 697 :=
  leaf h ⟨440, 442, 695, 697, 2617377, 145, 162500, 180, 888685772⟩ (by decide +kernel)

private theorem cell185 (h : block400.fee.Ready) : Defended 440 442 698 1832 :=
  leaf h ⟨442, 442, 698, 699, 2617377, 145, 162500, 181, 834219218⟩ (by decide +kernel)

private theorem cell186 (h : block400.fee.Ready) : Defended 443 444 695 1832 :=
  leaf h ⟨443, 444, 695, 702, 2647086, 145, 162500, 180, 873010978⟩ (by decide +kernel)

private theorem cell187 (h : block400.fee.Ready) : Defended 445 448 695 702 :=
  leaf h ⟨445, 448, 695, 702, 2707108, 145, 162500, 180, 786333371⟩ (by decide +kernel)

private theorem cell188 (h : block400.fee.Ready) : Defended 445 448 703 706 :=
  leaf h ⟨445, 448, 703, 706, 2707108, 145, 162500, 185, 895200966⟩ (by decide +kernel)

private theorem cell189 (h : block400.fee.Ready) : Defended 445 448 707 1832 :=
  leaf h ⟨447, 448, 707, 709, 2707108, 145, 162500, 187, 868563376⟩ (by decide +kernel)

private theorem cell190 (h : block360.fee.Ready) : Defended 449 466 679 708 :=
  leaf h ⟨449, 466, 679, 708, 2987276, 145, 162500, 195, 888382689⟩ (by decide +kernel)

private theorem cell191 (h : block400.fee.Ready) : Defended 449 453 709 713 :=
  leaf h ⟨449, 453, 709, 713, 2783275, 145, 162500, 188, 895379844⟩ (by decide +kernel)

private theorem cell192 (h : block400.fee.Ready) : Defended 449 453 714 1832 :=
  leaf h ⟨452, 453, 714, 717, 2783275, 145, 162500, 192, 842380352⟩ (by decide +kernel)

private theorem cell193 (h : block400.fee.Ready) : Defended 454 457 709 1832 :=
  leaf h ⟨454, 457, 709, 723, 2845123, 145, 162500, 188, 921397845⟩ (by decide +kernel)

private theorem cell194 (h : block400.fee.Ready) : Defended 458 466 709 723 :=
  leaf h ⟨458, 466, 709, 723, 2987276, 145, 162500, 188, 755017151⟩ (by decide +kernel)

private theorem cell195 (h : block400.fee.Ready) : Defended 458 462 724 1832 :=
  leaf h ⟨458, 462, 724, 731, 2923583, 145, 162500, 198, 951886722⟩ (by decide +kernel)

private theorem cell196 (h : block400.fee.Ready) : Defended 463 466 724 1832 :=
  leaf h ⟨463, 466, 724, 737, 2987276, 145, 162500, 198, 860336911⟩ (by decide +kernel)

private theorem cell197 (h : block360.fee.Ready) : Defended 467 503 679 737 :=
  leaf h ⟨467, 503, 679, 737, 3616017, 145, 162500, 195, 892139555⟩ (by decide +kernel)

private theorem cell198 (h : block400.fee.Ready) : Defended 467 471 738 1832 :=
  leaf h ⟨467, 471, 738, 745, 3068053, 145, 162500, 207, 888181357⟩ (by decide +kernel)

private theorem cell199 (h : block400.fee.Ready) : Defended 472 476 738 1832 :=
  leaf h ⟨472, 476, 738, 753, 3150126, 145, 162500, 207, 861773056⟩ (by decide +kernel)

private theorem cell200 (h : block400.fee.Ready) : Defended 477 485 738 752 :=
  leaf h ⟨477, 485, 738, 752, 3301147, 145, 162500, 207, 657108152⟩ (by decide +kernel)

private theorem cell201 (h : block400.fee.Ready) : Defended 477 481 753 1832 :=
  leaf h ⟨477, 481, 753, 761, 3233503, 145, 162500, 216, 836783056⟩ (by decide +kernel)

private theorem cell202 (h : block400.fee.Ready) : Defended 482 485 753 1832 :=
  leaf h ⟨482, 485, 753, 767, 3301147, 145, 162500, 216, 762293316⟩ (by decide +kernel)

private theorem cell203 (h : block400.fee.Ready) : Defended 486 503 738 767 :=
  leaf h ⟨486, 503, 738, 767, 3616017, 145, 162500, 207, 670064502⟩ (by decide +kernel)

private theorem cell204 (h : block400.fee.Ready) : Defended 486 494 768 1832 :=
  leaf h ⟨486, 494, 768, 781, 3456431, 145, 162500, 226, 962645767⟩ (by decide +kernel)

private theorem cell205 (h : block400.fee.Ready) : Defended 495 503 768 1832 :=
  leaf h ⟨495, 503, 768, 796, 3616017, 145, 162500, 226, 928234465⟩ (by decide +kernel)

private theorem cell206 (h : block115.fee.Ready) : Defended 504 531 324 375 :=
  leaf h ⟨504, 531, 324, 375, 4140443, 310, 254334, 126, 173194465⟩ (by decide +kernel)

private theorem cell207 (h : block115.fee.Ready) : Defended 504 531 376 426 :=
  leaf h ⟨504, 531, 376, 426, 4140443, 145, 162500, 159, 197615028⟩ (by decide +kernel)

private theorem cell208 (h : block115.fee.Ready) : Defended 532 558 324 375 :=
  leaf h ⟨532, 558, 324, 375, 4687011, 338, 424926, 126, 175311505⟩ (by decide +kernel)

private theorem cell209 (h : block115.fee.Ready) : Defended 532 558 376 426 :=
  leaf h ⟨532, 558, 376, 426, 4687011, 303, 223705, 159, 199991297⟩ (by decide +kernel)

private theorem cell210 (h : block115.fee.Ready) : Defended 504 558 427 528 :=
  leaf h ⟨504, 558, 427, 528, 4687011, 145, 162500, 191, 292514959⟩ (by decide +kernel)

private theorem cell211 (h : block115.fee.Ready) : Defended 559 585 324 426 :=
  leaf h ⟨559, 585, 324, 426, 5274729, 330, 366965, 126, 202060281⟩ (by decide +kernel)

private theorem cell212 (h : block115.fee.Ready) : Defended 586 612 324 426 :=
  leaf h ⟨586, 612, 324, 426, 5904581, 357, 601967, 125, 203073937⟩ (by decide +kernel)

private theorem cell213 (h : block115.fee.Ready) : Defended 559 612 427 528 :=
  leaf h ⟨559, 612, 427, 528, 5904581, 145, 162500, 191, 294393568⟩ (by decide +kernel)

private theorem cell214 (h : block230.fee.Ready) : Defended 504 612 529 732 :=
  leaf h ⟨504, 612, 529, 732, 5904581, 145, 162500, 183, 524105715⟩ (by decide +kernel)

private theorem cell215 (h : block115.fee.Ready) : Defended 613 667 324 426 :=
  leaf h ⟨613, 667, 324, 426, 7321922, 384, 987463, 125, 226088630⟩ (by decide +kernel)

private theorem cell216 (h : block115.fee.Ready) : Defended 613 667 427 528 :=
  leaf h ⟨613, 667, 427, 528, 7321922, 318, 294505, 191, 294197414⟩ (by decide +kernel)

private theorem cell217 (h : block115.fee.Ready) : Defended 668 721 324 426 :=
  leaf h ⟨668, 721, 324, 426, 8895055, 439, 2573189, 124, 220519862⟩ (by decide +kernel)

private theorem cell218 (h : block175.fee.Ready) : Defended 668 721 427 528 :=
  leaf h ⟨668, 721, 427, 528, 8895055, 409, 1561517, 151, 167777972⟩ (by decide +kernel)

private theorem cell219 (h : block175.fee.Ready) : Defended 613 721 529 732 :=
  leaf h ⟨613, 721, 529, 732, 8895055, 145, 162500, 218, 355055064⟩ (by decide +kernel)

private theorem cell220 (h : block400.fee.Ready) : Defended 504 558 733 792 :=
  leaf h ⟨504, 558, 733, 792, 4687011, 145, 162500, 204, 671461284⟩ (by decide +kernel)

private theorem cell221 (h : block400.fee.Ready) : Defended 504 510 793 851 :=
  leaf h ⟨504, 510, 793, 807, 3743139, 145, 162500, 241, 790410473⟩ (by decide +kernel)

private theorem cell222 (h : block400.fee.Ready) : Defended 511 517 793 851 :=
  leaf h ⟨511, 517, 793, 818, 3872905, 145, 162500, 241, 758267819⟩ (by decide +kernel)

private theorem cell223 (h : block400.fee.Ready) : Defended 518 531 793 816 :=
  leaf h ⟨518, 531, 793, 816, 4140443, 145, 162500, 241, 548514527⟩ (by decide +kernel)

private theorem cell224 (h : block400.fee.Ready) : Defended 518 524 817 851 :=
  leaf h ⟨518, 524, 817, 829, 4005334, 145, 162500, 257, 728933991⟩ (by decide +kernel)

private theorem cell225 (h : block400.fee.Ready) : Defended 525 531 817 851 :=
  leaf h ⟨525, 531, 817, 840, 4140443, 145, 162500, 257, 702178251⟩ (by decide +kernel)

private theorem cell226 (h : block400.fee.Ready) : Defended 532 558 793 851 :=
  leaf h ⟨532, 558, 793, 851, 4687011, 145, 162500, 241, 742538720⟩ (by decide +kernel)

private theorem cell227 (h : block400.fee.Ready) : Defended 559 612 733 851 :=
  leaf h ⟨559, 612, 733, 851, 5904581, 145, 162500, 204, 351140707⟩ (by decide +kernel)

private theorem cell228 (h : block400.fee.Ready) : Defended 504 548 852 1832 :=
  leaf h ⟨539, 548, 852, 867, 4479834, 145, 162500, 279, 751702919⟩ (by decide +kernel)

private theorem cell229 (h : block400.fee.Ready) : Defended 549 557 852 1832 :=
  leaf h ⟨549, 557, 852, 881, 4666040, 145, 162500, 279, 682781260⟩ (by decide +kernel)

private theorem cell230 (h : block400.fee.Ready) : Defended 558 575 852 1832 :=
  leaf h ⟨558, 575, 852, 910, 5052195, 145, 162500, 279, 987733050⟩ (by decide +kernel)

private theorem cell231 (h : block400.fee.Ready) : Defended 576 612 852 910 :=
  leaf h ⟨576, 612, 852, 910, 5904581, 145, 162500, 279, 530682062⟩ (by decide +kernel)

private theorem cell232 (h : block400.fee.Ready) : Defended 576 594 911 1832 :=
  leaf h ⟨576, 594, 911, 940, 5479950, 145, 162500, 316, 932465181⟩ (by decide +kernel)

private theorem cell233 (h : block400.fee.Ready) : Defended 595 612 911 1832 :=
  leaf h ⟨595, 612, 911, 969, 5904581, 145, 162500, 316, 823856063⟩ (by decide +kernel)

private theorem cell234 (h : block360.fee.Ready) : Defended 613 721 733 937 :=
  leaf h ⟨613, 721, 733, 937, 8895055, 145, 162500, 229, 458417727⟩ (by decide +kernel)

private theorem cell235 (h : block400.fee.Ready) : Defended 613 667 938 997 :=
  leaf h ⟨613, 667, 938, 997, 7321922, 145, 162500, 333, 872465748⟩ (by decide +kernel)

private theorem cell236 (h : block400.fee.Ready) : Defended 613 649 998 1832 :=
  leaf h ⟨631, 649, 998, 1027, 6837892, 145, 162500, 369, 733686215⟩ (by decide +kernel)

private theorem cell237 (h : block400.fee.Ready) : Defended 650 667 998 1832 :=
  leaf h ⟨650, 667, 998, 1056, 7321922, 145, 162500, 369, 675455309⟩ (by decide +kernel)

private theorem cell238 (h : block400.fee.Ready) : Defended 668 721 938 1039 :=
  leaf h ⟨668, 721, 938, 1039, 8895055, 145, 162500, 333, 392250061⟩ (by decide +kernel)

private theorem cell239 (h : block400.fee.Ready) : Defended 668 694 1040 1832 :=
  leaf h ⟨668, 694, 1040, 1098, 8085543, 145, 162500, 394, 845749137⟩ (by decide +kernel)

private theorem cell240 (h : block400.fee.Ready) : Defended 695 721 1040 1832 :=
  leaf h ⟨695, 721, 1040, 1141, 8895055, 145, 162500, 394, 781067430⟩ (by decide +kernel)

private theorem cell241 (h : block115.fee.Ready) : Defended 722 830 324 512 :=
  leaf h ⟨722, 830, 324, 512, 12647530, 435, 2514974, 124, 315573916⟩ (by decide +kernel)

private theorem cell242 (h : block230.fee.Ready) : Defended 722 830 513 701 :=
  leaf h ⟨722, 830, 513, 701, 12647530, 390, 1102267, 171, 216486657⟩ (by decide +kernel)

private theorem cell243 (h : block115.fee.Ready) : Defended 831 939 324 512 :=
  leaf h ⟨831, 939, 324, 512, 17217673, 544, 4398531, 124, 278032223⟩ (by decide +kernel)

private theorem cell244 (h : block230.fee.Ready) : Defended 831 939 513 701 :=
  leaf h ⟨831, 939, 513, 701, 17217673, 499, 3544555, 170, 190731952⟩ (by decide +kernel)

private theorem cell245 (h : block360.fee.Ready) : Defended 722 939 702 1078 :=
  leaf h ⟨722, 939, 702, 1078, 17217673, 145, 162500, 209, 514514646⟩ (by decide +kernel)

private theorem cell246 (h : block115.fee.Ready) : Defended 940 1048 324 701 :=
  leaf h ⟨940, 1048, 324, 701, 22657588, 543, 4378345, 124, 385702456⟩ (by decide +kernel)

private theorem cell247 (h : block115.fee.Ready) : Defended 1049 1157 324 701 :=
  leaf h ⟨1049, 1157, 324, 701, 29016423, 652, 6917186, 123, 319674436⟩ (by decide +kernel)

private theorem cell248 (h : block360.fee.Ready) : Defended 940 1157 702 1078 :=
  leaf h ⟨940, 1157, 702, 1078, 29016423, 465, 2971274, 207, 325623654⟩ (by decide +kernel)

private theorem cell249 (h : block400.fee.Ready) : Defended 722 776 1079 1196 :=
  leaf h ⟨722, 776, 1079, 1196, 10689682, 145, 162500, 417, 976645204⟩ (by decide +kernel)

private theorem cell250 (h : block400.fee.Ready) : Defended 777 830 1079 1196 :=
  leaf h ⟨777, 830, 1079, 1196, 12647530, 145, 162500, 417, 371635818⟩ (by decide +kernel)

private theorem cell251 (h : block400.fee.Ready) : Defended 722 793 1197 1832 :=
  leaf h ⟨756, 793, 1197, 1255, 11284789, 145, 162500, 488, 913893731⟩ (by decide +kernel)

private theorem cell252 (h : block400.fee.Ready) : Defended 794 830 1197 1832 :=
  leaf h ⟨794, 830, 1197, 1314, 12647530, 145, 162500, 488, 823935129⟩ (by decide +kernel)

private theorem cell253 (h : block400.fee.Ready) : Defended 831 939 1079 1283 :=
  leaf h ⟨831, 939, 1079, 1283, 17217673, 145, 162500, 417, 482450636⟩ (by decide +kernel)

private theorem cell254 (h : block400.fee.Ready) : Defended 831 885 1284 1342 :=
  leaf h ⟨831, 885, 1284, 1342, 14848024, 145, 162500, 540, 602580494⟩ (by decide +kernel)

private theorem cell255 (h : block400.fee.Ready) : Defended 831 885 1343 1832 :=
  leaf h ⟨848, 885, 1343, 1401, 14848024, 145, 162500, 576, 782301035⟩ (by decide +kernel)

private theorem cell256 (h : block400.fee.Ready) : Defended 886 939 1284 1385 :=
  leaf h ⟨886, 939, 1284, 1385, 17217673, 145, 162500, 540, 495637013⟩ (by decide +kernel)

private theorem cell257 (h : block400.fee.Ready) : Defended 886 912 1386 1832 :=
  leaf h ⟨886, 912, 1386, 1444, 16006544, 145, 162500, 601, 641717096⟩ (by decide +kernel)

private theorem cell258 (h : block400.fee.Ready) : Defended 913 939 1386 1832 :=
  leaf h ⟨913, 939, 1386, 1487, 17217673, 145, 162500, 601, 655169905⟩ (by decide +kernel)

private theorem cell259 (h : block400.fee.Ready) : Defended 940 1157 1079 1455 :=
  leaf h ⟨940, 1157, 1079, 1455, 29016423, 145, 162500, 417, 776983761⟩ (by decide +kernel)

private theorem cell260 (h : block400.fee.Ready) : Defended 940 994 1456 1515 :=
  leaf h ⟨940, 994, 1456, 1515, 19850728, 145, 162500, 643, 669032712⟩ (by decide +kernel)

private theorem cell261 (h : block400.fee.Ready) : Defended 940 994 1516 1832 :=
  leaf h ⟨958, 994, 1516, 1574, 19850728, 145, 162500, 679, 775651726⟩ (by decide +kernel)

private theorem cell262 (h : block400.fee.Ready) : Defended 995 1048 1456 1832 :=
  leaf h ⟨995, 1048, 1456, 1660, 22657588, 145, 162500, 643, 996992488⟩ (by decide +kernel)

private theorem cell263 (h : block400.fee.Ready) : Defended 1049 1157 1456 1644 :=
  leaf h ⟨1049, 1157, 1456, 1644, 29016423, 145, 162500, 643, 809356231⟩ (by decide +kernel)

private theorem cell264 (h : block400.fee.Ready) : Defended 1049 1076 1645 1832 :=
  leaf h ⟨1049, 1076, 1645, 1704, 24201437, 145, 162500, 757, 814474328⟩ (by decide +kernel)

private theorem cell265 (h : block400.fee.Ready) : Defended 1077 1103 1645 1832 :=
  leaf h ⟨1077, 1103, 1645, 1747, 25748341, 145, 162500, 757, 854954247⟩ (by decide +kernel)

private theorem cell266 (h : block400.fee.Ready) : Defended 1104 1157 1645 1738 :=
  leaf h ⟨1104, 1157, 1645, 1738, 29016423, 145, 162500, 757, 825585833⟩ (by decide +kernel)

private theorem cell267 (h : block400.fee.Ready) : Defended 1104 1130 1739 1832 :=
  leaf h ⟨1104, 1130, 1739, 1790, 27353102, 145, 162500, 813, 904115719⟩ (by decide +kernel)

private theorem cell268 (h : block400.fee.Ready) : Defended 1131 1157 1739 1832 :=
  leaf h ⟨1131, 1157, 1739, 1832, 29016423, 145, 162500, 813, 953878068⟩ (by decide +kernel)

theorem covered
    (h115 : block115.fee.Ready)
    (h175 : block175.fee.Ready)
    (h230 : block230.fee.Ready)
    (h265 : block265.fee.Ready)
    (h285 : block285.fee.Ready)
    (h360 : block360.fee.Ready)
    (h400 : block400.fee.Ready) : Grid :=
  (splitDepth 721
    (splitDepth 503
    (splitSkip 560
    (splitDepth 394
    (splitSkip 442
    (splitDepth 340
    (splitSkip 383
    (splitDepth 313
    (splitSkip 353
    (cell000 h175)
    (splitDepth 299
    (splitSkip 368
    (cell001 h175)
    (cell002 h230))
    (cell003 h175)))
    (cell004 h175))
    (splitDepth 313
    (splitSkip 413
    (cell005 h230)
    (splitDepth 299
    (splitSkip 428
    (cell006 h230)
    (cell007 h265))
    (cell008 h230)))
    (cell009 h230)))
    (splitSkip 383
    (cell010 h115)
    (cell011 h175)))
    (splitDepth 340
    (splitDepth 313
    (splitDepth 299
    (splitSkip 457
    (splitDepth 292
    (splitSkip 450
    (cell012 h265)
    (splitDepth 289
    (splitSkip 454
    (splitDepth 287
    (splitSkip 452
    (splitDepth 286
    (cell013 h265)
    (cell014 h265))
    (cell015 h265))
    (cell016 h265))
    (splitSkip 456
    (splitDepth 288
    (cell017 h265)
    (cell018 h265))
    (cell019 h265)))
    (cell020 h265)))
    (cell021 h265))
    (splitDepth 294
    (splitDepth 292
    (splitDepth 291
    (splitSkip 459
    (splitDepth 290
    (cell022 h265)
    (cell023 h265))
    (cell024 h265))
    (cell025 h265))
    (splitSkip 461
    (cell026 h265)
    (splitSkip 463
    (cell027 h265)
    (cell028 h265))))
    (splitSkip 465
    (cell029 h265)
    (splitDepth 297
    (splitDepth 296
    (splitSkip 467
    (cell030 h265)
    (cell031 h265))
    (cell032 h265))
    (cell033 h265)))))
    (splitSkip 469
    (cell034 h265)
    (splitDepth 306
    (splitSkip 477
    (splitDepth 303
    (splitSkip 473
    (cell035 h265)
    (splitDepth 301
    (splitSkip 475
    (cell036 h265)
    (cell037 h265))
    (cell038 h265)))
    (cell039 h265))
    (splitSkip 481
    (splitDepth 304
    (cell040 h265)
    (cell041 h265))
    (splitSkip 483
    (cell042 h265)
    (cell043 h265))))
    (splitSkip 482
    (cell044 h265)
    (splitSkip 489
    (splitDepth 310
    (splitSkip 486
    (cell045 h265)
    (splitDepth 309
    (cell046 h265)
    (cell047 h265)))
    (cell048 h265))
    (splitDepth 311
    (cell049 h285)
    (cell050 h285)))))))
    (splitSkip 490
    (splitDepth 327
    (splitSkip 466
    (cell051 h230)
    (cell052 h265))
    (cell053 h230))
    (splitDepth 327
    (splitSkip 504
    (splitDepth 320
    (splitSkip 497
    (cell054 h265)
    (splitDepth 317
    (splitDepth 316
    (cell055 h285)
    (cell056 h285))
    (cell057 h285)))
    (cell058 h265))
    (splitDepth 323
    (splitDepth 321
    (cell059 h285)
    (cell060 h285))
    (splitSkip 511
    (cell061 h285)
    (splitDepth 325
    (cell062 h285)
    (cell063 h285)))))
    (splitSkip 514
    (cell064 h265)
    (splitDepth 334
    (splitSkip 521
    (splitDepth 331
    (cell065 h285)
    (cell066 h285))
    (splitDepth 332
    (cell067 h285)
    (cell068 h285)))
    (splitSkip 526
    (cell069 h285)
    (splitSkip 532
    (cell070 h285)
    (splitDepth 338
    (cell071 h285)
    (cell072 h285)))))))))
    (splitSkip 501
    (cell073 h230)
    (splitDepth 367
    (splitSkip 531
    (splitDepth 354
    (cell074 h265)
    (cell075 h230))
    (splitDepth 354
    (splitSkip 546
    (splitDepth 347
    (splitSkip 539
    (cell076 h285)
    (splitDepth 344
    (cell077 h285)
    (cell078 h285)))
    (cell079 h285))
    (splitDepth 350
    (splitDepth 348
    (cell080 h285)
    (cell081 h285))
    (splitSkip 553
    (cell082 h285)
    (splitSkip 557
    (cell083 h285)
    (cell084 h285)))))
    (splitSkip 546
    (cell085 h265)
    (cell086 h285))))
    (cell087 h230)))))
    (splitSkip 442
    (splitDepth 449
    (cell088 h115)
    (splitSkip 383
    (splitDepth 476
    (splitSkip 353
    (splitDepth 463
    (cell089 h115)
    (splitSkip 338
    (cell090 h115)
    (cell091 h115)))
    (cell092 h115))
    (splitSkip 353
    (cell093 h115)
    (cell094 h115)))
    (cell095 h115)))
    (splitDepth 449
    (splitSkip 501
    (cell096 h175)
    (cell097 h230))
    (cell098 h115))))
    (splitDepth 429
    (splitDepth 392
    (splitDepth 373
    (splitDepth 364
    (splitDepth 359
    (splitDepth 357
    (cell099 h285)
    (cell100 h285))
    (splitSkip 568
    (cell101 h285)
    (splitDepth 362
    (cell102 h285)
    (cell103 h285))))
    (splitSkip 575
    (cell104 h285)
    (splitDepth 369
    (splitDepth 367
    (cell105 h285)
    (cell106 h285))
    (splitSkip 583
    (cell107 h285)
    (splitSkip 587
    (cell108 h285)
    (cell109 h285))))))
    (splitSkip 590
    (splitDepth 383
    (cell110 h285)
    (cell111 h285))
    (splitDepth 383
    (splitDepth 378
    (splitDepth 376
    (cell112 h360)
    (cell113 h285))
    (splitSkip 598
    (cell114 h285)
    (splitDepth 381
    (cell115 h360)
    (cell116 h360))))
    (splitSkip 605
    (cell117 h285)
    (splitDepth 388
    (splitDepth 386
    (cell118 h360)
    (cell119 h360))
    (splitSkip 613
    (cell120 h360)
    (splitSkip 617
    (cell121 h360)
    (cell122 h360))))))))
    (splitSkip 619
    (splitDepth 411
    (splitSkip 590
    (cell123 h265)
    (splitDepth 402
    (splitSkip 605
    (cell124 h285)
    (cell125 h360))
    (cell126 h285)))
    (cell127 h265))
    (splitDepth 411
    (splitDepth 402
    (splitDepth 397
    (splitSkip 624
    (splitDepth 395
    (cell128 h360)
    (cell129 h360))
    (cell130 h360))
    (splitSkip 628
    (cell131 h360)
    (splitDepth 400
    (cell132 h360)
    (cell133 h360))))
    (splitSkip 635
    (cell134 h360)
    (splitDepth 407
    (splitSkip 640
    (splitDepth 405
    (cell135 h360)
    (cell136 h360))
    (cell137 h360))
    (splitSkip 643
    (cell138 h360)
    (splitSkip 647
    (cell139 h360)
    (cell140 h360))))))
    (splitSkip 649
    (splitDepth 420
    (splitSkip 634
    (cell141 h285)
    (cell142 h360))
    (cell143 h285))
    (splitDepth 420
    (splitDepth 416
    (splitSkip 654
    (splitDepth 414
    (splitSkip 652
    (cell144 h360)
    (cell145 h360))
    (cell146 h360))
    (splitDepth 415
    (cell147 h360)
    (cell148 h360)))
    (splitSkip 657
    (cell149 h360)
    (splitSkip 661
    (splitDepth 418
    (cell150 h360)
    (cell151 h360))
    (cell152 h360))))
    (splitSkip 664
    (splitDepth 425
    (cell153 h360)
    (cell154 h360))
    (splitDepth 425
    (splitDepth 423
    (splitSkip 667
    (cell155 h360)
    (cell156 h360))
    (cell157 h360))
    (splitSkip 671
    (cell158 h360)
    (splitSkip 675
    (splitDepth 427
    (cell159 h360)
    (cell160 h360))
    (cell161 h360))))))))))
    (splitSkip 678
    (splitDepth 466
    (splitSkip 619
    (cell162 h265)
    (splitDepth 448
    (splitSkip 649
    (cell163 h285)
    (splitDepth 439
    (splitSkip 664
    (cell164 h360)
    (splitDepth 434
    (cell165 h360)
    (cell166 h360)))
    (cell167 h360)))
    (cell168 h285)))
    (cell169 h265))
    (splitDepth 466
    (splitDepth 448
    (splitDepth 439
    (splitDepth 434
    (splitDepth 432
    (splitSkip 681
    (splitDepth 431
    (cell170 h360)
    (cell171 h360))
    (splitDepth 431
    (cell172 h400)
    (cell173 h400)))
    (splitSkip 682
    (cell174 h360)
    (splitSkip 684
    (cell175 h400)
    (splitDepth 433
    (cell176 h400)
    (cell177 h400)))))
    (splitSkip 686
    (cell178 h360)
    (splitDepth 437
    (splitSkip 689
    (splitDepth 436
    (cell179 h400)
    (cell180 h400))
    (cell181 h400))
    (cell182 h400))))
    (splitSkip 694
    (cell183 h360)
    (splitDepth 444
    (splitDepth 442
    (splitSkip 697
    (cell184 h400)
    (cell185 h400))
    (cell186 h400))
    (splitSkip 702
    (cell187 h400)
    (splitSkip 706
    (cell188 h400)
    (cell189 h400))))))
    (splitSkip 708
    (cell190 h360)
    (splitDepth 457
    (splitDepth 453
    (splitSkip 713
    (cell191 h400)
    (cell192 h400))
    (cell193 h400))
    (splitSkip 723
    (cell194 h400)
    (splitDepth 462
    (cell195 h400)
    (cell196 h400))))))
    (splitSkip 737
    (cell197 h360)
    (splitDepth 485
    (splitDepth 476
    (splitDepth 471
    (cell198 h400)
    (cell199 h400))
    (splitSkip 752
    (cell200 h400)
    (splitDepth 481
    (cell201 h400)
    (cell202 h400))))
    (splitSkip 767
    (cell203 h400)
    (splitDepth 494
    (cell204 h400)
    (cell205 h400)))))))))
    (splitSkip 732
    (splitDepth 612
    (splitSkip 528
    (splitDepth 558
    (splitSkip 426
    (splitDepth 531
    (splitSkip 375
    (cell206 h115)
    (cell207 h115))
    (splitSkip 375
    (cell208 h115)
    (cell209 h115)))
    (cell210 h115))
    (splitSkip 426
    (splitDepth 585
    (cell211 h115)
    (cell212 h115))
    (cell213 h115)))
    (cell214 h230))
    (splitSkip 528
    (splitDepth 667
    (splitSkip 426
    (cell215 h115)
    (cell216 h115))
    (splitSkip 426
    (cell217 h115)
    (cell218 h175)))
    (cell219 h175)))
    (splitDepth 612
    (splitSkip 851
    (splitDepth 558
    (splitSkip 792
    (cell220 h400)
    (splitDepth 531
    (splitDepth 517
    (splitDepth 510
    (cell221 h400)
    (cell222 h400))
    (splitSkip 816
    (cell223 h400)
    (splitDepth 524
    (cell224 h400)
    (cell225 h400))))
    (cell226 h400)))
    (cell227 h400))
    (splitDepth 575
    (splitDepth 557
    (splitDepth 548
    (cell228 h400)
    (cell229 h400))
    (cell230 h400))
    (splitSkip 910
    (cell231 h400)
    (splitDepth 594
    (cell232 h400)
    (cell233 h400)))))
    (splitSkip 937
    (cell234 h360)
    (splitDepth 667
    (splitSkip 997
    (cell235 h400)
    (splitDepth 649
    (cell236 h400)
    (cell237 h400)))
    (splitSkip 1039
    (cell238 h400)
    (splitDepth 694
    (cell239 h400)
    (cell240 h400))))))))
    (splitSkip 1078
    (splitDepth 939
    (splitSkip 701
    (splitDepth 830
    (splitSkip 512
    (cell241 h115)
    (cell242 h230))
    (splitSkip 512
    (cell243 h115)
    (cell244 h230)))
    (cell245 h360))
    (splitSkip 701
    (splitDepth 1048
    (cell246 h115)
    (cell247 h115))
    (cell248 h360)))
    (splitDepth 939
    (splitDepth 830
    (splitSkip 1196
    (splitDepth 776
    (cell249 h400)
    (cell250 h400))
    (splitDepth 793
    (cell251 h400)
    (cell252 h400)))
    (splitSkip 1283
    (cell253 h400)
    (splitDepth 885
    (splitSkip 1342
    (cell254 h400)
    (cell255 h400))
    (splitSkip 1385
    (cell256 h400)
    (splitDepth 912
    (cell257 h400)
    (cell258 h400))))))
    (splitSkip 1455
    (cell259 h400)
    (splitDepth 1048
    (splitDepth 994
    (splitSkip 1515
    (cell260 h400)
    (cell261 h400))
    (cell262 h400))
    (splitSkip 1644
    (cell263 h400)
    (splitDepth 1103
    (splitDepth 1076
    (cell264 h400)
    (cell265 h400))
    (splitSkip 1738
    (cell266 h400)
    (splitDepth 1130
    (cell267 h400)
    (cell268 h400))))))))))

theorem verified : Grid := covered ready115 ready175 ready230 ready265 ready285 ready360 ready400

theorem initial (h : Early) : Initial :=
  finite_of_early h verified Orbit.verified.bound

end
end CollatzLocal.Narrow.Relax.Tile
end
