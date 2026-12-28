module
public import D37NoiseRawTotal
public import D37NoiseL20R00
public import D37NoiseL20R05
public import D37NoiseL20R10
public import D37NoiseL20R15
public import D37NoiseL20R20
public import D37NoiseL20R25
public import D37NoiseL20R30
public import D37NoiseL20R35
public import D37NoiseL20R40
public import D37NoiseL20R45
public import D37NoiseL20R50
public import D37NoiseL20R55
public import D37NoiseL20R60
public import D37NoiseL20R65
public import D37NoiseL20R70
public import D37NoiseL21R00
public import D37NoiseL21R05
public import D37NoiseL21R10
public import D37NoiseL21R15
public import D37NoiseL21R20
public import D37NoiseL21R25
public import D37NoiseL21R30
public import D37NoiseL21R35
public import D37NoiseL21R40
public import D37NoiseL21R45
public import D37NoiseL21R50
public import D37NoiseL21R55
public import D37NoiseL21R60
public import D37NoiseL21R65
public import D37NoiseL21R70

/-! The 150 integer comparisons, with both full budgets. -/
@[expose] public section
namespace CollatzLocal.NoiseRaw
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def set20 : List Row := (((g20r00++(g20r05++g20r10))++((g20r15++g20r20)++(g20r25++g20r30)))++(((g20r35++g20r40)++(g20r45++g20r50))++((g20r55++g20r60)++(g20r65++g20r70))))

theorem all20 : All 124 set20 := (merge 124 _ _ (merge 124 _ _ (merge 124 _ _ checked_g20r00 (merge 124 _ _ checked_g20r05 checked_g20r10)) (merge 124 _ _ (merge 124 _ _ checked_g20r15 checked_g20r20) (merge 124 _ _ checked_g20r25 checked_g20r30))) (merge 124 _ _ (merge 124 _ _ (merge 124 _ _ checked_g20r35 checked_g20r40) (merge 124 _ _ checked_g20r45 checked_g20r50)) (merge 124 _ _ (merge 124 _ _ checked_g20r55 checked_g20r60) (merge 124 _ _ checked_g20r65 checked_g20r70))))
theorem sum20 : spent set20 75 = 5286750185610109236523 := by decide +kernel

#print axioms all20
#print axioms sum20

def set21 : List Row := (((g21r00++(g21r05++g21r10))++((g21r15++g21r20)++(g21r25++g21r30)))++(((g21r35++g21r40)++(g21r45++g21r50))++((g21r55++g21r60)++(g21r65++g21r70))))

theorem all21 : All 127 set21 := (merge 127 _ _ (merge 127 _ _ (merge 127 _ _ checked_g21r00 (merge 127 _ _ checked_g21r05 checked_g21r10)) (merge 127 _ _ (merge 127 _ _ checked_g21r15 checked_g21r20) (merge 127 _ _ checked_g21r25 checked_g21r30))) (merge 127 _ _ (merge 127 _ _ (merge 127 _ _ checked_g21r35 checked_g21r40) (merge 127 _ _ checked_g21r45 checked_g21r50)) (merge 127 _ _ (merge 127 _ _ checked_g21r55 checked_g21r60) (merge 127 _ _ checked_g21r65 checked_g21r70))))
theorem sum21 : spent set21 75 = 7468436138526746364498 := by decide +kernel

#print axioms all21
#print axioms sum21

end CollatzLocal.NoiseRaw
end
