module
public import D37MeanFY000
public import D37MeanFY001
public import D37MeanFY002
public import D37MeanFY003
public import D37MeanFY004
public import D37MeanFY005
public import D37MeanFY006
public import D37MeanFY007
public import D37MeanFY008
public import D37MeanFY009
public import D37MeanFY010
public import D37MeanFY011
public import D37MeanFY012
public import D37MeanFY013
public import D37MeanFY014
public import D37MeanFY015
public import D37MeanFY016
public import D37MeanFY017
public import D37MeanFY018
public import D37MeanFY019
public import D37MeanFY020
public import D37MeanFY021
public import D37MeanFY022
public import D37MeanFY023
public import D37MeanFY024
public import D37MeanFY025
public import D37MeanFY026
public import D37MeanFY027
public import D37MeanFY028
public import D37MeanFY029
public import D37MeanFY030
public import D37MeanFY031
public import D37MeanFY032
public import D37MeanFY033
public import D37MeanFY034
public import D37MeanFY035
public import D37MeanFY036
public import D37MeanFY037
public import D37MeanFY038
public import D37MeanFY039
public import D37MeanFY040
public import D37MeanFY041
public import D37MeanFY042
public import D37MeanFY043
public import D37MeanFY044
public import D37MeanFY045
public import D37MeanFY046
public import D37MeanFY047
public import D37MeanFY048
public import D37MeanFY049
public import D37MeanFY050
public import D37MeanFY051
public import D37MeanFY052
public import D37MeanFY053
public import D37MeanFY054
public import D37MeanFY055
public import D37MeanFY056
public import D37MeanFY057
public import D37MeanFY058
public import D37MeanFY059
public import D37MeanFY060
public import D37MeanFY061
public import D37MeanFY062
public import D37MeanFY063
public import D37MeanFY064
public import D37MeanFY065
public import D37MeanFY066
public import D37MeanFY067
public import D37MeanFY068
public import D37MeanFY069
public import D37MeanFY070
public import D37MeanFY071
public import D37MeanFY072
public import D37MeanFY073
public import D37MeanFY074
public import D37MeanFY075
public import D37MeanFY076
public import D37MeanFY077
public import D37MeanFY078
public import D37MeanFY079
public import D37MeanFY080
public import D37MeanFY081
public import D37MeanFY082
public import D37MeanFY083
public import D37MeanFY084
public import D37MeanFY085
public import D37MeanFY086
public import D37MeanFY087
public import D37MeanFY088
public import D37MeanFY089
public import D37MeanFY090
public import D37MeanFY091
public import D37MeanFY092
public import D37MeanFY093
public import D37MeanFY094
public import D37MeanCoarse

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

theorem stationary : Stationary profile := by
  obtain ⟨a,b,c,d,e⟩ := ends
  refine ⟨a,b,c,d,e,?_⟩
  have h : ∀ i < N, Fine profile (0+i) :=
    (combine (combine (combine (combine (combine (combine fine0 fine1) (combine fine2 (combine fine3 fine4))) (combine (combine fine5 (combine fine6 fine7)) (combine fine8 (combine fine9 fine10)))) (combine (combine (combine fine11 (combine fine12 fine13)) (combine fine14 (combine fine15 fine16))) (combine (combine fine17 (combine fine18 fine19)) (combine fine20 (combine fine21 fine22))))) (combine (combine (combine (combine fine23 (combine fine24 fine25)) (combine fine26 (combine fine27 fine28))) (combine (combine fine29 (combine fine30 fine31)) (combine fine32 (combine fine33 fine34)))) (combine (combine (combine fine35 (combine fine36 fine37)) (combine fine38 (combine fine39 fine40))) (combine (combine fine41 (combine fine42 fine43)) (combine fine44 (combine fine45 fine46)))))) (combine (combine (combine (combine (combine fine47 (combine fine48 fine49)) (combine fine50 (combine fine51 fine52))) (combine (combine fine53 (combine fine54 fine55)) (combine fine56 (combine fine57 fine58)))) (combine (combine (combine fine59 (combine fine60 fine61)) (combine fine62 (combine fine63 fine64))) (combine (combine fine65 (combine fine66 fine67)) (combine fine68 (combine fine69 fine70))))) (combine (combine (combine (combine fine71 (combine fine72 fine73)) (combine fine74 (combine fine75 fine76))) (combine (combine fine77 (combine fine78 fine79)) (combine fine80 (combine fine81 fine82)))) (combine (combine (combine fine83 (combine fine84 fine85)) (combine fine86 (combine fine87 fine88))) (combine (combine fine89 (combine fine90 fine91)) (combine fine92 (combine fine93 fine94)))))))
  simpa only [Nat.zero_add] using h

theorem geometry_ok : ∀ i < M, Coarse i := by simpa only [Nat.zero_add,M] using cells

#print axioms stationary
#print axioms geometry_ok
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
