module
public import D37MeanLink
public import D37MeanPin220
import D37MeanJoin236
import D37MeanRun234
import D37MeanRun232
import D37MeanRun230
import D37MeanRun228
import D37MeanRun226
import D37MeanRun224
import D37MeanRun222
import D37MeanRun220

public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem seen220 : actual 220 = row220 := run220 (run222 (run224 (run226 (run228 (run230 (run232 (run234 (seen236))))))))
#print axioms seen220
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
