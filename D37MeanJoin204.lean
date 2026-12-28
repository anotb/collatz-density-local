module
public import D37MeanLink
public import D37MeanPin204
import D37MeanJoin220
import D37MeanRun218
import D37MeanRun216
import D37MeanRun214
import D37MeanRun212
import D37MeanRun210
import D37MeanRun208
import D37MeanRun206
import D37MeanRun204

public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem seen204 : actual 204 = row204 := run204 (run206 (run208 (run210 (run212 (run214 (run216 (run218 (seen220))))))))
#print axioms seen204
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
