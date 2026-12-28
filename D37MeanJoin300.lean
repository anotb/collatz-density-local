module
public import D37MeanLink
public import D37MeanPin300
import D37MeanJoin316
import D37MeanRun314
import D37MeanRun312
import D37MeanRun310
import D37MeanRun308
import D37MeanRun306
import D37MeanRun304
import D37MeanRun302
import D37MeanRun300

public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem seen300 : actual 300 = row300 := run300 (run302 (run304 (run306 (run308 (run310 (run312 (run314 (seen316))))))))
#print axioms seen300
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
