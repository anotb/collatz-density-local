module
public import D37MeanLink
public import D37MeanPin508
import D37MeanJoin524
import D37MeanRun522
import D37MeanRun520
import D37MeanRun518
import D37MeanRun516
import D37MeanRun514
import D37MeanRun512
import D37MeanRun510
import D37MeanRun508

public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem seen508 : actual 508 = row508 := run508 (run510 (run512 (run514 (run516 (run518 (run520 (run522 (seen524))))))))
#print axioms seen508
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
