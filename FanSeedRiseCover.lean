module
public import FanSeedRiseFace00
public import FanSeedRiseFace01
public import FanSeedRiseFace02
public import FanSeedRiseFace03
public import FanSeedRiseFace04
public import FanSeedRiseFace05
public import FanSeedRiseFace06
public import FanSeedRiseFace07
public import FanSeedRiseFace08
public import FanSeedRiseFace09
public import FanSeedRiseFace10
public import FanSeedRiseFace11
public import FanSeedRiseFace12
public import FanSeedRiseFace13
public import FanSeedRiseFace14
public import FanSeedRiseFace15
public import FanSeedRiseFace16
public import FanSeedRiseFace17
public import FanSeedRiseFace18
public import FanSeedRiseFace19
public import FanSeedRiseFace20
public import FanSeedRiseFace21
public import FanSeedRiseFace22
public import FanSeedRiseFace23
public import FanSeedRiseFace24
public import FanSeedRiseFace25
public import FanSeedRiseFace26

public section
namespace CollatzLocal.Frugal.Rise.Gain.Books.Account
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

theorem tour : Run bank 0 729 0 :=
  Run.join
    (Run.join
      (Run.join
        (Run.join
          (arc0)
          (Run.join
            (arc1)
            (arc2)))
        (Run.join
          (arc3)
          (Run.join
            (arc4)
            (arc5))))
      (Run.join
        (Run.join
          (arc6)
          (Run.join
            (arc7)
            (arc8)))
        (Run.join
          (Run.join
            (arc9)
            (arc10))
          (Run.join
            (arc11)
            (arc12)))))
    (Run.join
      (Run.join
        (Run.join
          (arc13)
          (Run.join
            (arc14)
            (arc15)))
        (Run.join
          (Run.join
            (arc16)
            (arc17))
          (Run.join
            (arc18)
            (arc19))))
      (Run.join
        (Run.join
          (arc20)
          (Run.join
            (arc21)
            (arc22)))
        (Run.join
          (Run.join
            (arc23)
            (arc24))
          (Run.join
            (arc25)
            (arc26)))))
#print axioms tour

end CollatzLocal.Frugal.Rise.Gain.Books.Account
end
