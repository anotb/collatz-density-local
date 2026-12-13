module

public import Level.Schedules.Up6
public import Level.Schedules.Transfer
public import Level.Header.Verified

/-!
# Fixed-cost routing through the checked price bands
-/

@[expose] public section
namespace FourRoute.Wide

namespace Warm

theorem descent {P : ℕ → ℕ → ℕ → Prop} (h : Step false P) (hi : P 99653 0 20795) :
    P 106173 106447736 690 :=
  down2 h (down1 h hi)

theorem ascent {P : ℕ → ℕ → ℕ → Prop} (h : Step true P) (hi : P 106173 106447736 690) :
    P 132643 607836582 1328927 :=
  up6 h (up5 h (up4 h (up3 h (up2 h (up1 h hi)))))

end Warm

theorem warm {G : ℕ → Prop} (h : Good 99652 G 99653 0 20795) :
    BadReal 99652 G 132643 607836582 (1328927 / 1000) := by
  have hturn := good_to_bad (Warm.descent (good_step verified _ G) h)
  have hend := Warm.ascent (bad_step verified _ G) hturn
  unfold Bad at hend
  rw [show ((1328927 : ℕ) : ℝ) = 1328927 by norm_num] at hend
  exact hend

end FourRoute.Wide
end
