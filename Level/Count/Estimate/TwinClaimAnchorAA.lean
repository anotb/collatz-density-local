module

public import Level.Count.Estimate.TwinClaimWalk

/-! # The unmarked estimate at binary skip 61 -/

@[expose] public section
namespace CollatzLocal.Narrow.TwinClaim
open Twin

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
set_option linter.style.longLine false

private theorem at61p0l10c0 : Cell 61 644 0 10 3 false 0 := by
  apply run_cell (p := warm 0 10 61) (h := 2) (ports := []) (f := 40)
    (bits := 0x323200323300320000323232000032003232000000323300320032320032000032330032003232003200000000) rfl (by exact True.intro)
  decide +kernel

private theorem at61p0l10c1 : Cell 61 644 0 10 3 false 1 := by
  apply run_cell (p := warm 0 10 61) (h := 2) (ports := []) (f := 40)
    (bits := 0x3332320000323300320000323200320032320000003232003233003200003233003200323200000000) rfl (by exact True.intro)
  decide +kernel

private theorem at61p0l10c2 : Cell 61 644 0 10 3 true 0 := by
  apply run_cell (p := warm 0 10 61) (h := 2) (ports := []) (f := 40)
    (bits := 0x32323200003233320000320000323332000032003232003232000000003332003233320032000032320000003234320032000032003232003300000000) rfl (by exact True.intro)
  decide +kernel

private theorem at61p0l10c3 : Cell 61 644 0 10 3 true 1 := by
  apply run_cell (p := warm 0 10 61) (h := 2) (ports := []) (f := 40)
    (bits := 0x333232000032343200320032000032320000003232320000320033323200000000323200323200003235320032003200320000320000323332000032003232003300000000) rfl (by exact True.intro)
  decide +kernel

theorem at61p0l10 : Sector 61 644 0 10 :=
  roots at61p0l10c0 at61p0l10c1 at61p0l10c2 at61p0l10c3

private theorem at61p1l10c0 : Cell 61 644 1 10 3 false 0 := by
  apply run_cell (p := warm 1 10 61) (h := 2) (ports := []) (f := 40)
    (bits := 0x313100313100003131003200003131003200313200310032000000) rfl (by exact True.intro)
  decide +kernel

private theorem at61p1l10c1 : Cell 61 644 1 10 3 false 1 := by
  apply run_cell (p := warm 1 10 61) (h := 2) (ports := []) (f := 40)
    (bits := 0x31310032003131003100003131003131000032310032000000) rfl (by exact True.intro)
  decide +kernel

private theorem at61p1l10c2 : Cell 61 644 1 10 3 true 0 := by
  apply run_cell (p := warm 1 10 61) (h := 2) (ports := []) (f := 40)
    (bits := 0x32313531003100310031000031000032310031310000003232310000323100313100000000) rfl (by exact True.intro)
  decide +kernel

private theorem at61p1l10c3 : Cell 61 644 1 10 3 true 1 := by
  apply run_cell (p := warm 1 10 61) (h := 2) (ports := []) (f := 40)
    (bits := 0x313100313331000031000032313100000031310032310000313331003100003100313100000000) rfl (by exact True.intro)
  decide +kernel

theorem at61p1l10 : Sector 61 644 1 10 :=
  roots at61p1l10c0 at61p1l10c1 at61p1l10c2 at61p1l10c3

end CollatzLocal.Narrow.TwinClaim
end
