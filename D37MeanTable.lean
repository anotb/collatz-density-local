module
public import D37MeanFX00
public import D37MeanFX01
public import D37MeanFX02
public import D37MeanFX03
public import D37MeanFX04
public import D37MeanFX05
public import D37MeanFX06
public import D37MeanFX07
public import D37MeanFX08
public import D37MeanFX09
public import D37MeanFX10
public import D37MeanFX11
public import D37MeanFX12
public import D37MeanFX13
public import D37MeanFX14
public import D37MeanFX15
public import D37MeanFX16
public import D37MeanFX17
public import D37MeanFX18
public import D37MeanFX19
public import D37MeanFX20
public import D37MeanFX21
public import D37MeanFX22
public import D37MeanFX23

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

def data (i : Nat) : Nat :=
  if (i/512) < 12 then
    if (i/512) < 6 then
      if (i/512) < 3 then
        if (i/512) < 1 then
          table0 i
        else
          if (i/512) < 2 then
            table1 i
          else
            table2 i
      else
        if (i/512) < 4 then
          table3 i
        else
          if (i/512) < 5 then
            table4 i
          else
            table5 i
    else
      if (i/512) < 9 then
        if (i/512) < 7 then
          table6 i
        else
          if (i/512) < 8 then
            table7 i
          else
            table8 i
      else
        if (i/512) < 10 then
          table9 i
        else
          if (i/512) < 11 then
            table10 i
          else
            table11 i
  else
    if (i/512) < 18 then
      if (i/512) < 15 then
        if (i/512) < 13 then
          table12 i
        else
          if (i/512) < 14 then
            table13 i
          else
            table14 i
      else
        if (i/512) < 16 then
          table15 i
        else
          if (i/512) < 17 then
            table16 i
          else
            table17 i
    else
      if (i/512) < 21 then
        if (i/512) < 19 then
          table18 i
        else
          if (i/512) < 20 then
            table19 i
          else
            table20 i
      else
        if (i/512) < 22 then
          table21 i
        else
          if (i/512) < 23 then
            table22 i
          else
            table23 i

def profile (i : Nat) := (data (i/64) >>> (224*(i%64))) % 2^224

theorem ends : point (profile 0) = 0 ∧ point (profile N) = 2^30 ∧ mass (profile 0) = 0 ∧
    mass (profile N) = volume ∧ weight (profile N) = 0 := by decide +kernel
#print axioms ends
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
