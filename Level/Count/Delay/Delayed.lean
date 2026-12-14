module

public import Level.Count.Delay.DelayedRows
public import Level.Count.Delay.DelayedShort
public import Level.Count.Delay.DelayedIntervals
public import Level.Count.Forecast.Suffix

/-! Delayed packet bounds through depth 525. -/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed

theorem rows : DelayRows 525 :=
  reassemble (fun hs ht hu ha hb => sign_row hs ht hu ha hb)
    (fun hs ht hu ha hb hx => Short.triggers hs ht hu ha hb hx)
    (fun _ _ hm hl hu => by
      simpa only [Long.amount,Long.unit,Nat.cast_pow,Nat.cast_ofNat] using Suffix.fare hm hl hu)
    Window.lower Window.upper

end CollatzLocal.Narrow.Delayed
end
