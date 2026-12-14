module

public import Level.Descent.Thresholds.CalendarLower
public import Level.Descent.Thresholds.CalendarUpper

/-!
# Two short lists of rank bounds

A pair (a,h) gives the next rank bound and the local deviation allowance.
The two recurrences choose the next minimum on opposite sides of the block.
-/

@[expose] public section
namespace CollatzLocal.Descent.Record.Calendar

private def checkLower : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], b, v => decide (b = 620 ∧ v = 0)
  | (a,h)::xs, b, v => decide (92 * b ≤ h^2 ∧ 46 ≤ h ∧
      317 * b + 800 < 400 * (a+1) + 317 * h ∧ h ≤ v) && checkLower xs a (v-h)

private def checkUpper : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], b, v => decide (b = 1751 ∧ v = 131475)
  | (a,h)::xs, b, v => decide (92 * (b+4) ≤ h^2 ∧ 230 ≤ h ∧
      317 * (b+h) + 800 ≤ 400 * a ∧ 75 * 1099 + 8 * h ≤ v) && checkUpper xs a (v-8*h)

private theorem lower_list (xs : List (ℕ × ℕ)) {b v : ℕ} (hc : checkLower xs b v = true) :
    Lower b v := by
  induction xs generalizing b v with
  | nil =>
    rw [checkLower, decide_eq_true_eq] at hc
    rw [hc.1, hc.2]
    exact lower_begin
  | cons head xs ih =>
    obtain ⟨a,h⟩ := head
    rw [checkLower, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hs,hh,hr,hv⟩,hc⟩ := hc
    rw [← Nat.sub_add_cancel hv]
    exact lower_step (ih hc) hs hh hr

private theorem upper_list (xs : List (ℕ × ℕ)) {b v : ℕ} (hc : checkUpper xs b v = true) :
    Upper b v := by
  induction xs generalizing b v with
  | nil =>
    rw [checkUpper, decide_eq_true_eq] at hc
    rw [hc.1, hc.2]
    exact upper_begin
  | cons head xs ih =>
    obtain ⟨a,h⟩ := head
    rw [checkUpper, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hs,hh,hr,hv⟩,hc⟩ := hc
    have hv' : 8*h ≤ v := by omega
    rw [← Nat.sub_add_cancel hv']
    intro x t large
    exact upper_step (ih hc) hs hh hr (by omega) large

theorem full_lower : Lower 238000 33589 :=
  lower_list
  [(184908,4680),(143272,4125),(110667,3631),(85176,3191),(65284,2800),(49797,2451),
   (37769,2141),(28455,1865),(21270,1618),(15749,1399),(11528,1204),(8321,1030),
   (5902,875),(4095,737),(2760,614),(1789,504),(1098,406),(620,318)]
  (by decide +kernel)

theorem full_upper : Upper 238000 560171 :=
  upper_list
  [(192326,4680),(155755,4207),(126439,3786),(102909,3411),(83997,3078),(68773,2780),
   (56499,2516),(46585,2280),(38562,2071),(32056,1884),(26768,1718),(22460,1570),
   (18942,1438),(16061,1321),(13695,1216),(11746,1123),(10135,1040),(8800,966),
   (7690,900),(6764,842),(5989,790),(5338,743),(4789,702),(4325,665),
   (3931,632),(3595,602),(3308,576),(3062,552),(2851,532),(2668,513),
   (2510,496),(2373,481),(2254,468),(2150,456),(2060,446),(1981,436),
   (1912,428),(1851,420),(1798,414),(1751,408)]
  (by decide +kernel)

end CollatzLocal.Descent.Record.Calendar
end
