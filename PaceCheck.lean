module

public import PaceData

/-! Every packed row, including all three possible top lifts. -/

@[expose] public section
namespace CollatzLocal.Narrow.Renew.Fast

open Pack

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

private theorem test0at0 : Cover (check 0) 0 9 :=
  Cover.kernel (by decide +kernel)

private theorem test0at9 : Cover (check 0) 9 9 :=
  Cover.kernel (by decide +kernel)

private theorem test0at18 : Cover (check 0) 18 9 :=
  Cover.kernel (by decide +kernel)

theorem credit0 : Cover (check 0) 0 27 :=
  (Cover.append test0at0 (Cover.append test0at9 test0at18))

private theorem test1at0 : Cover (check 1) 0 9 :=
  Cover.kernel (by decide +kernel)

private theorem test1at9 : Cover (check 1) 9 9 :=
  Cover.kernel (by decide +kernel)

private theorem test1at18 : Cover (check 1) 18 9 :=
  Cover.kernel (by decide +kernel)

theorem credit1 : Cover (check 1) 0 27 :=
  (Cover.append test1at0 (Cover.append test1at9 test1at18))

private theorem test2at0 : Cover (check 2) 0 9 :=
  Cover.kernel (by decide +kernel)

private theorem test2at9 : Cover (check 2) 9 9 :=
  Cover.kernel (by decide +kernel)

private theorem test2at18 : Cover (check 2) 18 9 :=
  Cover.kernel (by decide +kernel)

theorem credit2 : Cover (check 2) 0 27 :=
  (Cover.append test2at0 (Cover.append test2at9 test2at18))

private theorem test3at0 : Cover (check 3) 0 9 :=
  Cover.kernel (by decide +kernel)

private theorem test3at9 : Cover (check 3) 9 9 :=
  Cover.kernel (by decide +kernel)

private theorem test3at18 : Cover (check 3) 18 9 :=
  Cover.kernel (by decide +kernel)

theorem credit3 : Cover (check 3) 0 27 :=
  (Cover.append test3at0 (Cover.append test3at9 test3at18))

private theorem test4at0 : Cover (check 4) 0 9 :=
  Cover.kernel (by decide +kernel)

private theorem test4at9 : Cover (check 4) 9 9 :=
  Cover.kernel (by decide +kernel)

private theorem test4at18 : Cover (check 4) 18 9 :=
  Cover.kernel (by decide +kernel)

theorem credit4 : Cover (check 4) 0 27 :=
  (Cover.append test4at0 (Cover.append test4at9 test4at18))

private theorem test5at0 : Cover (check 5) 0 9 :=
  Cover.kernel (by decide +kernel)

private theorem test5at9 : Cover (check 5) 9 9 :=
  Cover.kernel (by decide +kernel)

private theorem test5at18 : Cover (check 5) 18 9 :=
  Cover.kernel (by decide +kernel)

theorem credit5 : Cover (check 5) 0 27 :=
  (Cover.append test5at0 (Cover.append test5at9 test5at18))

private theorem test6at0 : Cover (check 6) 0 9 :=
  Cover.kernel (by decide +kernel)

private theorem test6at9 : Cover (check 6) 9 9 :=
  Cover.kernel (by decide +kernel)

private theorem test6at18 : Cover (check 6) 18 9 :=
  Cover.kernel (by decide +kernel)

theorem credit6 : Cover (check 6) 0 27 :=
  (Cover.append test6at0 (Cover.append test6at9 test6at18))

private theorem test7at0 : Cover (check 7) 0 9 :=
  Cover.kernel (by decide +kernel)

private theorem test7at9 : Cover (check 7) 9 9 :=
  Cover.kernel (by decide +kernel)

private theorem test7at18 : Cover (check 7) 18 9 :=
  Cover.kernel (by decide +kernel)

theorem credit7 : Cover (check 7) 0 27 :=
  (Cover.append test7at0 (Cover.append test7at9 test7at18))

private theorem test8at0 : Cover (check 8) 0 9 :=
  Cover.kernel (by decide +kernel)

private theorem test8at9 : Cover (check 8) 9 9 :=
  Cover.kernel (by decide +kernel)

private theorem test8at18 : Cover (check 8) 18 9 :=
  Cover.kernel (by decide +kernel)

theorem credit8 : Cover (check 8) 0 27 :=
  (Cover.append test8at0 (Cover.append test8at9 test8at18))

private theorem test9at0 : Cover (check 9) 0 9 :=
  Cover.kernel (by decide +kernel)

private theorem test9at9 : Cover (check 9) 9 9 :=
  Cover.kernel (by decide +kernel)

private theorem test9at18 : Cover (check 9) 18 9 :=
  Cover.kernel (by decide +kernel)

theorem credit9 : Cover (check 9) 0 27 :=
  (Cover.append test9at0 (Cover.append test9at9 test9at18))

private theorem test10at0 : Cover (check 10) 0 9 :=
  Cover.kernel (by decide +kernel)

private theorem test10at9 : Cover (check 10) 9 9 :=
  Cover.kernel (by decide +kernel)

private theorem test10at18 : Cover (check 10) 18 9 :=
  Cover.kernel (by decide +kernel)

theorem credit10 : Cover (check 10) 0 27 :=
  (Cover.append test10at0 (Cover.append test10at9 test10at18))

private theorem test11at0 : Cover (check 11) 0 9 :=
  Cover.kernel (by decide +kernel)

private theorem test11at9 : Cover (check 11) 9 9 :=
  Cover.kernel (by decide +kernel)

private theorem test11at18 : Cover (check 11) 18 9 :=
  Cover.kernel (by decide +kernel)

theorem credit11 : Cover (check 11) 0 27 :=
  (Cover.append test11at0 (Cover.append test11at9 test11at18))

private theorem test12at0 : Cover (check 12) 0 9 :=
  Cover.kernel (by decide +kernel)

private theorem test12at9 : Cover (check 12) 9 9 :=
  Cover.kernel (by decide +kernel)

private theorem test12at18 : Cover (check 12) 18 9 :=
  Cover.kernel (by decide +kernel)

theorem credit12 : Cover (check 12) 0 27 :=
  (Cover.append test12at0 (Cover.append test12at9 test12at18))

private theorem test13at0 : Cover (check 13) 0 9 :=
  Cover.kernel (by decide +kernel)

private theorem test13at9 : Cover (check 13) 9 9 :=
  Cover.kernel (by decide +kernel)

private theorem test13at18 : Cover (check 13) 18 9 :=
  Cover.kernel (by decide +kernel)

theorem credit13 : Cover (check 13) 0 27 :=
  (Cover.append test13at0 (Cover.append test13at9 test13at18))

private theorem test14at0 : Cover (check 14) 0 9 :=
  Cover.kernel (by decide +kernel)

private theorem test14at9 : Cover (check 14) 9 9 :=
  Cover.kernel (by decide +kernel)

private theorem test14at18 : Cover (check 14) 18 9 :=
  Cover.kernel (by decide +kernel)

theorem credit14 : Cover (check 14) 0 27 :=
  (Cover.append test14at0 (Cover.append test14at9 test14at18))

private theorem test15at0 : Cover (check 15) 0 9 :=
  Cover.kernel (by decide +kernel)

private theorem test15at9 : Cover (check 15) 9 9 :=
  Cover.kernel (by decide +kernel)

private theorem test15at18 : Cover (check 15) 18 9 :=
  Cover.kernel (by decide +kernel)

theorem credit15 : Cover (check 15) 0 27 :=
  (Cover.append test15at0 (Cover.append test15at9 test15at18))

private theorem test16at0 : Cover (check 16) 0 9 :=
  Cover.kernel (by decide +kernel)

private theorem test16at9 : Cover (check 16) 9 9 :=
  Cover.kernel (by decide +kernel)

private theorem test16at18 : Cover (check 16) 18 9 :=
  Cover.kernel (by decide +kernel)

theorem credit16 : Cover (check 16) 0 27 :=
  (Cover.append test16at0 (Cover.append test16at9 test16at18))

private theorem test17at0 : Cover (check 17) 0 9 :=
  Cover.kernel (by decide +kernel)

private theorem test17at9 : Cover (check 17) 9 9 :=
  Cover.kernel (by decide +kernel)

private theorem test17at18 : Cover (check 17) 18 9 :=
  Cover.kernel (by decide +kernel)

theorem credit17 : Cover (check 17) 0 27 :=
  (Cover.append test17at0 (Cover.append test17at9 test17at18))

private theorem test18at0 : Cover (check 18) 0 9 :=
  Cover.kernel (by decide +kernel)

private theorem test18at9 : Cover (check 18) 9 9 :=
  Cover.kernel (by decide +kernel)

private theorem test18at18 : Cover (check 18) 18 9 :=
  Cover.kernel (by decide +kernel)

theorem credit18 : Cover (check 18) 0 27 :=
  (Cover.append test18at0 (Cover.append test18at9 test18at18))

private theorem test19at0 : Cover (check 19) 0 9 :=
  Cover.kernel (by decide +kernel)

private theorem test19at9 : Cover (check 19) 9 9 :=
  Cover.kernel (by decide +kernel)

private theorem test19at18 : Cover (check 19) 18 9 :=
  Cover.kernel (by decide +kernel)

theorem credit19 : Cover (check 19) 0 27 :=
  (Cover.append test19at0 (Cover.append test19at9 test19at18))

private theorem test20at0 : Cover (check 20) 0 9 :=
  Cover.kernel (by decide +kernel)

private theorem test20at9 : Cover (check 20) 9 9 :=
  Cover.kernel (by decide +kernel)

private theorem test20at18 : Cover (check 20) 18 9 :=
  Cover.kernel (by decide +kernel)

theorem credit20 : Cover (check 20) 0 27 :=
  (Cover.append test20at0 (Cover.append test20at9 test20at18))

private theorem test21at0 : Cover (check 21) 0 9 :=
  Cover.kernel (by decide +kernel)

private theorem test21at9 : Cover (check 21) 9 9 :=
  Cover.kernel (by decide +kernel)

private theorem test21at18 : Cover (check 21) 18 9 :=
  Cover.kernel (by decide +kernel)

theorem credit21 : Cover (check 21) 0 27 :=
  (Cover.append test21at0 (Cover.append test21at9 test21at18))

private theorem test22at0 : Cover (check 22) 0 9 :=
  Cover.kernel (by decide +kernel)

private theorem test22at9 : Cover (check 22) 9 9 :=
  Cover.kernel (by decide +kernel)

private theorem test22at18 : Cover (check 22) 18 9 :=
  Cover.kernel (by decide +kernel)

theorem credit22 : Cover (check 22) 0 27 :=
  (Cover.append test22at0 (Cover.append test22at9 test22at18))

private theorem test23at0 : Cover (check 23) 0 9 :=
  Cover.kernel (by decide +kernel)

private theorem test23at9 : Cover (check 23) 9 9 :=
  Cover.kernel (by decide +kernel)

private theorem test23at18 : Cover (check 23) 18 9 :=
  Cover.kernel (by decide +kernel)

theorem credit23 : Cover (check 23) 0 27 :=
  (Cover.append test23at0 (Cover.append test23at9 test23at18))

private theorem test24at0 : Cover (check 24) 0 9 :=
  Cover.kernel (by decide +kernel)

private theorem test24at9 : Cover (check 24) 9 9 :=
  Cover.kernel (by decide +kernel)

private theorem test24at18 : Cover (check 24) 18 9 :=
  Cover.kernel (by decide +kernel)

theorem credit24 : Cover (check 24) 0 27 :=
  (Cover.append test24at0 (Cover.append test24at9 test24at18))

private theorem test25at0 : Cover (check 25) 0 9 :=
  Cover.kernel (by decide +kernel)

private theorem test25at9 : Cover (check 25) 9 9 :=
  Cover.kernel (by decide +kernel)

private theorem test25at18 : Cover (check 25) 18 9 :=
  Cover.kernel (by decide +kernel)

theorem credit25 : Cover (check 25) 0 27 :=
  (Cover.append test25at0 (Cover.append test25at9 test25at18))

private theorem test26at0 : Cover (check 26) 0 9 :=
  Cover.kernel (by decide +kernel)

private theorem test26at9 : Cover (check 26) 9 9 :=
  Cover.kernel (by decide +kernel)

private theorem test26at18 : Cover (check 26) 18 9 :=
  Cover.kernel (by decide +kernel)

theorem credit26 : Cover (check 26) 0 27 :=
  (Cover.append test26at0 (Cover.append test26at9 test26at18))

theorem coverage (c : Nat) (hc : c ≤ 26) : Cover (check c) 0 27 := by
  have h : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14 ∨ c = 15 ∨ c = 16 ∨ c = 17 ∨ c = 18 ∨ c = 19 ∨ c = 20 ∨ c = 21 ∨ c = 22 ∨ c = 23 ∨ c = 24 ∨ c = 25 ∨ c = 26 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact credit0
  · exact credit1
  · exact credit2
  · exact credit3
  · exact credit4
  · exact credit5
  · exact credit6
  · exact credit7
  · exact credit8
  · exact credit9
  · exact credit10
  · exact credit11
  · exact credit12
  · exact credit13
  · exact credit14
  · exact credit15
  · exact credit16
  · exact credit17
  · exact credit18
  · exact credit19
  · exact credit20
  · exact credit21
  · exact credit22
  · exact credit23
  · exact credit24
  · exact credit25
  · exact credit26

#print axioms coverage
end CollatzLocal.Narrow.Renew.Fast
end
