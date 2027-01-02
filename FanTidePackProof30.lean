module
public import FanTidePackChain
public import FanTidePackC30At01
public import FanTidePackC30At13
public import FanTidePackC30At25
public import FanTidePackC30At37
public import FanTidePackC30At49
public import FanTidePackC30At61

public section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack.Raw
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option exponentiation.threshold 1500000

theorem paid30 : Proof 13 3 0 := by
  have step0 : Chain 13 3 0 0 nil nil nil nil := .init
  have step1 : Chain 13 3 0 1 v30t01 nil nil nil := .next step0 c30t01
  have step2 : Chain 13 3 0 2 v30t02 v30t01 nil nil := .next step1 c30t02
  have step3 : Chain 13 3 0 3 v30t03 v30t02 v30t01 nil := .next step2 c30t03
  have step4 : Chain 13 3 0 4 v30t04 v30t03 v30t02 v30t01 := .next step3 c30t04
  have step5 : Chain 13 3 0 5 v30t05 v30t04 v30t03 v30t02 := .next step4 c30t05
  have step6 : Chain 13 3 0 6 v30t06 v30t05 v30t04 v30t03 := .next step5 c30t06
  have step7 : Chain 13 3 0 7 v30t07 v30t06 v30t05 v30t04 := .next step6 c30t07
  have step8 : Chain 13 3 0 8 v30t08 v30t07 v30t06 v30t05 := .next step7 c30t08
  have step9 : Chain 13 3 0 9 v30t09 v30t08 v30t07 v30t06 := .next step8 c30t09
  have step10 : Chain 13 3 0 10 v30t10 v30t09 v30t08 v30t07 := .next step9 c30t10
  have step11 : Chain 13 3 0 11 v30t11 v30t10 v30t09 v30t08 := .next step10 c30t11
  have step12 : Chain 13 3 0 12 v30t12 v30t11 v30t10 v30t09 := .next step11 c30t12
  have step13 : Chain 13 3 0 13 v30t13 v30t12 v30t11 v30t10 := .next step12 c30t13
  have step14 : Chain 13 3 0 14 v30t14 v30t13 v30t12 v30t11 := .next step13 c30t14
  have step15 : Chain 13 3 0 15 v30t15 v30t14 v30t13 v30t12 := .next step14 c30t15
  have step16 : Chain 13 3 0 16 v30t16 v30t15 v30t14 v30t13 := .next step15 c30t16
  have step17 : Chain 13 3 0 17 v30t17 v30t16 v30t15 v30t14 := .next step16 c30t17
  have step18 : Chain 13 3 0 18 v30t18 v30t17 v30t16 v30t15 := .next step17 c30t18
  have step19 : Chain 13 3 0 19 v30t19 v30t18 v30t17 v30t16 := .next step18 c30t19
  have step20 : Chain 13 3 0 20 v30t20 v30t19 v30t18 v30t17 := .next step19 c30t20
  have step21 : Chain 13 3 0 21 v30t21 v30t20 v30t19 v30t18 := .next step20 c30t21
  have step22 : Chain 13 3 0 22 v30t22 v30t21 v30t20 v30t19 := .next step21 c30t22
  have step23 : Chain 13 3 0 23 v30t23 v30t22 v30t21 v30t20 := .next step22 c30t23
  have step24 : Chain 13 3 0 24 v30t24 v30t23 v30t22 v30t21 := .next step23 c30t24
  have step25 : Chain 13 3 0 25 v30t25 v30t24 v30t23 v30t22 := .next step24 c30t25
  have step26 : Chain 13 3 0 26 v30t26 v30t25 v30t24 v30t23 := .next step25 c30t26
  have step27 : Chain 13 3 0 27 v30t27 v30t26 v30t25 v30t24 := .next step26 c30t27
  have step28 : Chain 13 3 0 28 v30t28 v30t27 v30t26 v30t25 := .next step27 c30t28
  have step29 : Chain 13 3 0 29 v30t29 v30t28 v30t27 v30t26 := .next step28 c30t29
  have step30 : Chain 13 3 0 30 v30t30 v30t29 v30t28 v30t27 := .next step29 c30t30
  have step31 : Chain 13 3 0 31 v30t31 v30t30 v30t29 v30t28 := .next step30 c30t31
  have step32 : Chain 13 3 0 32 v30t32 v30t31 v30t30 v30t29 := .next step31 c30t32
  have step33 : Chain 13 3 0 33 v30t33 v30t32 v30t31 v30t30 := .next step32 c30t33
  have step34 : Chain 13 3 0 34 v30t34 v30t33 v30t32 v30t31 := .next step33 c30t34
  have step35 : Chain 13 3 0 35 v30t35 v30t34 v30t33 v30t32 := .next step34 c30t35
  have step36 : Chain 13 3 0 36 v30t36 v30t35 v30t34 v30t33 := .next step35 c30t36
  have step37 : Chain 13 3 0 37 v30t37 v30t36 v30t35 v30t34 := .next step36 c30t37
  have step38 : Chain 13 3 0 38 v30t38 v30t37 v30t36 v30t35 := .next step37 c30t38
  have step39 : Chain 13 3 0 39 v30t39 v30t38 v30t37 v30t36 := .next step38 c30t39
  have step40 : Chain 13 3 0 40 v30t40 v30t39 v30t38 v30t37 := .next step39 c30t40
  have step41 : Chain 13 3 0 41 v30t41 v30t40 v30t39 v30t38 := .next step40 c30t41
  have step42 : Chain 13 3 0 42 v30t42 v30t41 v30t40 v30t39 := .next step41 c30t42
  have step43 : Chain 13 3 0 43 v30t43 v30t42 v30t41 v30t40 := .next step42 c30t43
  have step44 : Chain 13 3 0 44 v30t44 v30t43 v30t42 v30t41 := .next step43 c30t44
  have step45 : Chain 13 3 0 45 v30t45 v30t44 v30t43 v30t42 := .next step44 c30t45
  have step46 : Chain 13 3 0 46 v30t46 v30t45 v30t44 v30t43 := .next step45 c30t46
  have step47 : Chain 13 3 0 47 v30t47 v30t46 v30t45 v30t44 := .next step46 c30t47
  have step48 : Chain 13 3 0 48 v30t48 v30t47 v30t46 v30t45 := .next step47 c30t48
  have step49 : Chain 13 3 0 49 v30t49 v30t48 v30t47 v30t46 := .next step48 c30t49
  have step50 : Chain 13 3 0 50 v30t50 v30t49 v30t48 v30t47 := .next step49 c30t50
  have step51 : Chain 13 3 0 51 v30t51 v30t50 v30t49 v30t48 := .next step50 c30t51
  have step52 : Chain 13 3 0 52 v30t52 v30t51 v30t50 v30t49 := .next step51 c30t52
  have step53 : Chain 13 3 0 53 v30t53 v30t52 v30t51 v30t50 := .next step52 c30t53
  have step54 : Chain 13 3 0 54 v30t54 v30t53 v30t52 v30t51 := .next step53 c30t54
  have step55 : Chain 13 3 0 55 v30t55 v30t54 v30t53 v30t52 := .next step54 c30t55
  have step56 : Chain 13 3 0 56 v30t56 v30t55 v30t54 v30t53 := .next step55 c30t56
  have step57 : Chain 13 3 0 57 v30t57 v30t56 v30t55 v30t54 := .next step56 c30t57
  have step58 : Chain 13 3 0 58 v30t58 v30t57 v30t56 v30t55 := .next step57 c30t58
  have step59 : Chain 13 3 0 59 v30t59 v30t58 v30t57 v30t56 := .next step58 c30t59
  have step60 : Chain 13 3 0 60 v30t60 v30t59 v30t58 v30t57 := .next step59 c30t60
  have step61 : Chain 13 3 0 61 v30t61 v30t60 v30t59 v30t58 := .next step60 c30t61
  have step62 : Chain 13 3 0 62 v30t62 v30t61 v30t60 v30t59 := .next step61 c30t62
  have step63 : Chain 13 3 0 63 v30t63 v30t62 v30t61 v30t60 := .next step62 c30t63
  have step64 : Chain 13 3 0 64 v30t64 v30t63 v30t62 v30t61 := .next step63 c30t64
  have step65 : Chain 13 3 0 65 v30t65 v30t64 v30t63 v30t62 := .next step64 c30t65
  have step66 : Chain 13 3 0 66 v30t66 v30t65 v30t64 v30t63 := .next step65 c30t66
  have step67 : Chain 13 3 0 67 v30t67 v30t66 v30t65 v30t64 := .next step66 c30t67
  have step68 : Chain 13 3 0 68 v30t68 v30t67 v30t66 v30t65 := .next step67 c30t68
  have step69 : Chain 13 3 0 69 v30t69 v30t68 v30t67 v30t66 := .next step68 c30t69
  have step70 : Chain 13 3 0 70 v30t70 v30t69 v30t68 v30t67 := .next step69 c30t70
  have step71 : Chain 13 3 0 71 v30t71 v30t70 v30t69 v30t68 := .next step70 c30t71
  exact ⟨_,_,_,_,step71⟩

#print axioms paid30
end CollatzLocal.TritCube.Path.Fan.Tide.Pack.Raw
end
