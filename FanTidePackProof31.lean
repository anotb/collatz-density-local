module
public import FanTidePackChain
public import FanTidePackC31At01
public import FanTidePackC31At13
public import FanTidePackC31At25
public import FanTidePackC31At37
public import FanTidePackC31At49
public import FanTidePackC31At61

public section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack.Raw
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option exponentiation.threshold 1500000

theorem paid31 : Proof 13 3 1 := by
  have step0 : Chain 13 3 1 0 nil nil nil nil := .init
  have step1 : Chain 13 3 1 1 v31t01 nil nil nil := .next step0 c31t01
  have step2 : Chain 13 3 1 2 v31t02 v31t01 nil nil := .next step1 c31t02
  have step3 : Chain 13 3 1 3 v31t03 v31t02 v31t01 nil := .next step2 c31t03
  have step4 : Chain 13 3 1 4 v31t04 v31t03 v31t02 v31t01 := .next step3 c31t04
  have step5 : Chain 13 3 1 5 v31t05 v31t04 v31t03 v31t02 := .next step4 c31t05
  have step6 : Chain 13 3 1 6 v31t06 v31t05 v31t04 v31t03 := .next step5 c31t06
  have step7 : Chain 13 3 1 7 v31t07 v31t06 v31t05 v31t04 := .next step6 c31t07
  have step8 : Chain 13 3 1 8 v31t08 v31t07 v31t06 v31t05 := .next step7 c31t08
  have step9 : Chain 13 3 1 9 v31t09 v31t08 v31t07 v31t06 := .next step8 c31t09
  have step10 : Chain 13 3 1 10 v31t10 v31t09 v31t08 v31t07 := .next step9 c31t10
  have step11 : Chain 13 3 1 11 v31t11 v31t10 v31t09 v31t08 := .next step10 c31t11
  have step12 : Chain 13 3 1 12 v31t12 v31t11 v31t10 v31t09 := .next step11 c31t12
  have step13 : Chain 13 3 1 13 v31t13 v31t12 v31t11 v31t10 := .next step12 c31t13
  have step14 : Chain 13 3 1 14 v31t14 v31t13 v31t12 v31t11 := .next step13 c31t14
  have step15 : Chain 13 3 1 15 v31t15 v31t14 v31t13 v31t12 := .next step14 c31t15
  have step16 : Chain 13 3 1 16 v31t16 v31t15 v31t14 v31t13 := .next step15 c31t16
  have step17 : Chain 13 3 1 17 v31t17 v31t16 v31t15 v31t14 := .next step16 c31t17
  have step18 : Chain 13 3 1 18 v31t18 v31t17 v31t16 v31t15 := .next step17 c31t18
  have step19 : Chain 13 3 1 19 v31t19 v31t18 v31t17 v31t16 := .next step18 c31t19
  have step20 : Chain 13 3 1 20 v31t20 v31t19 v31t18 v31t17 := .next step19 c31t20
  have step21 : Chain 13 3 1 21 v31t21 v31t20 v31t19 v31t18 := .next step20 c31t21
  have step22 : Chain 13 3 1 22 v31t22 v31t21 v31t20 v31t19 := .next step21 c31t22
  have step23 : Chain 13 3 1 23 v31t23 v31t22 v31t21 v31t20 := .next step22 c31t23
  have step24 : Chain 13 3 1 24 v31t24 v31t23 v31t22 v31t21 := .next step23 c31t24
  have step25 : Chain 13 3 1 25 v31t25 v31t24 v31t23 v31t22 := .next step24 c31t25
  have step26 : Chain 13 3 1 26 v31t26 v31t25 v31t24 v31t23 := .next step25 c31t26
  have step27 : Chain 13 3 1 27 v31t27 v31t26 v31t25 v31t24 := .next step26 c31t27
  have step28 : Chain 13 3 1 28 v31t28 v31t27 v31t26 v31t25 := .next step27 c31t28
  have step29 : Chain 13 3 1 29 v31t29 v31t28 v31t27 v31t26 := .next step28 c31t29
  have step30 : Chain 13 3 1 30 v31t30 v31t29 v31t28 v31t27 := .next step29 c31t30
  have step31 : Chain 13 3 1 31 v31t31 v31t30 v31t29 v31t28 := .next step30 c31t31
  have step32 : Chain 13 3 1 32 v31t32 v31t31 v31t30 v31t29 := .next step31 c31t32
  have step33 : Chain 13 3 1 33 v31t33 v31t32 v31t31 v31t30 := .next step32 c31t33
  have step34 : Chain 13 3 1 34 v31t34 v31t33 v31t32 v31t31 := .next step33 c31t34
  have step35 : Chain 13 3 1 35 v31t35 v31t34 v31t33 v31t32 := .next step34 c31t35
  have step36 : Chain 13 3 1 36 v31t36 v31t35 v31t34 v31t33 := .next step35 c31t36
  have step37 : Chain 13 3 1 37 v31t37 v31t36 v31t35 v31t34 := .next step36 c31t37
  have step38 : Chain 13 3 1 38 v31t38 v31t37 v31t36 v31t35 := .next step37 c31t38
  have step39 : Chain 13 3 1 39 v31t39 v31t38 v31t37 v31t36 := .next step38 c31t39
  have step40 : Chain 13 3 1 40 v31t40 v31t39 v31t38 v31t37 := .next step39 c31t40
  have step41 : Chain 13 3 1 41 v31t41 v31t40 v31t39 v31t38 := .next step40 c31t41
  have step42 : Chain 13 3 1 42 v31t42 v31t41 v31t40 v31t39 := .next step41 c31t42
  have step43 : Chain 13 3 1 43 v31t43 v31t42 v31t41 v31t40 := .next step42 c31t43
  have step44 : Chain 13 3 1 44 v31t44 v31t43 v31t42 v31t41 := .next step43 c31t44
  have step45 : Chain 13 3 1 45 v31t45 v31t44 v31t43 v31t42 := .next step44 c31t45
  have step46 : Chain 13 3 1 46 v31t46 v31t45 v31t44 v31t43 := .next step45 c31t46
  have step47 : Chain 13 3 1 47 v31t47 v31t46 v31t45 v31t44 := .next step46 c31t47
  have step48 : Chain 13 3 1 48 v31t48 v31t47 v31t46 v31t45 := .next step47 c31t48
  have step49 : Chain 13 3 1 49 v31t49 v31t48 v31t47 v31t46 := .next step48 c31t49
  have step50 : Chain 13 3 1 50 v31t50 v31t49 v31t48 v31t47 := .next step49 c31t50
  have step51 : Chain 13 3 1 51 v31t51 v31t50 v31t49 v31t48 := .next step50 c31t51
  have step52 : Chain 13 3 1 52 v31t52 v31t51 v31t50 v31t49 := .next step51 c31t52
  have step53 : Chain 13 3 1 53 v31t53 v31t52 v31t51 v31t50 := .next step52 c31t53
  have step54 : Chain 13 3 1 54 v31t54 v31t53 v31t52 v31t51 := .next step53 c31t54
  have step55 : Chain 13 3 1 55 v31t55 v31t54 v31t53 v31t52 := .next step54 c31t55
  have step56 : Chain 13 3 1 56 v31t56 v31t55 v31t54 v31t53 := .next step55 c31t56
  have step57 : Chain 13 3 1 57 v31t57 v31t56 v31t55 v31t54 := .next step56 c31t57
  have step58 : Chain 13 3 1 58 v31t58 v31t57 v31t56 v31t55 := .next step57 c31t58
  have step59 : Chain 13 3 1 59 v31t59 v31t58 v31t57 v31t56 := .next step58 c31t59
  have step60 : Chain 13 3 1 60 v31t60 v31t59 v31t58 v31t57 := .next step59 c31t60
  have step61 : Chain 13 3 1 61 v31t61 v31t60 v31t59 v31t58 := .next step60 c31t61
  have step62 : Chain 13 3 1 62 v31t62 v31t61 v31t60 v31t59 := .next step61 c31t62
  have step63 : Chain 13 3 1 63 v31t63 v31t62 v31t61 v31t60 := .next step62 c31t63
  have step64 : Chain 13 3 1 64 v31t64 v31t63 v31t62 v31t61 := .next step63 c31t64
  have step65 : Chain 13 3 1 65 v31t65 v31t64 v31t63 v31t62 := .next step64 c31t65
  have step66 : Chain 13 3 1 66 v31t66 v31t65 v31t64 v31t63 := .next step65 c31t66
  have step67 : Chain 13 3 1 67 v31t67 v31t66 v31t65 v31t64 := .next step66 c31t67
  have step68 : Chain 13 3 1 68 v31t68 v31t67 v31t66 v31t65 := .next step67 c31t68
  have step69 : Chain 13 3 1 69 v31t69 v31t68 v31t67 v31t66 := .next step68 c31t69
  have step70 : Chain 13 3 1 70 v31t70 v31t69 v31t68 v31t67 := .next step69 c31t70
  have step71 : Chain 13 3 1 71 v31t71 v31t70 v31t69 v31t68 := .next step70 c31t71
  exact ⟨_,_,_,_,step71⟩

#print axioms paid31
end CollatzLocal.TritCube.Path.Fan.Tide.Pack.Raw
end
