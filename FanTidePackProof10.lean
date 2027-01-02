module
public import FanTidePackChain
public import FanTidePackC10At01
public import FanTidePackC10At04
public import FanTidePackC10At07
public import FanTidePackC10At10
public import FanTidePackC10At13
public import FanTidePackC10At16
public import FanTidePackC10At19
public import FanTidePackC10At22
public import FanTidePackC10At25
public import FanTidePackC10At28
public import FanTidePackC10At31
public import FanTidePackC10At34
public import FanTidePackC10At37
public import FanTidePackC10At40
public import FanTidePackC10At43
public import FanTidePackC10At46
public import FanTidePackC10At49
public import FanTidePackC10At52
public import FanTidePackC10At55
public import FanTidePackC10At58
public import FanTidePackC10At61
public import FanTidePackC10At64
public import FanTidePackC10At67
public import FanTidePackC10At70

public section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack.Raw
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option exponentiation.threshold 1500000

theorem paid10 : Proof 16 1 0 := by
  have step0 : Chain 16 1 0 0 nil nil nil nil := .init
  have step1 : Chain 16 1 0 1 v10t01 nil nil nil := .next step0 c10t01
  have step2 : Chain 16 1 0 2 v10t02 v10t01 nil nil := .next step1 c10t02
  have step3 : Chain 16 1 0 3 v10t03 v10t02 v10t01 nil := .next step2 c10t03
  have step4 : Chain 16 1 0 4 v10t04 v10t03 v10t02 v10t01 := .next step3 c10t04
  have step5 : Chain 16 1 0 5 v10t05 v10t04 v10t03 v10t02 := .next step4 c10t05
  have step6 : Chain 16 1 0 6 v10t06 v10t05 v10t04 v10t03 := .next step5 c10t06
  have step7 : Chain 16 1 0 7 v10t07 v10t06 v10t05 v10t04 := .next step6 c10t07
  have step8 : Chain 16 1 0 8 v10t08 v10t07 v10t06 v10t05 := .next step7 c10t08
  have step9 : Chain 16 1 0 9 v10t09 v10t08 v10t07 v10t06 := .next step8 c10t09
  have step10 : Chain 16 1 0 10 v10t10 v10t09 v10t08 v10t07 := .next step9 c10t10
  have step11 : Chain 16 1 0 11 v10t11 v10t10 v10t09 v10t08 := .next step10 c10t11
  have step12 : Chain 16 1 0 12 v10t12 v10t11 v10t10 v10t09 := .next step11 c10t12
  have step13 : Chain 16 1 0 13 v10t13 v10t12 v10t11 v10t10 := .next step12 c10t13
  have step14 : Chain 16 1 0 14 v10t14 v10t13 v10t12 v10t11 := .next step13 c10t14
  have step15 : Chain 16 1 0 15 v10t15 v10t14 v10t13 v10t12 := .next step14 c10t15
  have step16 : Chain 16 1 0 16 v10t16 v10t15 v10t14 v10t13 := .next step15 c10t16
  have step17 : Chain 16 1 0 17 v10t17 v10t16 v10t15 v10t14 := .next step16 c10t17
  have step18 : Chain 16 1 0 18 v10t18 v10t17 v10t16 v10t15 := .next step17 c10t18
  have step19 : Chain 16 1 0 19 v10t19 v10t18 v10t17 v10t16 := .next step18 c10t19
  have step20 : Chain 16 1 0 20 v10t20 v10t19 v10t18 v10t17 := .next step19 c10t20
  have step21 : Chain 16 1 0 21 v10t21 v10t20 v10t19 v10t18 := .next step20 c10t21
  have step22 : Chain 16 1 0 22 v10t22 v10t21 v10t20 v10t19 := .next step21 c10t22
  have step23 : Chain 16 1 0 23 v10t23 v10t22 v10t21 v10t20 := .next step22 c10t23
  have step24 : Chain 16 1 0 24 v10t24 v10t23 v10t22 v10t21 := .next step23 c10t24
  have step25 : Chain 16 1 0 25 v10t25 v10t24 v10t23 v10t22 := .next step24 c10t25
  have step26 : Chain 16 1 0 26 v10t26 v10t25 v10t24 v10t23 := .next step25 c10t26
  have step27 : Chain 16 1 0 27 v10t27 v10t26 v10t25 v10t24 := .next step26 c10t27
  have step28 : Chain 16 1 0 28 v10t28 v10t27 v10t26 v10t25 := .next step27 c10t28
  have step29 : Chain 16 1 0 29 v10t29 v10t28 v10t27 v10t26 := .next step28 c10t29
  have step30 : Chain 16 1 0 30 v10t30 v10t29 v10t28 v10t27 := .next step29 c10t30
  have step31 : Chain 16 1 0 31 v10t31 v10t30 v10t29 v10t28 := .next step30 c10t31
  have step32 : Chain 16 1 0 32 v10t32 v10t31 v10t30 v10t29 := .next step31 c10t32
  have step33 : Chain 16 1 0 33 v10t33 v10t32 v10t31 v10t30 := .next step32 c10t33
  have step34 : Chain 16 1 0 34 v10t34 v10t33 v10t32 v10t31 := .next step33 c10t34
  have step35 : Chain 16 1 0 35 v10t35 v10t34 v10t33 v10t32 := .next step34 c10t35
  have step36 : Chain 16 1 0 36 v10t36 v10t35 v10t34 v10t33 := .next step35 c10t36
  have step37 : Chain 16 1 0 37 v10t37 v10t36 v10t35 v10t34 := .next step36 c10t37
  have step38 : Chain 16 1 0 38 v10t38 v10t37 v10t36 v10t35 := .next step37 c10t38
  have step39 : Chain 16 1 0 39 v10t39 v10t38 v10t37 v10t36 := .next step38 c10t39
  have step40 : Chain 16 1 0 40 v10t40 v10t39 v10t38 v10t37 := .next step39 c10t40
  have step41 : Chain 16 1 0 41 v10t41 v10t40 v10t39 v10t38 := .next step40 c10t41
  have step42 : Chain 16 1 0 42 v10t42 v10t41 v10t40 v10t39 := .next step41 c10t42
  have step43 : Chain 16 1 0 43 v10t43 v10t42 v10t41 v10t40 := .next step42 c10t43
  have step44 : Chain 16 1 0 44 v10t44 v10t43 v10t42 v10t41 := .next step43 c10t44
  have step45 : Chain 16 1 0 45 v10t45 v10t44 v10t43 v10t42 := .next step44 c10t45
  have step46 : Chain 16 1 0 46 v10t46 v10t45 v10t44 v10t43 := .next step45 c10t46
  have step47 : Chain 16 1 0 47 v10t47 v10t46 v10t45 v10t44 := .next step46 c10t47
  have step48 : Chain 16 1 0 48 v10t48 v10t47 v10t46 v10t45 := .next step47 c10t48
  have step49 : Chain 16 1 0 49 v10t49 v10t48 v10t47 v10t46 := .next step48 c10t49
  have step50 : Chain 16 1 0 50 v10t50 v10t49 v10t48 v10t47 := .next step49 c10t50
  have step51 : Chain 16 1 0 51 v10t51 v10t50 v10t49 v10t48 := .next step50 c10t51
  have step52 : Chain 16 1 0 52 v10t52 v10t51 v10t50 v10t49 := .next step51 c10t52
  have step53 : Chain 16 1 0 53 v10t53 v10t52 v10t51 v10t50 := .next step52 c10t53
  have step54 : Chain 16 1 0 54 v10t54 v10t53 v10t52 v10t51 := .next step53 c10t54
  have step55 : Chain 16 1 0 55 v10t55 v10t54 v10t53 v10t52 := .next step54 c10t55
  have step56 : Chain 16 1 0 56 v10t56 v10t55 v10t54 v10t53 := .next step55 c10t56
  have step57 : Chain 16 1 0 57 v10t57 v10t56 v10t55 v10t54 := .next step56 c10t57
  have step58 : Chain 16 1 0 58 v10t58 v10t57 v10t56 v10t55 := .next step57 c10t58
  have step59 : Chain 16 1 0 59 v10t59 v10t58 v10t57 v10t56 := .next step58 c10t59
  have step60 : Chain 16 1 0 60 v10t60 v10t59 v10t58 v10t57 := .next step59 c10t60
  have step61 : Chain 16 1 0 61 v10t61 v10t60 v10t59 v10t58 := .next step60 c10t61
  have step62 : Chain 16 1 0 62 v10t62 v10t61 v10t60 v10t59 := .next step61 c10t62
  have step63 : Chain 16 1 0 63 v10t63 v10t62 v10t61 v10t60 := .next step62 c10t63
  have step64 : Chain 16 1 0 64 v10t64 v10t63 v10t62 v10t61 := .next step63 c10t64
  have step65 : Chain 16 1 0 65 v10t65 v10t64 v10t63 v10t62 := .next step64 c10t65
  have step66 : Chain 16 1 0 66 v10t66 v10t65 v10t64 v10t63 := .next step65 c10t66
  have step67 : Chain 16 1 0 67 v10t67 v10t66 v10t65 v10t64 := .next step66 c10t67
  have step68 : Chain 16 1 0 68 v10t68 v10t67 v10t66 v10t65 := .next step67 c10t68
  have step69 : Chain 16 1 0 69 v10t69 v10t68 v10t67 v10t66 := .next step68 c10t69
  have step70 : Chain 16 1 0 70 v10t70 v10t69 v10t68 v10t67 := .next step69 c10t70
  have step71 : Chain 16 1 0 71 v10t71 v10t70 v10t69 v10t68 := .next step70 c10t71
  exact ⟨_,_,_,_,step71⟩

#print axioms paid10
end CollatzLocal.TritCube.Path.Fan.Tide.Pack.Raw
end
