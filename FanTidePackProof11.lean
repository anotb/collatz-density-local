module
public import FanTidePackChain
public import FanTidePackC11At01
public import FanTidePackC11At04
public import FanTidePackC11At07
public import FanTidePackC11At10
public import FanTidePackC11At13
public import FanTidePackC11At16
public import FanTidePackC11At19
public import FanTidePackC11At22
public import FanTidePackC11At25
public import FanTidePackC11At28
public import FanTidePackC11At31
public import FanTidePackC11At34
public import FanTidePackC11At37
public import FanTidePackC11At40
public import FanTidePackC11At43
public import FanTidePackC11At46
public import FanTidePackC11At49
public import FanTidePackC11At52
public import FanTidePackC11At55
public import FanTidePackC11At58
public import FanTidePackC11At61
public import FanTidePackC11At64
public import FanTidePackC11T67
public import FanTidePackC11T68
public import FanTidePackC11T69
public import FanTidePackC11T70
public import FanTidePackC11T71

public section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack.Raw
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option exponentiation.threshold 1500000

theorem paid11 : Proof 16 1 1 := by
  have step0 : Chain 16 1 1 0 nil nil nil nil := .init
  have step1 : Chain 16 1 1 1 v11t01 nil nil nil := .next step0 c11t01
  have step2 : Chain 16 1 1 2 v11t02 v11t01 nil nil := .next step1 c11t02
  have step3 : Chain 16 1 1 3 v11t03 v11t02 v11t01 nil := .next step2 c11t03
  have step4 : Chain 16 1 1 4 v11t04 v11t03 v11t02 v11t01 := .next step3 c11t04
  have step5 : Chain 16 1 1 5 v11t05 v11t04 v11t03 v11t02 := .next step4 c11t05
  have step6 : Chain 16 1 1 6 v11t06 v11t05 v11t04 v11t03 := .next step5 c11t06
  have step7 : Chain 16 1 1 7 v11t07 v11t06 v11t05 v11t04 := .next step6 c11t07
  have step8 : Chain 16 1 1 8 v11t08 v11t07 v11t06 v11t05 := .next step7 c11t08
  have step9 : Chain 16 1 1 9 v11t09 v11t08 v11t07 v11t06 := .next step8 c11t09
  have step10 : Chain 16 1 1 10 v11t10 v11t09 v11t08 v11t07 := .next step9 c11t10
  have step11 : Chain 16 1 1 11 v11t11 v11t10 v11t09 v11t08 := .next step10 c11t11
  have step12 : Chain 16 1 1 12 v11t12 v11t11 v11t10 v11t09 := .next step11 c11t12
  have step13 : Chain 16 1 1 13 v11t13 v11t12 v11t11 v11t10 := .next step12 c11t13
  have step14 : Chain 16 1 1 14 v11t14 v11t13 v11t12 v11t11 := .next step13 c11t14
  have step15 : Chain 16 1 1 15 v11t15 v11t14 v11t13 v11t12 := .next step14 c11t15
  have step16 : Chain 16 1 1 16 v11t16 v11t15 v11t14 v11t13 := .next step15 c11t16
  have step17 : Chain 16 1 1 17 v11t17 v11t16 v11t15 v11t14 := .next step16 c11t17
  have step18 : Chain 16 1 1 18 v11t18 v11t17 v11t16 v11t15 := .next step17 c11t18
  have step19 : Chain 16 1 1 19 v11t19 v11t18 v11t17 v11t16 := .next step18 c11t19
  have step20 : Chain 16 1 1 20 v11t20 v11t19 v11t18 v11t17 := .next step19 c11t20
  have step21 : Chain 16 1 1 21 v11t21 v11t20 v11t19 v11t18 := .next step20 c11t21
  have step22 : Chain 16 1 1 22 v11t22 v11t21 v11t20 v11t19 := .next step21 c11t22
  have step23 : Chain 16 1 1 23 v11t23 v11t22 v11t21 v11t20 := .next step22 c11t23
  have step24 : Chain 16 1 1 24 v11t24 v11t23 v11t22 v11t21 := .next step23 c11t24
  have step25 : Chain 16 1 1 25 v11t25 v11t24 v11t23 v11t22 := .next step24 c11t25
  have step26 : Chain 16 1 1 26 v11t26 v11t25 v11t24 v11t23 := .next step25 c11t26
  have step27 : Chain 16 1 1 27 v11t27 v11t26 v11t25 v11t24 := .next step26 c11t27
  have step28 : Chain 16 1 1 28 v11t28 v11t27 v11t26 v11t25 := .next step27 c11t28
  have step29 : Chain 16 1 1 29 v11t29 v11t28 v11t27 v11t26 := .next step28 c11t29
  have step30 : Chain 16 1 1 30 v11t30 v11t29 v11t28 v11t27 := .next step29 c11t30
  have step31 : Chain 16 1 1 31 v11t31 v11t30 v11t29 v11t28 := .next step30 c11t31
  have step32 : Chain 16 1 1 32 v11t32 v11t31 v11t30 v11t29 := .next step31 c11t32
  have step33 : Chain 16 1 1 33 v11t33 v11t32 v11t31 v11t30 := .next step32 c11t33
  have step34 : Chain 16 1 1 34 v11t34 v11t33 v11t32 v11t31 := .next step33 c11t34
  have step35 : Chain 16 1 1 35 v11t35 v11t34 v11t33 v11t32 := .next step34 c11t35
  have step36 : Chain 16 1 1 36 v11t36 v11t35 v11t34 v11t33 := .next step35 c11t36
  have step37 : Chain 16 1 1 37 v11t37 v11t36 v11t35 v11t34 := .next step36 c11t37
  have step38 : Chain 16 1 1 38 v11t38 v11t37 v11t36 v11t35 := .next step37 c11t38
  have step39 : Chain 16 1 1 39 v11t39 v11t38 v11t37 v11t36 := .next step38 c11t39
  have step40 : Chain 16 1 1 40 v11t40 v11t39 v11t38 v11t37 := .next step39 c11t40
  have step41 : Chain 16 1 1 41 v11t41 v11t40 v11t39 v11t38 := .next step40 c11t41
  have step42 : Chain 16 1 1 42 v11t42 v11t41 v11t40 v11t39 := .next step41 c11t42
  have step43 : Chain 16 1 1 43 v11t43 v11t42 v11t41 v11t40 := .next step42 c11t43
  have step44 : Chain 16 1 1 44 v11t44 v11t43 v11t42 v11t41 := .next step43 c11t44
  have step45 : Chain 16 1 1 45 v11t45 v11t44 v11t43 v11t42 := .next step44 c11t45
  have step46 : Chain 16 1 1 46 v11t46 v11t45 v11t44 v11t43 := .next step45 c11t46
  have step47 : Chain 16 1 1 47 v11t47 v11t46 v11t45 v11t44 := .next step46 c11t47
  have step48 : Chain 16 1 1 48 v11t48 v11t47 v11t46 v11t45 := .next step47 c11t48
  have step49 : Chain 16 1 1 49 v11t49 v11t48 v11t47 v11t46 := .next step48 c11t49
  have step50 : Chain 16 1 1 50 v11t50 v11t49 v11t48 v11t47 := .next step49 c11t50
  have step51 : Chain 16 1 1 51 v11t51 v11t50 v11t49 v11t48 := .next step50 c11t51
  have step52 : Chain 16 1 1 52 v11t52 v11t51 v11t50 v11t49 := .next step51 c11t52
  have step53 : Chain 16 1 1 53 v11t53 v11t52 v11t51 v11t50 := .next step52 c11t53
  have step54 : Chain 16 1 1 54 v11t54 v11t53 v11t52 v11t51 := .next step53 c11t54
  have step55 : Chain 16 1 1 55 v11t55 v11t54 v11t53 v11t52 := .next step54 c11t55
  have step56 : Chain 16 1 1 56 v11t56 v11t55 v11t54 v11t53 := .next step55 c11t56
  have step57 : Chain 16 1 1 57 v11t57 v11t56 v11t55 v11t54 := .next step56 c11t57
  have step58 : Chain 16 1 1 58 v11t58 v11t57 v11t56 v11t55 := .next step57 c11t58
  have step59 : Chain 16 1 1 59 v11t59 v11t58 v11t57 v11t56 := .next step58 c11t59
  have step60 : Chain 16 1 1 60 v11t60 v11t59 v11t58 v11t57 := .next step59 c11t60
  have step61 : Chain 16 1 1 61 v11t61 v11t60 v11t59 v11t58 := .next step60 c11t61
  have step62 : Chain 16 1 1 62 v11t62 v11t61 v11t60 v11t59 := .next step61 c11t62
  have step63 : Chain 16 1 1 63 v11t63 v11t62 v11t61 v11t60 := .next step62 c11t63
  have step64 : Chain 16 1 1 64 v11t64 v11t63 v11t62 v11t61 := .next step63 c11t64
  have step65 : Chain 16 1 1 65 v11t65 v11t64 v11t63 v11t62 := .next step64 c11t65
  have step66 : Chain 16 1 1 66 v11t66 v11t65 v11t64 v11t63 := .next step65 c11t66
  have step67 : Chain 16 1 1 67 v11t67 v11t66 v11t65 v11t64 := .next step66 c11t67
  have step68 : Chain 16 1 1 68 v11t68 v11t67 v11t66 v11t65 := .next step67 c11t68
  have step69 : Chain 16 1 1 69 v11t69 v11t68 v11t67 v11t66 := .next step68 c11t69
  have step70 : Chain 16 1 1 70 v11t70 v11t69 v11t68 v11t67 := .next step69 c11t70
  have step71 : Chain 16 1 1 71 v11t71 v11t70 v11t69 v11t68 := .next step70 c11t71
  exact ⟨_,_,_,_,step71⟩

#print axioms paid11
end CollatzLocal.TritCube.Path.Fan.Tide.Pack.Raw
end
