module
public import FanTidePackChain
public import FanTidePackC20T01
public import FanTidePackC20T02
public import FanTidePackC20At03
public import FanTidePackC20At15
public import FanTidePackC20At27
public import FanTidePackC20At39
public import FanTidePackC20At51
public import FanTidePackC20At63

public section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Pack.Raw
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option exponentiation.threshold 1500000

theorem paid20 : Proof 13 2 0 := by
  have step0 : Chain 13 2 0 0 nil nil nil nil := .init
  have step1 : Chain 13 2 0 1 v20t01 nil nil nil := .next step0 c20t01
  have step2 : Chain 13 2 0 2 v20t02 v20t01 nil nil := .next step1 c20t02
  have step3 : Chain 13 2 0 3 v20t03 v20t02 v20t01 nil := .next step2 c20t03
  have step4 : Chain 13 2 0 4 v20t04 v20t03 v20t02 v20t01 := .next step3 c20t04
  have step5 : Chain 13 2 0 5 v20t05 v20t04 v20t03 v20t02 := .next step4 c20t05
  have step6 : Chain 13 2 0 6 v20t06 v20t05 v20t04 v20t03 := .next step5 c20t06
  have step7 : Chain 13 2 0 7 v20t07 v20t06 v20t05 v20t04 := .next step6 c20t07
  have step8 : Chain 13 2 0 8 v20t08 v20t07 v20t06 v20t05 := .next step7 c20t08
  have step9 : Chain 13 2 0 9 v20t09 v20t08 v20t07 v20t06 := .next step8 c20t09
  have step10 : Chain 13 2 0 10 v20t10 v20t09 v20t08 v20t07 := .next step9 c20t10
  have step11 : Chain 13 2 0 11 v20t11 v20t10 v20t09 v20t08 := .next step10 c20t11
  have step12 : Chain 13 2 0 12 v20t12 v20t11 v20t10 v20t09 := .next step11 c20t12
  have step13 : Chain 13 2 0 13 v20t13 v20t12 v20t11 v20t10 := .next step12 c20t13
  have step14 : Chain 13 2 0 14 v20t14 v20t13 v20t12 v20t11 := .next step13 c20t14
  have step15 : Chain 13 2 0 15 v20t15 v20t14 v20t13 v20t12 := .next step14 c20t15
  have step16 : Chain 13 2 0 16 v20t16 v20t15 v20t14 v20t13 := .next step15 c20t16
  have step17 : Chain 13 2 0 17 v20t17 v20t16 v20t15 v20t14 := .next step16 c20t17
  have step18 : Chain 13 2 0 18 v20t18 v20t17 v20t16 v20t15 := .next step17 c20t18
  have step19 : Chain 13 2 0 19 v20t19 v20t18 v20t17 v20t16 := .next step18 c20t19
  have step20 : Chain 13 2 0 20 v20t20 v20t19 v20t18 v20t17 := .next step19 c20t20
  have step21 : Chain 13 2 0 21 v20t21 v20t20 v20t19 v20t18 := .next step20 c20t21
  have step22 : Chain 13 2 0 22 v20t22 v20t21 v20t20 v20t19 := .next step21 c20t22
  have step23 : Chain 13 2 0 23 v20t23 v20t22 v20t21 v20t20 := .next step22 c20t23
  have step24 : Chain 13 2 0 24 v20t24 v20t23 v20t22 v20t21 := .next step23 c20t24
  have step25 : Chain 13 2 0 25 v20t25 v20t24 v20t23 v20t22 := .next step24 c20t25
  have step26 : Chain 13 2 0 26 v20t26 v20t25 v20t24 v20t23 := .next step25 c20t26
  have step27 : Chain 13 2 0 27 v20t27 v20t26 v20t25 v20t24 := .next step26 c20t27
  have step28 : Chain 13 2 0 28 v20t28 v20t27 v20t26 v20t25 := .next step27 c20t28
  have step29 : Chain 13 2 0 29 v20t29 v20t28 v20t27 v20t26 := .next step28 c20t29
  have step30 : Chain 13 2 0 30 v20t30 v20t29 v20t28 v20t27 := .next step29 c20t30
  have step31 : Chain 13 2 0 31 v20t31 v20t30 v20t29 v20t28 := .next step30 c20t31
  have step32 : Chain 13 2 0 32 v20t32 v20t31 v20t30 v20t29 := .next step31 c20t32
  have step33 : Chain 13 2 0 33 v20t33 v20t32 v20t31 v20t30 := .next step32 c20t33
  have step34 : Chain 13 2 0 34 v20t34 v20t33 v20t32 v20t31 := .next step33 c20t34
  have step35 : Chain 13 2 0 35 v20t35 v20t34 v20t33 v20t32 := .next step34 c20t35
  have step36 : Chain 13 2 0 36 v20t36 v20t35 v20t34 v20t33 := .next step35 c20t36
  have step37 : Chain 13 2 0 37 v20t37 v20t36 v20t35 v20t34 := .next step36 c20t37
  have step38 : Chain 13 2 0 38 v20t38 v20t37 v20t36 v20t35 := .next step37 c20t38
  have step39 : Chain 13 2 0 39 v20t39 v20t38 v20t37 v20t36 := .next step38 c20t39
  have step40 : Chain 13 2 0 40 v20t40 v20t39 v20t38 v20t37 := .next step39 c20t40
  have step41 : Chain 13 2 0 41 v20t41 v20t40 v20t39 v20t38 := .next step40 c20t41
  have step42 : Chain 13 2 0 42 v20t42 v20t41 v20t40 v20t39 := .next step41 c20t42
  have step43 : Chain 13 2 0 43 v20t43 v20t42 v20t41 v20t40 := .next step42 c20t43
  have step44 : Chain 13 2 0 44 v20t44 v20t43 v20t42 v20t41 := .next step43 c20t44
  have step45 : Chain 13 2 0 45 v20t45 v20t44 v20t43 v20t42 := .next step44 c20t45
  have step46 : Chain 13 2 0 46 v20t46 v20t45 v20t44 v20t43 := .next step45 c20t46
  have step47 : Chain 13 2 0 47 v20t47 v20t46 v20t45 v20t44 := .next step46 c20t47
  have step48 : Chain 13 2 0 48 v20t48 v20t47 v20t46 v20t45 := .next step47 c20t48
  have step49 : Chain 13 2 0 49 v20t49 v20t48 v20t47 v20t46 := .next step48 c20t49
  have step50 : Chain 13 2 0 50 v20t50 v20t49 v20t48 v20t47 := .next step49 c20t50
  have step51 : Chain 13 2 0 51 v20t51 v20t50 v20t49 v20t48 := .next step50 c20t51
  have step52 : Chain 13 2 0 52 v20t52 v20t51 v20t50 v20t49 := .next step51 c20t52
  have step53 : Chain 13 2 0 53 v20t53 v20t52 v20t51 v20t50 := .next step52 c20t53
  have step54 : Chain 13 2 0 54 v20t54 v20t53 v20t52 v20t51 := .next step53 c20t54
  have step55 : Chain 13 2 0 55 v20t55 v20t54 v20t53 v20t52 := .next step54 c20t55
  have step56 : Chain 13 2 0 56 v20t56 v20t55 v20t54 v20t53 := .next step55 c20t56
  have step57 : Chain 13 2 0 57 v20t57 v20t56 v20t55 v20t54 := .next step56 c20t57
  have step58 : Chain 13 2 0 58 v20t58 v20t57 v20t56 v20t55 := .next step57 c20t58
  have step59 : Chain 13 2 0 59 v20t59 v20t58 v20t57 v20t56 := .next step58 c20t59
  have step60 : Chain 13 2 0 60 v20t60 v20t59 v20t58 v20t57 := .next step59 c20t60
  have step61 : Chain 13 2 0 61 v20t61 v20t60 v20t59 v20t58 := .next step60 c20t61
  have step62 : Chain 13 2 0 62 v20t62 v20t61 v20t60 v20t59 := .next step61 c20t62
  have step63 : Chain 13 2 0 63 v20t63 v20t62 v20t61 v20t60 := .next step62 c20t63
  have step64 : Chain 13 2 0 64 v20t64 v20t63 v20t62 v20t61 := .next step63 c20t64
  have step65 : Chain 13 2 0 65 v20t65 v20t64 v20t63 v20t62 := .next step64 c20t65
  have step66 : Chain 13 2 0 66 v20t66 v20t65 v20t64 v20t63 := .next step65 c20t66
  have step67 : Chain 13 2 0 67 v20t67 v20t66 v20t65 v20t64 := .next step66 c20t67
  have step68 : Chain 13 2 0 68 v20t68 v20t67 v20t66 v20t65 := .next step67 c20t68
  have step69 : Chain 13 2 0 69 v20t69 v20t68 v20t67 v20t66 := .next step68 c20t69
  have step70 : Chain 13 2 0 70 v20t70 v20t69 v20t68 v20t67 := .next step69 c20t70
  have step71 : Chain 13 2 0 71 v20t71 v20t70 v20t69 v20t68 := .next step70 c20t71
  exact ⟨_,_,_,_,step71⟩

#print axioms paid20
end CollatzLocal.TritCube.Path.Fan.Tide.Pack.Raw
end
