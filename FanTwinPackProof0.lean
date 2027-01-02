module
public import FanTwinPackRaw
public import FanTwinPackC0At01
public import FanTwinPackC0At03
public import FanTwinPackC0At05
public import FanTwinPackC0At07
public import FanTwinPackC0At09
public import FanTwinPackC0At11
public import FanTwinPackC0At13
public import FanTwinPackC0At15
public import FanTwinPackC0At17
public import FanTwinPackC0At19
public import FanTwinPackC0At21
public import FanTwinPackC0At23
public import FanTwinPackC0At25
public import FanTwinPackC0At27
public import FanTwinPackC0At29
public import FanTwinPackC0At31
public import FanTwinPackC0At33
public import FanTwinPackC0At35
public import FanTwinPackC0At37
public import FanTwinPackC0At39
public import FanTwinPackC0At41
public import FanTwinPackC0At43
public import FanTwinPackC0At45
public import FanTwinPackC0At47
public import FanTwinPackC0At49
public import FanTwinPackC0At51
public import FanTwinPackC0At53
public import FanTwinPackC0At55
public import FanTwinPackC0At57
public import FanTwinPackC0At59
public import FanTwinPackC0At61
public import FanTwinPackC0At63
public import FanTwinPackC0At65
public import FanTwinPackC0At67
public import FanTwinPackC0At69
public import FanTwinPackC0At71

public section
namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack.Raw
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option exponentiation.threshold 1500000

theorem paid0 : Proof false := by
  have step0 : Chain false 0 base base base base := .init
  have step1 : Chain false 1 (v00t01, v01t01) base base base := .next step0 c0t01
  have step2 : Chain false 2 (v00t02, v01t02) (v00t01, v01t01) base base := .next step1 c0t02
  have step3 : Chain false 3 (v00t03, v01t03) (v00t02, v01t02) (v00t01, v01t01) base := .next step2 c0t03
  have step4 : Chain false 4 (v00t04, v01t04) (v00t03, v01t03) (v00t02, v01t02) (v00t01, v01t01) := .next step3 c0t04
  have step5 : Chain false 5 (v00t05, v01t05) (v00t04, v01t04) (v00t03, v01t03) (v00t02, v01t02) := .next step4 c0t05
  have step6 : Chain false 6 (v00t06, v01t06) (v00t05, v01t05) (v00t04, v01t04) (v00t03, v01t03) := .next step5 c0t06
  have step7 : Chain false 7 (v00t07, v01t07) (v00t06, v01t06) (v00t05, v01t05) (v00t04, v01t04) := .next step6 c0t07
  have step8 : Chain false 8 (v00t08, v01t08) (v00t07, v01t07) (v00t06, v01t06) (v00t05, v01t05) := .next step7 c0t08
  have step9 : Chain false 9 (v00t09, v01t09) (v00t08, v01t08) (v00t07, v01t07) (v00t06, v01t06) := .next step8 c0t09
  have step10 : Chain false 10 (v00t10, v01t10) (v00t09, v01t09) (v00t08, v01t08) (v00t07, v01t07) := .next step9 c0t10
  have step11 : Chain false 11 (v00t11, v01t11) (v00t10, v01t10) (v00t09, v01t09) (v00t08, v01t08) := .next step10 c0t11
  have step12 : Chain false 12 (v00t12, v01t12) (v00t11, v01t11) (v00t10, v01t10) (v00t09, v01t09) := .next step11 c0t12
  have step13 : Chain false 13 (v00t13, v01t13) (v00t12, v01t12) (v00t11, v01t11) (v00t10, v01t10) := .next step12 c0t13
  have step14 : Chain false 14 (v00t14, v01t14) (v00t13, v01t13) (v00t12, v01t12) (v00t11, v01t11) := .next step13 c0t14
  have step15 : Chain false 15 (v00t15, v01t15) (v00t14, v01t14) (v00t13, v01t13) (v00t12, v01t12) := .next step14 c0t15
  have step16 : Chain false 16 (v00t16, v01t16) (v00t15, v01t15) (v00t14, v01t14) (v00t13, v01t13) := .next step15 c0t16
  have step17 : Chain false 17 (v00t17, v01t17) (v00t16, v01t16) (v00t15, v01t15) (v00t14, v01t14) := .next step16 c0t17
  have step18 : Chain false 18 (v00t18, v01t18) (v00t17, v01t17) (v00t16, v01t16) (v00t15, v01t15) := .next step17 c0t18
  have step19 : Chain false 19 (v00t19, v01t19) (v00t18, v01t18) (v00t17, v01t17) (v00t16, v01t16) := .next step18 c0t19
  have step20 : Chain false 20 (v00t20, v01t20) (v00t19, v01t19) (v00t18, v01t18) (v00t17, v01t17) := .next step19 c0t20
  have step21 : Chain false 21 (v00t21, v01t21) (v00t20, v01t20) (v00t19, v01t19) (v00t18, v01t18) := .next step20 c0t21
  have step22 : Chain false 22 (v00t22, v01t22) (v00t21, v01t21) (v00t20, v01t20) (v00t19, v01t19) := .next step21 c0t22
  have step23 : Chain false 23 (v00t23, v01t23) (v00t22, v01t22) (v00t21, v01t21) (v00t20, v01t20) := .next step22 c0t23
  have step24 : Chain false 24 (v00t24, v01t24) (v00t23, v01t23) (v00t22, v01t22) (v00t21, v01t21) := .next step23 c0t24
  have step25 : Chain false 25 (v00t25, v01t25) (v00t24, v01t24) (v00t23, v01t23) (v00t22, v01t22) := .next step24 c0t25
  have step26 : Chain false 26 (v00t26, v01t26) (v00t25, v01t25) (v00t24, v01t24) (v00t23, v01t23) := .next step25 c0t26
  have step27 : Chain false 27 (v00t27, v01t27) (v00t26, v01t26) (v00t25, v01t25) (v00t24, v01t24) := .next step26 c0t27
  have step28 : Chain false 28 (v00t28, v01t28) (v00t27, v01t27) (v00t26, v01t26) (v00t25, v01t25) := .next step27 c0t28
  have step29 : Chain false 29 (v00t29, v01t29) (v00t28, v01t28) (v00t27, v01t27) (v00t26, v01t26) := .next step28 c0t29
  have step30 : Chain false 30 (v00t30, v01t30) (v00t29, v01t29) (v00t28, v01t28) (v00t27, v01t27) := .next step29 c0t30
  have step31 : Chain false 31 (v00t31, v01t31) (v00t30, v01t30) (v00t29, v01t29) (v00t28, v01t28) := .next step30 c0t31
  have step32 : Chain false 32 (v00t32, v01t32) (v00t31, v01t31) (v00t30, v01t30) (v00t29, v01t29) := .next step31 c0t32
  have step33 : Chain false 33 (v00t33, v01t33) (v00t32, v01t32) (v00t31, v01t31) (v00t30, v01t30) := .next step32 c0t33
  have step34 : Chain false 34 (v00t34, v01t34) (v00t33, v01t33) (v00t32, v01t32) (v00t31, v01t31) := .next step33 c0t34
  have step35 : Chain false 35 (v00t35, v01t35) (v00t34, v01t34) (v00t33, v01t33) (v00t32, v01t32) := .next step34 c0t35
  have step36 : Chain false 36 (v00t36, v01t36) (v00t35, v01t35) (v00t34, v01t34) (v00t33, v01t33) := .next step35 c0t36
  have step37 : Chain false 37 (v00t37, v01t37) (v00t36, v01t36) (v00t35, v01t35) (v00t34, v01t34) := .next step36 c0t37
  have step38 : Chain false 38 (v00t38, v01t38) (v00t37, v01t37) (v00t36, v01t36) (v00t35, v01t35) := .next step37 c0t38
  have step39 : Chain false 39 (v00t39, v01t39) (v00t38, v01t38) (v00t37, v01t37) (v00t36, v01t36) := .next step38 c0t39
  have step40 : Chain false 40 (v00t40, v01t40) (v00t39, v01t39) (v00t38, v01t38) (v00t37, v01t37) := .next step39 c0t40
  have step41 : Chain false 41 (v00t41, v01t41) (v00t40, v01t40) (v00t39, v01t39) (v00t38, v01t38) := .next step40 c0t41
  have step42 : Chain false 42 (v00t42, v01t42) (v00t41, v01t41) (v00t40, v01t40) (v00t39, v01t39) := .next step41 c0t42
  have step43 : Chain false 43 (v00t43, v01t43) (v00t42, v01t42) (v00t41, v01t41) (v00t40, v01t40) := .next step42 c0t43
  have step44 : Chain false 44 (v00t44, v01t44) (v00t43, v01t43) (v00t42, v01t42) (v00t41, v01t41) := .next step43 c0t44
  have step45 : Chain false 45 (v00t45, v01t45) (v00t44, v01t44) (v00t43, v01t43) (v00t42, v01t42) := .next step44 c0t45
  have step46 : Chain false 46 (v00t46, v01t46) (v00t45, v01t45) (v00t44, v01t44) (v00t43, v01t43) := .next step45 c0t46
  have step47 : Chain false 47 (v00t47, v01t47) (v00t46, v01t46) (v00t45, v01t45) (v00t44, v01t44) := .next step46 c0t47
  have step48 : Chain false 48 (v00t48, v01t48) (v00t47, v01t47) (v00t46, v01t46) (v00t45, v01t45) := .next step47 c0t48
  have step49 : Chain false 49 (v00t49, v01t49) (v00t48, v01t48) (v00t47, v01t47) (v00t46, v01t46) := .next step48 c0t49
  have step50 : Chain false 50 (v00t50, v01t50) (v00t49, v01t49) (v00t48, v01t48) (v00t47, v01t47) := .next step49 c0t50
  have step51 : Chain false 51 (v00t51, v01t51) (v00t50, v01t50) (v00t49, v01t49) (v00t48, v01t48) := .next step50 c0t51
  have step52 : Chain false 52 (v00t52, v01t52) (v00t51, v01t51) (v00t50, v01t50) (v00t49, v01t49) := .next step51 c0t52
  have step53 : Chain false 53 (v00t53, v01t53) (v00t52, v01t52) (v00t51, v01t51) (v00t50, v01t50) := .next step52 c0t53
  have step54 : Chain false 54 (v00t54, v01t54) (v00t53, v01t53) (v00t52, v01t52) (v00t51, v01t51) := .next step53 c0t54
  have step55 : Chain false 55 (v00t55, v01t55) (v00t54, v01t54) (v00t53, v01t53) (v00t52, v01t52) := .next step54 c0t55
  have step56 : Chain false 56 (v00t56, v01t56) (v00t55, v01t55) (v00t54, v01t54) (v00t53, v01t53) := .next step55 c0t56
  have step57 : Chain false 57 (v00t57, v01t57) (v00t56, v01t56) (v00t55, v01t55) (v00t54, v01t54) := .next step56 c0t57
  have step58 : Chain false 58 (v00t58, v01t58) (v00t57, v01t57) (v00t56, v01t56) (v00t55, v01t55) := .next step57 c0t58
  have step59 : Chain false 59 (v00t59, v01t59) (v00t58, v01t58) (v00t57, v01t57) (v00t56, v01t56) := .next step58 c0t59
  have step60 : Chain false 60 (v00t60, v01t60) (v00t59, v01t59) (v00t58, v01t58) (v00t57, v01t57) := .next step59 c0t60
  have step61 : Chain false 61 (v00t61, v01t61) (v00t60, v01t60) (v00t59, v01t59) (v00t58, v01t58) := .next step60 c0t61
  have step62 : Chain false 62 (v00t62, v01t62) (v00t61, v01t61) (v00t60, v01t60) (v00t59, v01t59) := .next step61 c0t62
  have step63 : Chain false 63 (v00t63, v01t63) (v00t62, v01t62) (v00t61, v01t61) (v00t60, v01t60) := .next step62 c0t63
  have step64 : Chain false 64 (v00t64, v01t64) (v00t63, v01t63) (v00t62, v01t62) (v00t61, v01t61) := .next step63 c0t64
  have step65 : Chain false 65 (v00t65, v01t65) (v00t64, v01t64) (v00t63, v01t63) (v00t62, v01t62) := .next step64 c0t65
  have step66 : Chain false 66 (v00t66, v01t66) (v00t65, v01t65) (v00t64, v01t64) (v00t63, v01t63) := .next step65 c0t66
  have step67 : Chain false 67 (v00t67, v01t67) (v00t66, v01t66) (v00t65, v01t65) (v00t64, v01t64) := .next step66 c0t67
  have step68 : Chain false 68 (v00t68, v01t68) (v00t67, v01t67) (v00t66, v01t66) (v00t65, v01t65) := .next step67 c0t68
  have step69 : Chain false 69 (v00t69, v01t69) (v00t68, v01t68) (v00t67, v01t67) (v00t66, v01t66) := .next step68 c0t69
  have step70 : Chain false 70 (v00t70, v01t70) (v00t69, v01t69) (v00t68, v01t68) (v00t67, v01t67) := .next step69 c0t70
  have step71 : Chain false 71 (v00t71, v01t71) (v00t70, v01t70) (v00t69, v01t69) (v00t68, v01t68) := .next step70 c0t71
  exact ⟨_,_,_,_,step71⟩

#print axioms paid0
end CollatzLocal.TritCube.Path.Fan.Twin.Pack.Raw
end
