module
public import FanTwinPackRaw
public import FanTwinPackC1At01
public import FanTwinPackC1At03
public import FanTwinPackC1At05
public import FanTwinPackC1At07
public import FanTwinPackC1At09
public import FanTwinPackC1At11
public import FanTwinPackC1At13
public import FanTwinPackC1At15
public import FanTwinPackC1At17
public import FanTwinPackC1At19
public import FanTwinPackC1At21
public import FanTwinPackC1At23
public import FanTwinPackC1At25
public import FanTwinPackC1At27
public import FanTwinPackC1At29
public import FanTwinPackC1At31
public import FanTwinPackC1At33
public import FanTwinPackC1At35
public import FanTwinPackC1At37
public import FanTwinPackC1At39
public import FanTwinPackC1At41
public import FanTwinPackC1At43
public import FanTwinPackC1At45
public import FanTwinPackC1At47
public import FanTwinPackC1At49
public import FanTwinPackC1At51
public import FanTwinPackC1At53
public import FanTwinPackC1At55
public import FanTwinPackC1At57
public import FanTwinPackC1At59
public import FanTwinPackC1At61
public import FanTwinPackC1At63
public import FanTwinPackC1At65
public import FanTwinPackC1At67
public import FanTwinPackC1At69
public import FanTwinPackC1At71

public section
namespace CollatzLocal.TritCube.Path.Fan.Twin.Pack.Raw
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option exponentiation.threshold 1500000

theorem paid1 : Proof true := by
  have step0 : Chain true 0 base base base base := .init
  have step1 : Chain true 1 (v10t01, v11t01) base base base := .next step0 c1t01
  have step2 : Chain true 2 (v10t02, v11t02) (v10t01, v11t01) base base := .next step1 c1t02
  have step3 : Chain true 3 (v10t03, v11t03) (v10t02, v11t02) (v10t01, v11t01) base := .next step2 c1t03
  have step4 : Chain true 4 (v10t04, v11t04) (v10t03, v11t03) (v10t02, v11t02) (v10t01, v11t01) := .next step3 c1t04
  have step5 : Chain true 5 (v10t05, v11t05) (v10t04, v11t04) (v10t03, v11t03) (v10t02, v11t02) := .next step4 c1t05
  have step6 : Chain true 6 (v10t06, v11t06) (v10t05, v11t05) (v10t04, v11t04) (v10t03, v11t03) := .next step5 c1t06
  have step7 : Chain true 7 (v10t07, v11t07) (v10t06, v11t06) (v10t05, v11t05) (v10t04, v11t04) := .next step6 c1t07
  have step8 : Chain true 8 (v10t08, v11t08) (v10t07, v11t07) (v10t06, v11t06) (v10t05, v11t05) := .next step7 c1t08
  have step9 : Chain true 9 (v10t09, v11t09) (v10t08, v11t08) (v10t07, v11t07) (v10t06, v11t06) := .next step8 c1t09
  have step10 : Chain true 10 (v10t10, v11t10) (v10t09, v11t09) (v10t08, v11t08) (v10t07, v11t07) := .next step9 c1t10
  have step11 : Chain true 11 (v10t11, v11t11) (v10t10, v11t10) (v10t09, v11t09) (v10t08, v11t08) := .next step10 c1t11
  have step12 : Chain true 12 (v10t12, v11t12) (v10t11, v11t11) (v10t10, v11t10) (v10t09, v11t09) := .next step11 c1t12
  have step13 : Chain true 13 (v10t13, v11t13) (v10t12, v11t12) (v10t11, v11t11) (v10t10, v11t10) := .next step12 c1t13
  have step14 : Chain true 14 (v10t14, v11t14) (v10t13, v11t13) (v10t12, v11t12) (v10t11, v11t11) := .next step13 c1t14
  have step15 : Chain true 15 (v10t15, v11t15) (v10t14, v11t14) (v10t13, v11t13) (v10t12, v11t12) := .next step14 c1t15
  have step16 : Chain true 16 (v10t16, v11t16) (v10t15, v11t15) (v10t14, v11t14) (v10t13, v11t13) := .next step15 c1t16
  have step17 : Chain true 17 (v10t17, v11t17) (v10t16, v11t16) (v10t15, v11t15) (v10t14, v11t14) := .next step16 c1t17
  have step18 : Chain true 18 (v10t18, v11t18) (v10t17, v11t17) (v10t16, v11t16) (v10t15, v11t15) := .next step17 c1t18
  have step19 : Chain true 19 (v10t19, v11t19) (v10t18, v11t18) (v10t17, v11t17) (v10t16, v11t16) := .next step18 c1t19
  have step20 : Chain true 20 (v10t20, v11t20) (v10t19, v11t19) (v10t18, v11t18) (v10t17, v11t17) := .next step19 c1t20
  have step21 : Chain true 21 (v10t21, v11t21) (v10t20, v11t20) (v10t19, v11t19) (v10t18, v11t18) := .next step20 c1t21
  have step22 : Chain true 22 (v10t22, v11t22) (v10t21, v11t21) (v10t20, v11t20) (v10t19, v11t19) := .next step21 c1t22
  have step23 : Chain true 23 (v10t23, v11t23) (v10t22, v11t22) (v10t21, v11t21) (v10t20, v11t20) := .next step22 c1t23
  have step24 : Chain true 24 (v10t24, v11t24) (v10t23, v11t23) (v10t22, v11t22) (v10t21, v11t21) := .next step23 c1t24
  have step25 : Chain true 25 (v10t25, v11t25) (v10t24, v11t24) (v10t23, v11t23) (v10t22, v11t22) := .next step24 c1t25
  have step26 : Chain true 26 (v10t26, v11t26) (v10t25, v11t25) (v10t24, v11t24) (v10t23, v11t23) := .next step25 c1t26
  have step27 : Chain true 27 (v10t27, v11t27) (v10t26, v11t26) (v10t25, v11t25) (v10t24, v11t24) := .next step26 c1t27
  have step28 : Chain true 28 (v10t28, v11t28) (v10t27, v11t27) (v10t26, v11t26) (v10t25, v11t25) := .next step27 c1t28
  have step29 : Chain true 29 (v10t29, v11t29) (v10t28, v11t28) (v10t27, v11t27) (v10t26, v11t26) := .next step28 c1t29
  have step30 : Chain true 30 (v10t30, v11t30) (v10t29, v11t29) (v10t28, v11t28) (v10t27, v11t27) := .next step29 c1t30
  have step31 : Chain true 31 (v10t31, v11t31) (v10t30, v11t30) (v10t29, v11t29) (v10t28, v11t28) := .next step30 c1t31
  have step32 : Chain true 32 (v10t32, v11t32) (v10t31, v11t31) (v10t30, v11t30) (v10t29, v11t29) := .next step31 c1t32
  have step33 : Chain true 33 (v10t33, v11t33) (v10t32, v11t32) (v10t31, v11t31) (v10t30, v11t30) := .next step32 c1t33
  have step34 : Chain true 34 (v10t34, v11t34) (v10t33, v11t33) (v10t32, v11t32) (v10t31, v11t31) := .next step33 c1t34
  have step35 : Chain true 35 (v10t35, v11t35) (v10t34, v11t34) (v10t33, v11t33) (v10t32, v11t32) := .next step34 c1t35
  have step36 : Chain true 36 (v10t36, v11t36) (v10t35, v11t35) (v10t34, v11t34) (v10t33, v11t33) := .next step35 c1t36
  have step37 : Chain true 37 (v10t37, v11t37) (v10t36, v11t36) (v10t35, v11t35) (v10t34, v11t34) := .next step36 c1t37
  have step38 : Chain true 38 (v10t38, v11t38) (v10t37, v11t37) (v10t36, v11t36) (v10t35, v11t35) := .next step37 c1t38
  have step39 : Chain true 39 (v10t39, v11t39) (v10t38, v11t38) (v10t37, v11t37) (v10t36, v11t36) := .next step38 c1t39
  have step40 : Chain true 40 (v10t40, v11t40) (v10t39, v11t39) (v10t38, v11t38) (v10t37, v11t37) := .next step39 c1t40
  have step41 : Chain true 41 (v10t41, v11t41) (v10t40, v11t40) (v10t39, v11t39) (v10t38, v11t38) := .next step40 c1t41
  have step42 : Chain true 42 (v10t42, v11t42) (v10t41, v11t41) (v10t40, v11t40) (v10t39, v11t39) := .next step41 c1t42
  have step43 : Chain true 43 (v10t43, v11t43) (v10t42, v11t42) (v10t41, v11t41) (v10t40, v11t40) := .next step42 c1t43
  have step44 : Chain true 44 (v10t44, v11t44) (v10t43, v11t43) (v10t42, v11t42) (v10t41, v11t41) := .next step43 c1t44
  have step45 : Chain true 45 (v10t45, v11t45) (v10t44, v11t44) (v10t43, v11t43) (v10t42, v11t42) := .next step44 c1t45
  have step46 : Chain true 46 (v10t46, v11t46) (v10t45, v11t45) (v10t44, v11t44) (v10t43, v11t43) := .next step45 c1t46
  have step47 : Chain true 47 (v10t47, v11t47) (v10t46, v11t46) (v10t45, v11t45) (v10t44, v11t44) := .next step46 c1t47
  have step48 : Chain true 48 (v10t48, v11t48) (v10t47, v11t47) (v10t46, v11t46) (v10t45, v11t45) := .next step47 c1t48
  have step49 : Chain true 49 (v10t49, v11t49) (v10t48, v11t48) (v10t47, v11t47) (v10t46, v11t46) := .next step48 c1t49
  have step50 : Chain true 50 (v10t50, v11t50) (v10t49, v11t49) (v10t48, v11t48) (v10t47, v11t47) := .next step49 c1t50
  have step51 : Chain true 51 (v10t51, v11t51) (v10t50, v11t50) (v10t49, v11t49) (v10t48, v11t48) := .next step50 c1t51
  have step52 : Chain true 52 (v10t52, v11t52) (v10t51, v11t51) (v10t50, v11t50) (v10t49, v11t49) := .next step51 c1t52
  have step53 : Chain true 53 (v10t53, v11t53) (v10t52, v11t52) (v10t51, v11t51) (v10t50, v11t50) := .next step52 c1t53
  have step54 : Chain true 54 (v10t54, v11t54) (v10t53, v11t53) (v10t52, v11t52) (v10t51, v11t51) := .next step53 c1t54
  have step55 : Chain true 55 (v10t55, v11t55) (v10t54, v11t54) (v10t53, v11t53) (v10t52, v11t52) := .next step54 c1t55
  have step56 : Chain true 56 (v10t56, v11t56) (v10t55, v11t55) (v10t54, v11t54) (v10t53, v11t53) := .next step55 c1t56
  have step57 : Chain true 57 (v10t57, v11t57) (v10t56, v11t56) (v10t55, v11t55) (v10t54, v11t54) := .next step56 c1t57
  have step58 : Chain true 58 (v10t58, v11t58) (v10t57, v11t57) (v10t56, v11t56) (v10t55, v11t55) := .next step57 c1t58
  have step59 : Chain true 59 (v10t59, v11t59) (v10t58, v11t58) (v10t57, v11t57) (v10t56, v11t56) := .next step58 c1t59
  have step60 : Chain true 60 (v10t60, v11t60) (v10t59, v11t59) (v10t58, v11t58) (v10t57, v11t57) := .next step59 c1t60
  have step61 : Chain true 61 (v10t61, v11t61) (v10t60, v11t60) (v10t59, v11t59) (v10t58, v11t58) := .next step60 c1t61
  have step62 : Chain true 62 (v10t62, v11t62) (v10t61, v11t61) (v10t60, v11t60) (v10t59, v11t59) := .next step61 c1t62
  have step63 : Chain true 63 (v10t63, v11t63) (v10t62, v11t62) (v10t61, v11t61) (v10t60, v11t60) := .next step62 c1t63
  have step64 : Chain true 64 (v10t64, v11t64) (v10t63, v11t63) (v10t62, v11t62) (v10t61, v11t61) := .next step63 c1t64
  have step65 : Chain true 65 (v10t65, v11t65) (v10t64, v11t64) (v10t63, v11t63) (v10t62, v11t62) := .next step64 c1t65
  have step66 : Chain true 66 (v10t66, v11t66) (v10t65, v11t65) (v10t64, v11t64) (v10t63, v11t63) := .next step65 c1t66
  have step67 : Chain true 67 (v10t67, v11t67) (v10t66, v11t66) (v10t65, v11t65) (v10t64, v11t64) := .next step66 c1t67
  have step68 : Chain true 68 (v10t68, v11t68) (v10t67, v11t67) (v10t66, v11t66) (v10t65, v11t65) := .next step67 c1t68
  have step69 : Chain true 69 (v10t69, v11t69) (v10t68, v11t68) (v10t67, v11t67) (v10t66, v11t66) := .next step68 c1t69
  have step70 : Chain true 70 (v10t70, v11t70) (v10t69, v11t69) (v10t68, v11t68) (v10t67, v11t67) := .next step69 c1t70
  have step71 : Chain true 71 (v10t71, v11t71) (v10t70, v11t70) (v10t69, v11t69) (v10t68, v11t68) := .next step70 c1t71
  exact ⟨_,_,_,_,step71⟩

#print axioms paid1
end CollatzLocal.TritCube.Path.Fan.Twin.Pack.Raw
end
