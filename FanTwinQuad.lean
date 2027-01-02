module
public import FanTwinQuadGuard
public import FanTwinQuadC0At01
public import FanTwinQuadC0At13
public import FanTwinQuadC0At25
public import FanTwinQuadC0At37
public import FanTwinQuadC0At49
public import FanTwinQuadC0At61
public import FanTwinQuadC1At01
public import FanTwinQuadC1At13
public import FanTwinQuadC1At25
public import FanTwinQuadC1At37
public import FanTwinQuadC1At49
public import FanTwinQuadC1At61

namespace CollatzLocal.TritCube.Path.Fan.Tide.Twin.Quad
open Raw
set_option maxHeartbeats 9000000
set_option maxRecDepth 26000
set_option Elab.async false

private theorem chain0 : Proof false := by
  have h0 : Chain false 0 base base base base := .init
  have h1 := Chain.next h0 c0t01
  have h2 := Chain.next h1 c0t02
  have h3 := Chain.next h2 c0t03
  have h4 := Chain.next h3 c0t04
  have h5 := Chain.next h4 c0t05
  have h6 := Chain.next h5 c0t06
  have h7 := Chain.next h6 c0t07
  have h8 := Chain.next h7 c0t08
  have h9 := Chain.next h8 c0t09
  have h10 := Chain.next h9 c0t10
  have h11 := Chain.next h10 c0t11
  have h12 := Chain.next h11 c0t12
  have h13 := Chain.next h12 c0t13
  have h14 := Chain.next h13 c0t14
  have h15 := Chain.next h14 c0t15
  have h16 := Chain.next h15 c0t16
  have h17 := Chain.next h16 c0t17
  have h18 := Chain.next h17 c0t18
  have h19 := Chain.next h18 c0t19
  have h20 := Chain.next h19 c0t20
  have h21 := Chain.next h20 c0t21
  have h22 := Chain.next h21 c0t22
  have h23 := Chain.next h22 c0t23
  have h24 := Chain.next h23 c0t24
  have h25 := Chain.next h24 c0t25
  have h26 := Chain.next h25 c0t26
  have h27 := Chain.next h26 c0t27
  have h28 := Chain.next h27 c0t28
  have h29 := Chain.next h28 c0t29
  have h30 := Chain.next h29 c0t30
  have h31 := Chain.next h30 c0t31
  have h32 := Chain.next h31 c0t32
  have h33 := Chain.next h32 c0t33
  have h34 := Chain.next h33 c0t34
  have h35 := Chain.next h34 c0t35
  have h36 := Chain.next h35 c0t36
  have h37 := Chain.next h36 c0t37
  have h38 := Chain.next h37 c0t38
  have h39 := Chain.next h38 c0t39
  have h40 := Chain.next h39 c0t40
  have h41 := Chain.next h40 c0t41
  have h42 := Chain.next h41 c0t42
  have h43 := Chain.next h42 c0t43
  have h44 := Chain.next h43 c0t44
  have h45 := Chain.next h44 c0t45
  have h46 := Chain.next h45 c0t46
  have h47 := Chain.next h46 c0t47
  have h48 := Chain.next h47 c0t48
  have h49 := Chain.next h48 c0t49
  have h50 := Chain.next h49 c0t50
  have h51 := Chain.next h50 c0t51
  have h52 := Chain.next h51 c0t52
  have h53 := Chain.next h52 c0t53
  have h54 := Chain.next h53 c0t54
  have h55 := Chain.next h54 c0t55
  have h56 := Chain.next h55 c0t56
  have h57 := Chain.next h56 c0t57
  have h58 := Chain.next h57 c0t58
  have h59 := Chain.next h58 c0t59
  have h60 := Chain.next h59 c0t60
  have h61 := Chain.next h60 c0t61
  have h62 := Chain.next h61 c0t62
  have h63 := Chain.next h62 c0t63
  have h64 := Chain.next h63 c0t64
  have h65 := Chain.next h64 c0t65
  have h66 := Chain.next h65 c0t66
  have h67 := Chain.next h66 c0t67
  have h68 := Chain.next h67 c0t68
  have h69 := Chain.next h68 c0t69
  have h70 := Chain.next h69 c0t70
  have h71 := Chain.next h70 c0t71
  exact ⟨_,_,_,_,h71⟩

private theorem chain1 : Proof true := by
  have h0 : Chain true 0 base base base base := .init
  have h1 := Chain.next h0 c1t01
  have h2 := Chain.next h1 c1t02
  have h3 := Chain.next h2 c1t03
  have h4 := Chain.next h3 c1t04
  have h5 := Chain.next h4 c1t05
  have h6 := Chain.next h5 c1t06
  have h7 := Chain.next h6 c1t07
  have h8 := Chain.next h7 c1t08
  have h9 := Chain.next h8 c1t09
  have h10 := Chain.next h9 c1t10
  have h11 := Chain.next h10 c1t11
  have h12 := Chain.next h11 c1t12
  have h13 := Chain.next h12 c1t13
  have h14 := Chain.next h13 c1t14
  have h15 := Chain.next h14 c1t15
  have h16 := Chain.next h15 c1t16
  have h17 := Chain.next h16 c1t17
  have h18 := Chain.next h17 c1t18
  have h19 := Chain.next h18 c1t19
  have h20 := Chain.next h19 c1t20
  have h21 := Chain.next h20 c1t21
  have h22 := Chain.next h21 c1t22
  have h23 := Chain.next h22 c1t23
  have h24 := Chain.next h23 c1t24
  have h25 := Chain.next h24 c1t25
  have h26 := Chain.next h25 c1t26
  have h27 := Chain.next h26 c1t27
  have h28 := Chain.next h27 c1t28
  have h29 := Chain.next h28 c1t29
  have h30 := Chain.next h29 c1t30
  have h31 := Chain.next h30 c1t31
  have h32 := Chain.next h31 c1t32
  have h33 := Chain.next h32 c1t33
  have h34 := Chain.next h33 c1t34
  have h35 := Chain.next h34 c1t35
  have h36 := Chain.next h35 c1t36
  have h37 := Chain.next h36 c1t37
  have h38 := Chain.next h37 c1t38
  have h39 := Chain.next h38 c1t39
  have h40 := Chain.next h39 c1t40
  have h41 := Chain.next h40 c1t41
  have h42 := Chain.next h41 c1t42
  have h43 := Chain.next h42 c1t43
  have h44 := Chain.next h43 c1t44
  have h45 := Chain.next h44 c1t45
  have h46 := Chain.next h45 c1t46
  have h47 := Chain.next h46 c1t47
  have h48 := Chain.next h47 c1t48
  have h49 := Chain.next h48 c1t49
  have h50 := Chain.next h49 c1t50
  have h51 := Chain.next h50 c1t51
  have h52 := Chain.next h51 c1t52
  have h53 := Chain.next h52 c1t53
  have h54 := Chain.next h53 c1t54
  have h55 := Chain.next h54 c1t55
  have h56 := Chain.next h55 c1t56
  have h57 := Chain.next h56 c1t57
  have h58 := Chain.next h57 c1t58
  have h59 := Chain.next h58 c1t59
  have h60 := Chain.next h59 c1t60
  have h61 := Chain.next h60 c1t61
  have h62 := Chain.next h61 c1t62
  have h63 := Chain.next h62 c1t63
  have h64 := Chain.next h63 c1t64
  have h65 := Chain.next h64 c1t65
  have h66 := Chain.next h65 c1t66
  have h67 := Chain.next h66 c1t67
  have h68 := Chain.next h67 c1t68
  have h69 := Chain.next h68 c1t69
  have h70 := Chain.next h69 c1t70
  have h71 := Chain.next h70 c1t71
  exact ⟨_,_,_,_,h71⟩

public theorem logical_cap (sg flip : Bool) (x : ℕ) (hx : x%3≠0) :
    logical sg 71 flip x ≤ 546051404 := by
  cases sg
  · exact from_proof chain0 flip x hx
  · exact from_proof chain1 flip x hx

#print axioms logical_cap
end CollatzLocal.TritCube.Path.Fan.Tide.Twin.Quad
