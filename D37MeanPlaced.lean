module
public import D37MeanEdge0
public import D37MeanEdge1
public import D37MeanEdge2
public import D37MeanEdge3
public import D37MeanPos00
public import D37MeanPos01
public import D37MeanPos02
public import D37MeanPos03
public import D37MeanPos04
public import D37MeanPos05
public import D37MeanPos06
public import D37MeanPos07
public import D37MeanPos08
public import D37MeanPos09
public import D37MeanPos10
public import D37MeanPos11

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 6000

theorem vertices : ∀ i ≤ M, Vertex anchor i := by
  have h : ∀ i < 14337, Vertex anchor (0+i) :=
    (combine (combine axis0 axis4096) (combine axis8192 axis12288))
  intro i hi
  simpa only [Nat.zero_add] using h i (Nat.lt_succ_of_le hi)

theorem placed (t : Nat) (hl : 67 ≤ t) (hu : t ≤ 138) :
    ∀ i < (Intake.tape t).n, Ticket anchor positions t i := by
  by_cases h102 : t ≤ 102
  ·
    by_cases h84 : t ≤ 84
    ·
      by_cases h75 : t ≤ 75
      ·
        by_cases h71 : t ≤ 71
        ·
          by_cases h69 : t ≤ 69
          ·
            by_cases h68 : t ≤ 68
            ·
              by_cases h67 : t ≤ 67
              ·
                have ht : t=67 := by omega
                subst t
                have hh := ends67
                simp only [Nat.zero_add] at hh
                exact hh
              have ht : t=68 := by omega
              subst t
              have hh := ends68
              simp only [Nat.zero_add] at hh
              exact hh
            have ht : t=69 := by omega
            subst t
            have hh := ends69
            simp only [Nat.zero_add] at hh
            exact hh
          by_cases h70 : t ≤ 70
          ·
            have ht : t=70 := by omega
            subst t
            have hh := ends70
            simp only [Nat.zero_add] at hh
            exact hh
          have ht : t=71 := by omega
          subst t
          have hh := ends71
          simp only [Nat.zero_add] at hh
          exact hh
        by_cases h73 : t ≤ 73
        ·
          by_cases h72 : t ≤ 72
          ·
            have ht : t=72 := by omega
            subst t
            have hh := ends72
            simp only [Nat.zero_add] at hh
            exact hh
          have ht : t=73 := by omega
          subst t
          have hh := ends73
          simp only [Nat.zero_add] at hh
          exact hh
        by_cases h74 : t ≤ 74
        ·
          have ht : t=74 := by omega
          subst t
          have hh := ends74
          simp only [Nat.zero_add] at hh
          exact hh
        have ht : t=75 := by omega
        subst t
        have hh := ends75
        simp only [Nat.zero_add] at hh
        exact hh
      by_cases h80 : t ≤ 80
      ·
        by_cases h78 : t ≤ 78
        ·
          by_cases h77 : t ≤ 77
          ·
            by_cases h76 : t ≤ 76
            ·
              have ht : t=76 := by omega
              subst t
              have hh := ends76
              simp only [Nat.zero_add] at hh
              exact hh
            have ht : t=77 := by omega
            subst t
            have hh := ends77
            simp only [Nat.zero_add] at hh
            exact hh
          have ht : t=78 := by omega
          subst t
          have hh := ends78
          simp only [Nat.zero_add] at hh
          exact hh
        by_cases h79 : t ≤ 79
        ·
          have ht : t=79 := by omega
          subst t
          have hh := ends79
          simp only [Nat.zero_add] at hh
          exact hh
        have ht : t=80 := by omega
        subst t
        have hh := ends80
        simp only [Nat.zero_add] at hh
        exact hh
      by_cases h82 : t ≤ 82
      ·
        by_cases h81 : t ≤ 81
        ·
          have ht : t=81 := by omega
          subst t
          have hh := ends81
          simp only [Nat.zero_add] at hh
          exact hh
        have ht : t=82 := by omega
        subst t
        have hh := ends82
        simp only [Nat.zero_add] at hh
        exact hh
      by_cases h83 : t ≤ 83
      ·
        have ht : t=83 := by omega
        subst t
        have hh := ends83
        simp only [Nat.zero_add] at hh
        exact hh
      have ht : t=84 := by omega
      subst t
      have hh := ends84
      simp only [Nat.zero_add] at hh
      exact hh
    by_cases h93 : t ≤ 93
    ·
      by_cases h89 : t ≤ 89
      ·
        by_cases h87 : t ≤ 87
        ·
          by_cases h86 : t ≤ 86
          ·
            by_cases h85 : t ≤ 85
            ·
              have ht : t=85 := by omega
              subst t
              have hh := ends85
              simp only [Nat.zero_add] at hh
              exact hh
            have ht : t=86 := by omega
            subst t
            have hh := ends86
            simp only [Nat.zero_add] at hh
            exact hh
          have ht : t=87 := by omega
          subst t
          have hh := ends87
          simp only [Nat.zero_add] at hh
          exact hh
        by_cases h88 : t ≤ 88
        ·
          have ht : t=88 := by omega
          subst t
          have hh := ends88
          simp only [Nat.zero_add] at hh
          exact hh
        have ht : t=89 := by omega
        subst t
        have hh := ends89
        simp only [Nat.zero_add] at hh
        exact hh
      by_cases h91 : t ≤ 91
      ·
        by_cases h90 : t ≤ 90
        ·
          have ht : t=90 := by omega
          subst t
          have hh := ends90
          simp only [Nat.zero_add] at hh
          exact hh
        have ht : t=91 := by omega
        subst t
        have hh := ends91
        simp only [Nat.zero_add] at hh
        exact hh
      by_cases h92 : t ≤ 92
      ·
        have ht : t=92 := by omega
        subst t
        have hh := ends92
        simp only [Nat.zero_add] at hh
        exact hh
      have ht : t=93 := by omega
      subst t
      have hh := ends93
      simp only [Nat.zero_add] at hh
      exact hh
    by_cases h98 : t ≤ 98
    ·
      by_cases h96 : t ≤ 96
      ·
        by_cases h95 : t ≤ 95
        ·
          by_cases h94 : t ≤ 94
          ·
            have ht : t=94 := by omega
            subst t
            have hh := ends94
            simp only [Nat.zero_add] at hh
            exact hh
          have ht : t=95 := by omega
          subst t
          have hh := ends95
          simp only [Nat.zero_add] at hh
          exact hh
        have ht : t=96 := by omega
        subst t
        have hh := ends96
        simp only [Nat.zero_add] at hh
        exact hh
      by_cases h97 : t ≤ 97
      ·
        have ht : t=97 := by omega
        subst t
        have hh := ends97
        simp only [Nat.zero_add] at hh
        exact hh
      have ht : t=98 := by omega
      subst t
      have hh := ends98
      simp only [Nat.zero_add] at hh
      exact hh
    by_cases h100 : t ≤ 100
    ·
      by_cases h99 : t ≤ 99
      ·
        have ht : t=99 := by omega
        subst t
        have hh := ends99
        simp only [Nat.zero_add] at hh
        exact hh
      have ht : t=100 := by omega
      subst t
      have hh := ends100
      simp only [Nat.zero_add] at hh
      exact hh
    by_cases h101 : t ≤ 101
    ·
      have ht : t=101 := by omega
      subst t
      have hh := ends101
      simp only [Nat.zero_add] at hh
      exact hh
    have ht : t=102 := by omega
    subst t
    have hh := ends102
    simp only [Nat.zero_add] at hh
    exact hh
  by_cases h120 : t ≤ 120
  ·
    by_cases h111 : t ≤ 111
    ·
      by_cases h107 : t ≤ 107
      ·
        by_cases h105 : t ≤ 105
        ·
          by_cases h104 : t ≤ 104
          ·
            by_cases h103 : t ≤ 103
            ·
              have ht : t=103 := by omega
              subst t
              have hh := ends103
              simp only [Nat.zero_add] at hh
              exact hh
            have ht : t=104 := by omega
            subst t
            have hh := ends104
            simp only [Nat.zero_add] at hh
            exact hh
          have ht : t=105 := by omega
          subst t
          have hh := ends105
          simp only [Nat.zero_add] at hh
          exact hh
        by_cases h106 : t ≤ 106
        ·
          have ht : t=106 := by omega
          subst t
          have hh := ends106
          simp only [Nat.zero_add] at hh
          exact hh
        have ht : t=107 := by omega
        subst t
        have hh := ends107
        simp only [Nat.zero_add] at hh
        exact hh
      by_cases h109 : t ≤ 109
      ·
        by_cases h108 : t ≤ 108
        ·
          have ht : t=108 := by omega
          subst t
          have hh := ends108
          simp only [Nat.zero_add] at hh
          exact hh
        have ht : t=109 := by omega
        subst t
        have hh := ends109
        simp only [Nat.zero_add] at hh
        exact hh
      by_cases h110 : t ≤ 110
      ·
        have ht : t=110 := by omega
        subst t
        have hh := ends110
        simp only [Nat.zero_add] at hh
        exact hh
      have ht : t=111 := by omega
      subst t
      have hh := ends111
      simp only [Nat.zero_add] at hh
      exact hh
    by_cases h116 : t ≤ 116
    ·
      by_cases h114 : t ≤ 114
      ·
        by_cases h113 : t ≤ 113
        ·
          by_cases h112 : t ≤ 112
          ·
            have ht : t=112 := by omega
            subst t
            have hh := ends112
            simp only [Nat.zero_add] at hh
            exact hh
          have ht : t=113 := by omega
          subst t
          have hh := ends113
          simp only [Nat.zero_add] at hh
          exact hh
        have ht : t=114 := by omega
        subst t
        have hh := ends114
        simp only [Nat.zero_add] at hh
        exact hh
      by_cases h115 : t ≤ 115
      ·
        have ht : t=115 := by omega
        subst t
        have hh := ends115
        simp only [Nat.zero_add] at hh
        exact hh
      have ht : t=116 := by omega
      subst t
      have hh := ends116
      simp only [Nat.zero_add] at hh
      exact hh
    by_cases h118 : t ≤ 118
    ·
      by_cases h117 : t ≤ 117
      ·
        have ht : t=117 := by omega
        subst t
        have hh := ends117
        simp only [Nat.zero_add] at hh
        exact hh
      have ht : t=118 := by omega
      subst t
      have hh := ends118
      simp only [Nat.zero_add] at hh
      exact hh
    by_cases h119 : t ≤ 119
    ·
      have ht : t=119 := by omega
      subst t
      have hh := ends119
      simp only [Nat.zero_add] at hh
      exact hh
    have ht : t=120 := by omega
    subst t
    have hh := ends120
    simp only [Nat.zero_add] at hh
    exact hh
  by_cases h129 : t ≤ 129
  ·
    by_cases h125 : t ≤ 125
    ·
      by_cases h123 : t ≤ 123
      ·
        by_cases h122 : t ≤ 122
        ·
          by_cases h121 : t ≤ 121
          ·
            have ht : t=121 := by omega
            subst t
            have hh := ends121
            simp only [Nat.zero_add] at hh
            exact hh
          have ht : t=122 := by omega
          subst t
          have hh := ends122
          simp only [Nat.zero_add] at hh
          exact hh
        have ht : t=123 := by omega
        subst t
        have hh := ends123
        simp only [Nat.zero_add] at hh
        exact hh
      by_cases h124 : t ≤ 124
      ·
        have ht : t=124 := by omega
        subst t
        have hh := ends124
        simp only [Nat.zero_add] at hh
        exact hh
      have ht : t=125 := by omega
      subst t
      have hh := ends125
      simp only [Nat.zero_add] at hh
      exact hh
    by_cases h127 : t ≤ 127
    ·
      by_cases h126 : t ≤ 126
      ·
        have ht : t=126 := by omega
        subst t
        have hh := ends126
        simp only [Nat.zero_add] at hh
        exact hh
      have ht : t=127 := by omega
      subst t
      have hh := ends127
      simp only [Nat.zero_add] at hh
      exact hh
    by_cases h128 : t ≤ 128
    ·
      have ht : t=128 := by omega
      subst t
      have hh := ends128
      simp only [Nat.zero_add] at hh
      exact hh
    have ht : t=129 := by omega
    subst t
    have hh := ends129
    simp only [Nat.zero_add] at hh
    exact hh
  by_cases h134 : t ≤ 134
  ·
    by_cases h132 : t ≤ 132
    ·
      by_cases h131 : t ≤ 131
      ·
        by_cases h130 : t ≤ 130
        ·
          have ht : t=130 := by omega
          subst t
          have hh := ends130
          simp only [Nat.zero_add] at hh
          exact hh
        have ht : t=131 := by omega
        subst t
        have hh := ends131
        simp only [Nat.zero_add] at hh
        exact hh
      have ht : t=132 := by omega
      subst t
      have hh := ends132
      simp only [Nat.zero_add] at hh
      exact hh
    by_cases h133 : t ≤ 133
    ·
      have ht : t=133 := by omega
      subst t
      have hh := ends133
      simp only [Nat.zero_add] at hh
      exact hh
    have ht : t=134 := by omega
    subst t
    have hh := ends134
    simp only [Nat.zero_add] at hh
    exact hh
  by_cases h136 : t ≤ 136
  ·
    by_cases h135 : t ≤ 135
    ·
      have ht : t=135 := by omega
      subst t
      have hh := ends135
      simp only [Nat.zero_add] at hh
      exact hh
    have ht : t=136 := by omega
    subst t
    have hh := ends136
    simp only [Nat.zero_add] at hh
    exact hh
  by_cases h137 : t ≤ 137
  ·
    have ht : t=137 := by omega
    subst t
    have hh := ends137
    simp only [Nat.zero_add] at hh
    exact hh
  have ht : t=138 := by omega
  subst t
  have hh := ends138
  simp only [Nat.zero_add] at hh
  exact hh

#print axioms vertices
#print axioms placed
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
