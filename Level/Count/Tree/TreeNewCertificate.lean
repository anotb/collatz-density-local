module

public import Level.Count.Tree.TreeNewProof
public import Level.Count.Tree.TreeNewCheckA
public import Level.Count.Tree.TreeNewCheckAA
public import Level.Count.Tree.TreeNewCheckAB
public import Level.Count.Tree.TreeNewCheckB
public import Level.Count.Tree.TreeNewCheckBA
public import Level.Count.Tree.TreeNewCheckBB
public import Level.Count.Tree.TreeNewCheckC
public import Level.Count.Tree.TreeNewCheckCA
public import Level.Count.Tree.TreeNewCheckCB
public import Level.Count.Tree.TreeNewCheckD
public import Level.Count.Tree.TreeNewCheckDA
public import Level.Count.Tree.TreeNewCheckDB
public import Level.Count.Tree.TreeNewCheckE
public import Level.Count.Tree.TreeNewCheckEA
public import Level.Count.Tree.TreeNewCheckEB
public import Level.Count.Tree.TreeNewCheckF
public import Level.Count.Tree.TreeNewCheckFA
public import Level.Count.Tree.TreeNewCheckFB
public import Level.Count.Tree.TreeNewCheckG
public import Level.Count.Tree.TreeNewCheckGA
public import Level.Count.Tree.TreeNewCheckGB
public import Level.Count.Tree.TreeNewCheckH
public import Level.Count.Tree.TreeNewCheckHA
public import Level.Count.Tree.TreeNewCheckHB
public import Level.Count.Tree.TreeNewCheckI
public import Level.Count.Tree.TreeNewCheckIA
public import Level.Count.Tree.TreeNewCheckIB

/-! The complete 18-trit principal inequalities and the resulting antichain. -/

@[expose] public section
namespace CollatzLocal.Narrow.NewTree

open Pack NewPack

theorem covered : Cover rowTest 0 6561 :=
  (Cover.append (m := 3159) (n := 3402)
    (Cover.append (m := 1458) (n := 1701)
    (Cover.append (m := 729) (n := 729)
    (Cover.append (m := 243) (n := 486)
    coveredA
    (Cover.append (m := 243) (n := 243)
    coveredAA
    coveredAB))
    (Cover.append (m := 243) (n := 486)
    coveredB
    (Cover.append (m := 243) (n := 243)
    coveredBA
    coveredBB)))
    (Cover.append (m := 729) (n := 972)
    (Cover.append (m := 243) (n := 486)
    coveredC
    (Cover.append (m := 243) (n := 243)
    coveredCA
    coveredCB))
    (Cover.append (m := 486) (n := 486)
    (Cover.append (m := 243) (n := 243)
    coveredD
    coveredDA)
    (Cover.append (m := 243) (n := 243)
    coveredDB
    coveredE))))
    (Cover.append (m := 1701) (n := 1701)
    (Cover.append (m := 729) (n := 972)
    (Cover.append (m := 243) (n := 486)
    coveredEA
    (Cover.append (m := 243) (n := 243)
    coveredEB
    coveredF))
    (Cover.append (m := 486) (n := 486)
    (Cover.append (m := 243) (n := 243)
    coveredFA
    coveredFB)
    (Cover.append (m := 243) (n := 243)
    coveredG
    coveredGA)))
    (Cover.append (m := 729) (n := 972)
    (Cover.append (m := 243) (n := 486)
    coveredGB
    (Cover.append (m := 243) (n := 243)
    coveredH
    coveredHA))
    (Cover.append (m := 486) (n := 486)
    (Cover.append (m := 243) (n := 243)
    coveredHB
    coveredI)
    (Cover.append (m := 243) (n := 243)
    coveredIA
    coveredIB)))))

theorem certificate : PrincipalTable :=
  NewPack.checked_table (n := 6561) (r := 6561) (k := 13) (p := packedValues)
    (by decide) (by decide) (by decide)
    (by simpa only [Batch.digit, pow_zero, Nat.div_one] using tip_test) covered.span.all

open FourRoute CollatzPosDens.Level.FixedTime in
theorem population :
    ∃ A : Finset ℕ, 2 ^ 16157 ≤ A.card ∧
      (∀ x ∈ A, x < 3 ^ 11315 ∧ 3 ^ 11315 ≤ 4 * x ∧ ¬3 ∣ x ∧
        ∃ j ≤ 627690, ∃ E, Trace 5 x j E) ∧
      ∀ x ∈ A, ∀ y ∈ A, ∀ z i j, tmap^[i] z = x → tmap^[j] z = y → x = y :=
  leaf_count certificate

end CollatzLocal.Narrow.NewTree
end
