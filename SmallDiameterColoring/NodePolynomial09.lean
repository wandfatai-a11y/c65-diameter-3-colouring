import SmallDiameterColoring.ConcreteNodeBudget09

namespace SmallDiameterColoring
namespace Sampling

theorem nodePolynomial09_monomial (n : Nat) :
    nodePolynomial09 n≤10^100*(n+2)^12 := by
  simp only [nodePolynomial09, rejectBudget09, muBudget09, parameterBudget09, branchPolynomial09, finalPolynomial09,
    firstBudget09, Exec.degreeBudget, Exec.findB2Budget, Exec.destBudget, Exec.witnessBudget, Exec.pathBudget,
    Exec.b1Budget, Exec.b2Budget, Exec.hitsBudget, fullFamilyBudget, familyPreparedBudget, reversalBudget,
    Exec.assignmentBudget, candidateDirectBudget, seedBudget, leafBudget, leafTrialBudget,
    TwoSAT.terminalBudget, TwoSAT.fullStage, TwoSAT.widthBound, Exec.polynomial, Exec.roundBudget, Exec.generation, K, a]
  ring_nf
  omega


end Sampling
end SmallDiameterColoring
