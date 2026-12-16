import SmallDiameterColoring.CommonMachine14
import SmallDiameterColoring.Executable

namespace SmallDiameterColoring.SIM14.Propagation

def pairVal (a : Nat × Nat) : Value := .pair (.nat a.1) (.nat a.2)
def pairsVal (xs : List (Nat × Nat)) : Value := listVal (xs.map pairVal)
def moveVal (t : Nat × Nat × Nat) : Value := .pair (.nat t.1) (.pair (.nat t.2.1) (.nat t.2.2))
def movesVal (xs : List (Nat × Nat × Nat)) : Value := listVal (xs.map moveVal)
def indexPair {n m : Nat} (a : Fin n × Fin m) : Nat × Nat := (a.1.val,a.2.val)
def indexMove {n : Nat} (t : Exec.Move n) : Nat × Nat × Nat := (t.1.val,t.2.1.val,t.2.2.val)
def stateVal {n : Nat} (s : Exec.State n) : Value := pairsVal (s.map indexPair)
def edgesVal {n : Nat} (g : Exec.EGraph n) : Value := pairsVal (g.edges.map indexPair)
def sourceMovesVal {n : Nat} (xs : List (Exec.Move n)) : Value := movesVal (xs.map indexMove)

end SmallDiameterColoring.SIM14.Propagation
