module

public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! # Two real embeddings and integral units, with both choices of norm -/
open Finset
open scoped Classical
noncomputable section
namespace SmallRoots
@[expose] public section

/-- The positive squarefree representative at a positive integer. -/
def sf (n : ℕ) := (exists_sq_mul_squarefree n).choose_spec.choose

/-- The maximal square divisor is the square of this factor at positive inputs. -/
def part (n : ℕ) := (exists_sq_mul_squarefree n).choose

/-- The two real conjugates in the basis one and square root of d. -/
def conjugates (d : ℕ) (u v : ℝ) :=
  ∃ a b : ℚ, u = a + b*Real.sqrt d ∧ v = a - b*Real.sqrt d

/-- Both conjugates are algebraic integers and their norm is a unit in the integers.
Rational coordinates accommodate the full ring, including half-integral coefficients. -/
def unitPair (d : ℕ) (u v : ℝ) :=
  conjugates d u v ∧ IsIntegral ℤ u ∧ IsIntegral ℤ v ∧ (u*v=1 ∨ u*v= -1)

/-- A unit of the full order as seen in the positive embedding. -/
def fieldUnit (d : ℕ) (u : ℝ) := ∃ v, unitPair d u v

/-- The least unit greater than one. -/
def fundamental (d : ℕ) (u : ℝ) :=
  fieldUnit d u ∧ 1<u ∧ ∀ w, fieldUnit d w → 1<w → u≤w

/-- The four linear factors from the paper. -/
def D (n : ℕ) := n*(n+1)*((3*n+1)*(3*n+2))

/-- The dyadic set of X possible indices. -/
def origins (X : ℕ) := Ico X (2*X)

/-- Distinguished unit in the positive embedding. -/
def U (n : ℕ) := ((9*n*(n+1)+1:ℕ):ℝ) + 3*part (D n)*Real.sqrt (sf (D n))

/-- Positive indices up to a cutoff for which the displayed unit is not fundamental. -/
def exceptions (X : ℕ) :=
  (Icc 1 X).filter fun n => ¬ fundamental (sf (D n)) (U n)

/-- Indices where the unit is an e-th power in the full group. -/
def powers (e X : ℕ) :=
  (Icc 1 X).filter fun n => ∃ u, fieldUnit (sf (D n)) u ∧ u^e = U n

end
end SmallRoots
end
