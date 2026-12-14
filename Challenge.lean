module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Squarefree
public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.ZMod.LocalRing

/-!
# Small roots, exceptional powers and the trace parametrization

The independent statement file uses Mathlib only.
-/

open Finset Filter ArithmeticFunction
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace SmallRoots
@[expose] public section
variable {X L C d n m k p z : ℕ} {u v w : ℝ} {S : Finset ℕ}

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

/-- The first coordinate of the distinguished norm-one solution. -/
def A (n : ℕ) := 9*n*(n+1)+1

/-- Slopes representing the rational square class other than the original slope. -/
def slopes (n : ℕ) : Set ℕ :=
  {k | 1≤k ∧ k≠3 ∧ IsSquare (((k*n+1:ℕ):ℚ)/(3*n+1:ℕ))}

/-- Minimum positive slope in the specified class, excluding three. -/
noncomputable def K (n : ℕ) := sInf (slopes n)

/-- Nontrivial positive representatives, with the representative one removed. -/
def roots (n : ℕ) : Set ℕ := {u | 2≤u ∧ u^2 ≡ 1 [MOD n]}

/-- The first permitted representative. -/
noncomputable def firstRoot (n : ℕ) := sInf (roots n)

/-- The shifted minimum over nonnegative integers. -/
noncomputable def shifted (n : ℕ) := sInf {r : ℕ | n ∣ (r+1)*(r+3)}

/-- All roots, including the identity. -/
def residues (d : ℕ) [NeZero d] :=
  (univ : Finset (ZMod d)).filter fun r => r^2=1

/-- The pairs surviving additive character orthogonality at frequencies h and l. -/
def matching (d : ℕ) [NeZero d] (h l : ℤ) :=
  ((residues d) ×ˢ (residues d)).filter fun rs =>
    (h:ZMod d)*(rs.1-1) = (l:ZMod d)*(rs.2-1)

/-- Rational probability of a matching pair at modulus d. -/
def gram (d : ℕ) [NeZero d] (h l : ℤ) : ℚ :=
  (#(matching d h l):ℚ)/(#(residues d):ℚ)^2

/-- Average of the standard additive character over the translated roots. -/
def rootSum {d : ℕ} [NeZero d] (a : ZMod d) :=
  (∑ r ∈ residues d, ZMod.stdAddChar (a*(r-1)))/(#(residues d):ℂ)

/-- The triangular number attached to the index. -/
def q (n : ℕ) := n*(n+1)/2

/-- The second factor in the decomposition of D divided by four. -/
def B (n : ℕ) := 9*q n+1

/-- Iteration by three plus the square root of eight, starting at index zero. -/
def chain : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | j+1 => (3*(chain j).1 + 4*(chain j).2 + 1, 2*(chain j).1 + 3*(chain j).2 + 1)

/-- Trace polynomial evaluated at an integer, with norm one. -/
def dickson (x : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => x
  | k+2 => x*dickson x (k+1)-dickson x k

/-- The integral trace equation, without changing variables. -/
def curve (p n x : ℕ) := ((6*n+3:ℕ):ℤ)^2=2*dickson x p+5

/-- External integral-point list for the equation of 216.a1.
Only the implication for nonnegative Y is needed here. -/
def cubicList : Prop :=
  ∀ Z Y : ℤ, 0≤Y → Y^2=Z^3-12*Z+20 →
  (Z,Y) ∈ ({(-4,2),(-2,6),(1,3),(2,2),(4,6),(10,30),(22,102),(89,839)} : Finset (ℤ × ℤ))

/-- Uniform integral-point input in the original coordinates.
Only the positive trace branch is needed. A finite bound at three
is sufficient and may be absorbed into the same constant. -/
def pointBound (C : ℕ) :=
  ∀ p : ℕ, p.Prime → Odd p → ∀ S : Finset (ℕ × ℕ),
    (∀ a ∈ S, 3≤a.1 ∧ (a.2:ℤ)^2=2*dickson a.1 p+5) → #S ≤ 2^(C*p^2)

/-- Sifted conditions for the minimal square part. -/
def passes (z n : ℕ) :=
  ¬16∣D n ∧ ¬9∣D n ∧ ∀ p : ℕ, p.Prime → 5≤p → p≤z → ¬p^2∣D n

/-- A predicate that depends only on the residue class modulo M. -/
def periodic (M : ℕ) (P : ℕ → Prop) := ∀ n m, n ≡ m [MOD M] → (P n ↔ P m)

/-- Number of accepted representatives between zero and N minus one. -/
def hits (N : ℕ) (P : ℕ → Prop) := #{n ∈ range N | P n}

/-- Admissible large primes. -/
def large (p : ℕ) := p.Prime ∧ 5≤p

/-- Modulus for the finite sieve. -/
def period (S : Finset ℕ) := 144 * ∏ p ∈ S, p^2

/-- Test obtained by restricting the large-prime conditions to S. -/
def sift (S : Finset ℕ) (n : ℕ) :=
  (¬16∣D n ∧ ¬9∣D n) ∧ ∀ p ∈ S, ¬p^2∣D n

/-- Large primes retained through a finite threshold. -/
def primesTo (z : ℕ) := (range (z+1)).filter large

/-- Local density multiplied over the finite prime range. -/
def productTo (z : ℕ) :=
  (7/18:ℝ)*∏ p ∈ primesTo z, (1-4/(p:ℝ)^2)

/-- Limit of the finite products, equivalently their infimum. -/
def density : ℝ := ⨅ z : ℕ, productTo z

/-- Number of indices in the sector up to and including X. -/
def sector (X : ℕ) := #{n ∈ Icc 1 X | part (D n)=2}

/-- Ordinary partial sum starting at one. -/
def total (f : ℕ → ℝ) (N : ℕ) := ∑ n ∈ Icc 1 N, f n

/-- Logarithmically weighted partial sum starting at one. -/
def logSum (f : ℕ → ℝ) (N : ℕ) := ∑ n ∈ Icc 1 N, f n/(n:ℝ)

/-- Positive indices at which the distinguished unit is fundamental. -/
def regular : Set ℕ := {n | 0<n ∧ fundamental (sf (D n)) (U n)}

/-- Radicands specified by the norm and trace of a fundamental unit. -/
def family : Set ℕ :=
  {d | 1<d ∧ Squarefree d ∧
    ∃ u v, fundamental d u ∧ unitPair d u v ∧ u*v=1 ∧
      ∃ m : ℕ, 9≤m ∧ m%6=3 ∧ 2*(u+v)+5=(m:ℝ)^2}

/-- Squarefree decomposition. -/
theorem Results.split (n : ℕ) : part n ^ 2 * sf n = n := by sorry

/-- A universal integer witness. -/
theorem Results.universal (n : ℕ) : (3*n^2+7*n+5)*n+1 = (3*n+1)*(n+1)^2 := by sorry

/-- Full rational-square criterion. -/
theorem Results.slope_iff (hn : 0<n) :
    k ∈ slopes n ↔ 1≤k ∧ ∃ u : ℕ, 0<u ∧ u≠part (3*n+1) ∧ k*n+1=u^2*sf (3*n+1) := by sorry

/-- The factorisation keeps the square part of the denominator. -/
theorem Results.denominator_constraint (hn : 0<n) (hk : k ∈ slopes n) :
    let t := part (3*n+1)
    let s := sf (3*n+1)
    n.Coprime t ∧ ∃ u : ℕ, 0<u ∧ u≠t ∧ k*n+1=u^2*s ∧
      u^2 ≡ t^2 [MOD n] ∧ (n:ℤ) ∣ ((u:ℤ)-t)*(u+t) := by sorry

/-- A root other than one always exists in this range. -/
theorem Results.root_minimum (hn : 0<n) : firstRoot n ∈ roots n ∧ firstRoot n≤n+1 := by sorry

/-- An explicit upper bound via integer squares. -/
theorem Results.integer_witness {u : ℕ} (hn : 0<n) (h : u ∈ roots n) :
    ∃ k ∈ slopes n, k=3*u^2+(u^2-1)/n ∧ 3<k ∧ k≤4*u^2 := by sorry

/-- Both upper bounds on the true minimum. -/
theorem Results.slope_minimum (hn : 0<n) :
    K n ∈ slopes n ∧ K n ≤ 3*(firstRoot n)^2+((firstRoot n)^2-1)/n ∧
    K n ≤ 4*(firstRoot n)^2 := by sorry

/-- Exact change of variable for the shifted congruence. -/
theorem Results.shifted_minimum (hn : 0<n) : shifted n+2=firstRoot n := by sorry

/-- At modulus five the root gives slope 51. The minimum uses a square of denominator two. -/
theorem Results.five : firstRoot 5=4 ∧ K 5=7 := by sorry

/-- Uniform denominator and two-adic tail without the square-root term. -/
theorem Results.discard (X A J : ℕ) (ha : 0<A) :
    #{n ∈ Ioc X (2*X) | A<part (3*n+1) ∨ 2^(J+1)∣n} ≤
      (6*X+1)/A + 2*X/2^(J+1) := by sorry

/-- The frequency matrix is multiplicative in the modulus. -/
theorem Results.gram_crt {d m : ℕ} [NeZero d] [NeZero m] (hc : d.Coprime m) (h l : ℤ) :
    gram (d*m) h l = gram d h l * gram m h l := by sorry

/-- Universal bound for every factor. -/
theorem Results.gram_le {d : ℕ} [NeZero d] (h l : ℤ) : gram d h l ≤ 1 := by sorry

/-- Diagonal probability for an odd prime power. -/
theorem Results.gram_diagonal {d : ℕ} [NeZero d] [IsLocalRing (ZMod d)] {h : ℤ} (ht : IsUnit (2:ZMod d)) (hh : (h:ZMod d)≠0) :
    gram d h h=1/2 := by sorry

/-- Off-diagonal probability for an odd prime power. -/
theorem Results.gram_off {d : ℕ} [NeZero d] [IsLocalRing (ZMod d)] {h l : ℤ} (ht : IsUnit (2:ZMod d)) (hh : (h:ZMod d)≠0)
    (hl : (l:ZMod d)≠0) (hd : (h:ZMod d)≠l) : gram d h l=1/4 := by sorry

/-- The full Gram matrix, with unrestricted integer frequencies and arbitrary positive modulus. -/
theorem Results.moment_identity (d : ℕ) [NeZero d] (h l : ℤ) :
    (∑ a : ZMod d, rootSum (a*(h:ZMod d)) * conj (rootSum (a*(l:ZMod d)))) / (d:ℂ) = gram d h l := by sorry

/-- Genuine real quadratic field. -/
theorem Results.field_large (hn : 0<n) : 1<sf (D n) := by sorry

/-- Even square factor. -/
theorem Results.even_part (hn : 0 < n) : 2 ∣ part (D n) := by sorry

/-- Norm identity in integer coordinates. -/
theorem Results.coordinate (n : ℕ) : A n ^2 = 9*D n+1 := by sorry

/-- Integrality in the full order. -/
theorem Results.U_pair (n : ℕ) : unitPair (sf (D n)) (U n) (2*A n-U n) := by sorry

/-- Norm one for the distinguished unit. -/
theorem Results.plus_minus (n : ℕ) : U n * (2*A n-U n)=1 := by sorry

/-- Elementary unit bounds. -/
theorem Results.U_bounds (hn : 0<n) : 2*A n-1<U n ∧ U n < 2*(A n:ℝ) := by sorry

/-- Multiplicative spacing of repeated fields. -/
theorem Results.quartic_gap (hn : 0<n) (hlt : n<m) (hs : sf (D n)=sf (D m)) :
    6*n < m := by sorry

/-- The trace is an integer. -/
theorem Results.integral_trace (hu : unitPair d u v) : ∃ x : ℤ, u+v=x := by sorry

/-- A gap that includes units of norm minus one. -/
theorem Results.unit_gap (ha : fieldUnit d u) (hu : 1<u) : 3/2<u := by sorry

/-- Existence of a least unit if there is any unit above one. -/
theorem Results.least_unit (ha : fieldUnit d u) (hu : 1<u) : ∃ w, fundamental d w := by sorry

/-- Power generation. -/
theorem Results.generator (hw : fundamental d w) (ha : fieldUnit d u) (hu : 1<u) :
    ∃ k : ℕ, 1≤k ∧ w^k=u := by sorry

/-- Nonfundamentality is equivalent to being a proper power. -/
theorem Results.proper_iff (ha : fieldUnit d u) (hu : 1<u) :
    ¬ fundamental d u ↔ ∃ w, fieldUnit d w ∧ 1<w ∧ ∃ k : ℕ, 2≤k ∧ w^k=u := by sorry

/-- Reduction to prime exponents. -/
theorem Results.prime_reduction (hn : 0<n) (he : ¬fundamental (sf (D n)) (U n)) :
    ∃ p : ℕ, p.Prime ∧ ∃ w, fieldUnit (sf (D n)) w ∧ 1<w ∧ w^p=U n := by sorry

/-- Every exceptional index has a square or a bounded odd prime exponent. -/
theorem Results.all_powers (hn : n ∈ exceptions X) :
    n ∈ powers 2 X ∨ ∃ p : ℕ, p.Prime ∧ Odd p ∧ n ∈ powers p X ∧ p≤Nat.log 2 (38*X^2) := by sorry

/-- Square traces for both signs of the norm. -/
theorem Results.square_trace (hn : 0<n)
    (h : ∃ w, fieldUnit (sf (D n)) w ∧ w^2=U n) :
    ∃ x : ℕ, x^2=2*A n+2 ∨ x^2+2=2*A n := by sorry

/-- Exact square criterion. -/
theorem Results.square_test (hn : 0<n) :
    (∃ w, fieldUnit (sf (D n)) w ∧ w^2=U n) ↔ IsSquare (q n) ∨ IsSquare (B n) := by sorry

/-- The other triangular number. -/
theorem Results.tri_shift (n : ℕ) : B n=q (3*n+1) := by sorry

/-- Both square families come from one Pell recurrence. -/
theorem Results.square_chain (hn : 0<n) :
    (∃ w, fieldUnit (sf (D n)) w ∧ w^2=U n) ↔
      ∃ i, (chain i).1=n ∨ (chain i).1=3*n+1 := by sorry

/-- Factor-five spacing in either square family. -/
theorem Results.square_spacing (hn : 0<n) (hlt : n<m)
    (h : IsSquare (q n) ∧ IsSquare (q m) ∨ IsSquare (B n) ∧ IsSquare (B m)) : 5*n<m := by sorry

/-- A finite lower bound on squares. -/
theorem Results.square_lower (X : ℕ) : Nat.log 6 (2*X+1) ≤ #(powers 2 X) := by sorry

/-- A finite upper bound on squares. -/
theorem Results.square_upper (X : ℕ) : #(powers 2 X) ≤ 2*(Nat.log 5 X+1) := by sorry

/-- Unconditional logarithmic lower bound. -/
theorem Results.exception_lower (X : ℕ) : Nat.log 6 (2*X+1) ≤ #(exceptions X) := by sorry

/-- Trace and height of an odd root. -/
theorem Results.odd_trace (hp : Odd p) (h : n ∈ powers p X) :
    ∃ x : ℕ, 3≤x ∧ curve p n x ∧ (x-1)^p<38*X^2 ∧ p≤Nat.log 2 (38*X^2) := by sorry

/-- Conversely every admissible odd trace gives a root in the correct field. -/
theorem Results.odd_iff (hp : Odd p) :
    n ∈ powers p X ↔ 1≤n ∧ n≤X ∧ ∃ x : ℕ, 3≤x ∧ curve p n x := by sorry

/-- Unconditional witnesses for both cubes. -/
theorem Results.cube_witness (h : n=2 ∨ n=8) : ∃ w, fieldUnit (sf (D n)) w ∧ w^3=U n := by sorry

/-- Exact cubes conditional on the integral-point list. -/
theorem Results.cubes (h : cubicList) :
    n ∈ powers 3 X ↔ n≤X ∧ (n=2 ∨ n=8) := by sorry

/-- A finite theorem without an integral-point hypothesis. -/
theorem Results.twenty_thousand :
    exceptions 20000 = {1,2,8,16,49,288,560,1681,9800,19040} := by sorry

/-- Odd exponents above the splitting point. -/
theorem Results.large_power (hx : X≤2^(L^3)) (hl : L≤p) (ho : Odd p) :
    #(powers p X) ≤ 2^(6+2*L^2) := by sorry

/-- Subexponential upper bound conditional on the stated point bound. -/
theorem Results.exception_upper (hc : pointBound C) (hL : 1≤L) (hx : X≤2^(L^3)) :
    #(exceptions X) ≤ 2^((C+15)*L^2) := by sorry

/-- A discriminant estimate in even fields. -/
theorem Results.even_field_bound (hd : Squarefree d) (he : Even d)
    (ha : unitPair d u v) (hu : 1<u) : (d:ℝ)<u^2 := by sorry

/-- Fundamentality on the minimal sector. -/
theorem Results.sector_fundamental (hn : 0<n) (h : part (D n)=2) :
    fundamental (sf (D n)) (U n) ↔ n≠1 := by sorry

/-- The excluded index in the squarefree sector has an explicit negative-norm square root. -/
theorem Results.first_index :
    part (D 1)=2 ∧ sf (D 1)=10 ∧ U 1=(3+Real.sqrt 10)^2 := by sorry

/-- Squarefree characterization. -/
theorem Results.sector_iff (hn : 0<n) : part (D n)=2 ↔ Squarefree (q n*B n) := by sorry

/-- The two-adic condition. -/
theorem Results.at_two (n : ℕ) : ¬16∣D n ↔ n%8=1 ∨ n%8=3 ∨ n%8=4 ∨ n%8=6 := by sorry

/-- The three-adic condition. -/
theorem Results.at_three (n : ℕ) : 9∣D n ↔ n%9=0 ∨ n%9=8 := by sorry

/-- Exactly four forbidden classes at every larger prime. -/
theorem Results.four_classes (hp : p.Prime) (hl : 5≤p) :
    let a := (p^2-1)/3
    {n ∈ range (p^2) | p^2∣D n} = ({0,a,2*a,3*a}:Finset ℕ) := by sorry

/-- Exact CRT count over one period. -/
theorem Results.count_product (hs : ∀ p ∈ S, large p) :
    hits (period S) (sift S) = 56 * ∏ p ∈ S, (p^2-4) := by sorry

/-- Explicit tail bound. -/
theorem Results.finite_truncation (X : ℕ) (hz : 3≤z) :
    let exactSet := (Icc 1 X).filter (fun n => part (D n)=2)
    let upper := (Icc 1 X).filter (passes z)
    #exactSet≤#upper ∧ #upper≤#exactSet+(8*X+4)/z := by sorry

/-- Comparison with all odd integers. -/
theorem Results.density_odd_lower : (7/30:ℝ) ≤ density := by sorry

/-- Convergence of the finite Euler products. -/
theorem Results.product_limit : Tendsto productTo atTop (𝓝 density) := by sorry

/-- Asymptotic proportion of indices in the minimal sector. -/
theorem Results.natural_density : Tendsto (fun X : ℕ => (sector X:ℝ)/X) atTop (𝓝 density) := by sorry

/-- Transfer of limits by a one-sided Abel inequality. -/
theorem Results.log_of_ordinary {f : ℕ → ℝ} {b : ℝ} (h : Tendsto (fun n : ℕ => total f n/n) atTop (𝓝 b)) :
    Tendsto (fun n : ℕ => logSum f n/Real.log n) atTop (𝓝 b) := by sorry

/-- The same positive density with logarithmic weighting. -/
theorem Results.logarithmic_density :
    Tendsto (fun n : ℕ => logSum (fun i => if part (D i)=2 then 1 else 0) n/Real.log n)
      atTop (𝓝 density) := by sorry

/-- Inverse map of the trace parametrization. -/
theorem Results.inverse_trace (hd : Squarefree d) (hu : fundamental d u) (hp : unitPair d u v)
    (hv : u*v=1) (hm : 9≤m) (hc : m%6=3) (he : 2*(u+v)+5=(m:ℝ)^2) :
    let n := (m-3)/6
    n ∈ regular ∧ U n=u ∧ sf (D n)=d := by sorry

/-- The trace family bijection. -/
theorem Results.field_bijection : Set.BijOn (fun n => sf (D n)) regular family := by sorry

/-- The Möbius sign of the field. -/
theorem Results.signed_identity (hn : 0<n) :
    liouville n * liouville (n+1) * liouville (3*n+1) * liouville (3*n+2) =
      moebius (sf (D n)) := by sorry

end
end SmallRoots
end
