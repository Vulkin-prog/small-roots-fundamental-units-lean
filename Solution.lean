module

public import SmallRoots

/-! # Proofs of the advertised statements -/

open Finset Filter ArithmeticFunction
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace SmallRoots
@[expose] public section
variable {X L C d n m k p z : ℕ} {u v w : ℝ} {S : Finset ℕ}

/-- Squarefree decomposition. -/
theorem Results.split (n : ℕ) : part n ^ 2 * sf n = n :=
  SmallRoots.split n

/-- A universal integer witness. -/
theorem Results.universal (n : ℕ) : (3*n^2+7*n+5)*n+1 = (3*n+1)*(n+1)^2 :=
  SmallRoots.universal n

/-- Full rational-square criterion. -/
theorem Results.slope_iff (hn : 0<n) :
    k ∈ slopes n ↔ 1≤k ∧ ∃ u : ℕ, 0<u ∧ u≠part (3*n+1) ∧ k*n+1=u^2*sf (3*n+1) :=
  SmallRoots.slope_iff hn

/-- The factorisation keeps the square part of the denominator. -/
theorem Results.denominator_constraint (hn : 0<n) (hk : k ∈ slopes n) :
    let t := part (3*n+1)
    let s := sf (3*n+1)
    n.Coprime t ∧ ∃ u : ℕ, 0<u ∧ u≠t ∧ k*n+1=u^2*s ∧
      u^2 ≡ t^2 [MOD n] ∧ (n:ℤ) ∣ ((u:ℤ)-t)*(u+t) :=
  SmallRoots.denominator_constraint hn hk

/-- A root other than one always exists in this range. -/
theorem Results.root_minimum (hn : 0<n) : firstRoot n ∈ roots n ∧ firstRoot n≤n+1 :=
  SmallRoots.root_minimum hn

/-- An explicit upper bound via integer squares. -/
theorem Results.integer_witness {u : ℕ} (hn : 0<n) (h : u ∈ roots n) :
    ∃ k ∈ slopes n, k=3*u^2+(u^2-1)/n ∧ 3<k ∧ k≤4*u^2 :=
  SmallRoots.integer_witness hn h

/-- Both upper bounds on the true minimum. -/
theorem Results.slope_minimum (hn : 0<n) :
    K n ∈ slopes n ∧ K n ≤ 3*(firstRoot n)^2+((firstRoot n)^2-1)/n ∧
    K n ≤ 4*(firstRoot n)^2 :=
  SmallRoots.slope_minimum hn

/-- Exact change of variable for the shifted congruence. -/
theorem Results.shifted_minimum (hn : 0<n) : shifted n+2=firstRoot n :=
  SmallRoots.shifted_minimum hn

/-- At modulus five the root gives slope 51. The minimum uses a square of denominator two. -/
theorem Results.five : firstRoot 5=4 ∧ K 5=7 :=
  SmallRoots.five

/-- Uniform denominator and two-adic tail without the square-root term. -/
theorem Results.discard (X A J : ℕ) (ha : 0<A) :
    #{n ∈ Ioc X (2*X) | A<part (3*n+1) ∨ 2^(J+1)∣n} ≤
      (6*X+1)/A + 2*X/2^(J+1) :=
  SmallRoots.discard X A J ha

/-- The frequency matrix is multiplicative in the modulus. -/
theorem Results.gram_crt {d m : ℕ} [NeZero d] [NeZero m] (hc : d.Coprime m) (h l : ℤ) :
    gram (d*m) h l = gram d h l * gram m h l :=
  SmallRoots.gram_crt hc h l

/-- Universal bound for every factor. -/
theorem Results.gram_le {d : ℕ} [NeZero d] (h l : ℤ) : gram d h l ≤ 1 :=
  SmallRoots.gram_le h l

/-- Diagonal probability for an odd prime power. -/
theorem Results.gram_diagonal {d : ℕ} [NeZero d] [IsLocalRing (ZMod d)] {h : ℤ} (ht : IsUnit (2:ZMod d)) (hh : (h:ZMod d)≠0) :
    gram d h h=1/2 :=
  SmallRoots.gram_diagonal ht hh

/-- Off-diagonal probability for an odd prime power. -/
theorem Results.gram_off {d : ℕ} [NeZero d] [IsLocalRing (ZMod d)] {h l : ℤ} (ht : IsUnit (2:ZMod d)) (hh : (h:ZMod d)≠0)
    (hl : (l:ZMod d)≠0) (hd : (h:ZMod d)≠l) : gram d h l=1/4 :=
  SmallRoots.gram_off ht hh hl hd

/-- The full Gram matrix, with unrestricted integer frequencies and arbitrary positive modulus. -/
theorem Results.moment_identity (d : ℕ) [NeZero d] (h l : ℤ) :
    (∑ a : ZMod d, rootSum (a*(h:ZMod d)) * conj (rootSum (a*(l:ZMod d)))) / (d:ℂ) = gram d h l :=
  SmallRoots.moment_identity d h l

/-- Genuine real quadratic field. -/
theorem Results.field_large (hn : 0<n) : 1<sf (D n) :=
  SmallRoots.field_large hn

/-- Even square factor. -/
theorem Results.even_part (hn : 0 < n) : 2 ∣ part (D n) :=
  SmallRoots.even_part hn

/-- Norm identity in integer coordinates. -/
theorem Results.coordinate (n : ℕ) : A n ^2 = 9*D n+1 :=
  SmallRoots.coordinate n

/-- Integrality in the full order. -/
theorem Results.U_pair (n : ℕ) : unitPair (sf (D n)) (U n) (2*A n-U n) :=
  SmallRoots.U_pair n

/-- Norm one for the distinguished unit. -/
theorem Results.plus_minus (n : ℕ) : U n * (2*A n-U n)=1 :=
  SmallRoots.plus_minus n

/-- Elementary unit bounds. -/
theorem Results.U_bounds (hn : 0<n) : 2*A n-1<U n ∧ U n < 2*(A n:ℝ) :=
  SmallRoots.U_bounds hn

/-- Multiplicative spacing of repeated fields. -/
theorem Results.quartic_gap (hn : 0<n) (hlt : n<m) (hs : sf (D n)=sf (D m)) :
    6*n < m :=
  SmallRoots.quartic_gap hn hlt hs

/-- The trace is an integer. -/
theorem Results.integral_trace (hu : unitPair d u v) : ∃ x : ℤ, u+v=x :=
  SmallRoots.integral_trace hu

/-- A gap that includes units of norm minus one. -/
theorem Results.unit_gap (ha : fieldUnit d u) (hu : 1<u) : 3/2<u :=
  SmallRoots.unit_gap ha hu

/-- Existence of a least unit if there is any unit above one. -/
theorem Results.least_unit (ha : fieldUnit d u) (hu : 1<u) : ∃ w, fundamental d w :=
  SmallRoots.least_unit ha hu

/-- Power generation. -/
theorem Results.generator (hw : fundamental d w) (ha : fieldUnit d u) (hu : 1<u) :
    ∃ k : ℕ, 1≤k ∧ w^k=u :=
  SmallRoots.generator hw ha hu

/-- Nonfundamentality is equivalent to being a proper power. -/
theorem Results.proper_iff (ha : fieldUnit d u) (hu : 1<u) :
    ¬ fundamental d u ↔ ∃ w, fieldUnit d w ∧ 1<w ∧ ∃ k : ℕ, 2≤k ∧ w^k=u :=
  SmallRoots.proper_iff ha hu

/-- Reduction to prime exponents. -/
theorem Results.prime_reduction (hn : 0<n) (he : ¬fundamental (sf (D n)) (U n)) :
    ∃ p : ℕ, p.Prime ∧ ∃ w, fieldUnit (sf (D n)) w ∧ 1<w ∧ w^p=U n :=
  SmallRoots.prime_reduction hn he

/-- Every exceptional index has a square or a bounded odd prime exponent. -/
theorem Results.all_powers (hn : n ∈ exceptions X) :
    n ∈ powers 2 X ∨ ∃ p : ℕ, p.Prime ∧ Odd p ∧ n ∈ powers p X ∧ p≤Nat.log 2 (38*X^2) :=
  SmallRoots.all_powers hn

/-- Square traces for both signs of the norm. -/
theorem Results.square_trace (hn : 0<n)
    (h : ∃ w, fieldUnit (sf (D n)) w ∧ w^2=U n) :
    ∃ x : ℕ, x^2=2*A n+2 ∨ x^2+2=2*A n :=
  SmallRoots.square_trace hn h

/-- Exact square criterion. -/
theorem Results.square_test (hn : 0<n) :
    (∃ w, fieldUnit (sf (D n)) w ∧ w^2=U n) ↔ IsSquare (q n) ∨ IsSquare (B n) :=
  SmallRoots.square_test hn

/-- The other triangular number. -/
theorem Results.tri_shift (n : ℕ) : B n=q (3*n+1) :=
  SmallRoots.tri_shift n

/-- Both square families come from one Pell recurrence. -/
theorem Results.square_chain (hn : 0<n) :
    (∃ w, fieldUnit (sf (D n)) w ∧ w^2=U n) ↔
      ∃ i, (chain i).1=n ∨ (chain i).1=3*n+1 :=
  SmallRoots.square_chain hn

/-- Factor-five spacing in either square family. -/
theorem Results.square_spacing (hn : 0<n) (hlt : n<m)
    (h : IsSquare (q n) ∧ IsSquare (q m) ∨ IsSquare (B n) ∧ IsSquare (B m)) : 5*n<m :=
  SmallRoots.square_spacing hn hlt h

/-- A finite lower bound on squares. -/
theorem Results.square_lower (X : ℕ) : Nat.log 6 (2*X+1) ≤ #(powers 2 X) :=
  SmallRoots.square_lower X

/-- A finite upper bound on squares. -/
theorem Results.square_upper (X : ℕ) : #(powers 2 X) ≤ 2*(Nat.log 5 X+1) :=
  SmallRoots.square_upper X

/-- Unconditional logarithmic lower bound. -/
theorem Results.exception_lower (X : ℕ) : Nat.log 6 (2*X+1) ≤ #(exceptions X) :=
  SmallRoots.exception_lower X

/-- Trace and height of an odd root. -/
theorem Results.odd_trace (hp : Odd p) (h : n ∈ powers p X) :
    ∃ x : ℕ, 3≤x ∧ curve p n x ∧ (x-1)^p<38*X^2 ∧ p≤Nat.log 2 (38*X^2) :=
  SmallRoots.odd_trace hp h

/-- Conversely every admissible odd trace gives a root in the correct field. -/
theorem Results.odd_iff (hp : Odd p) :
    n ∈ powers p X ↔ 1≤n ∧ n≤X ∧ ∃ x : ℕ, 3≤x ∧ curve p n x :=
  SmallRoots.odd_iff hp

/-- Unconditional witnesses for both cubes. -/
theorem Results.cube_witness (h : n=2 ∨ n=8) : ∃ w, fieldUnit (sf (D n)) w ∧ w^3=U n :=
  SmallRoots.cube_witness h

/-- Exact cubes conditional on the integral-point list. -/
theorem Results.cubes (h : cubicList) :
    n ∈ powers 3 X ↔ n≤X ∧ (n=2 ∨ n=8) :=
  SmallRoots.cubes h

/-- A finite theorem without an integral-point hypothesis. -/
theorem Results.twenty_thousand :
    exceptions 20000 = {1,2,8,16,49,288,560,1681,9800,19040} :=
  SmallRoots.twenty_thousand

/-- Odd exponents above the splitting point. -/
theorem Results.large_power (hx : X≤2^(L^3)) (hl : L≤p) (ho : Odd p) :
    #(powers p X) ≤ 2^(6+2*L^2) :=
  SmallRoots.large_power hx hl ho

/-- Subexponential upper bound conditional on the stated point bound. -/
theorem Results.exception_upper (hc : pointBound C) (hL : 1≤L) (hx : X≤2^(L^3)) :
    #(exceptions X) ≤ 2^((C+15)*L^2) :=
  SmallRoots.exception_upper hc hL hx

/-- A discriminant estimate in even fields. -/
theorem Results.even_field_bound (hd : Squarefree d) (he : Even d)
    (ha : unitPair d u v) (hu : 1<u) : (d:ℝ)<u^2 :=
  SmallRoots.even_field_bound hd he ha hu

/-- Fundamentality on the minimal sector. -/
theorem Results.sector_fundamental (hn : 0<n) (h : part (D n)=2) :
    fundamental (sf (D n)) (U n) ↔ n≠1 :=
  SmallRoots.sector_fundamental hn h

/-- The excluded index in the squarefree sector has an explicit negative-norm square root. -/
theorem Results.first_index :
    part (D 1)=2 ∧ sf (D 1)=10 ∧ U 1=(3+Real.sqrt 10)^2 :=
  SmallRoots.first_index

/-- Squarefree characterization. -/
theorem Results.sector_iff (hn : 0<n) : part (D n)=2 ↔ Squarefree (q n*B n) :=
  SmallRoots.sector_iff hn

/-- The two-adic condition. -/
theorem Results.at_two (n : ℕ) : ¬16∣D n ↔ n%8=1 ∨ n%8=3 ∨ n%8=4 ∨ n%8=6 :=
  SmallRoots.at_two n

/-- The three-adic condition. -/
theorem Results.at_three (n : ℕ) : 9∣D n ↔ n%9=0 ∨ n%9=8 :=
  SmallRoots.at_three n

/-- Exactly four forbidden classes at every larger prime. -/
theorem Results.four_classes (hp : p.Prime) (hl : 5≤p) :
    let a := (p^2-1)/3
    {n ∈ range (p^2) | p^2∣D n} = ({0,a,2*a,3*a}:Finset ℕ) :=
  SmallRoots.four_classes hp hl

/-- Exact CRT count over one period. -/
theorem Results.count_product (hs : ∀ p ∈ S, large p) :
    hits (period S) (sift S) = 56 * ∏ p ∈ S, (p^2-4) :=
  SmallRoots.count_product hs

/-- Explicit tail bound. -/
theorem Results.finite_truncation (X : ℕ) (hz : 3≤z) :
    let exactSet := (Icc 1 X).filter (fun n => part (D n)=2)
    let upper := (Icc 1 X).filter (passes z)
    #exactSet≤#upper ∧ #upper≤#exactSet+(8*X+4)/z :=
  SmallRoots.finite_truncation X hz

/-- Comparison with all odd integers. -/
theorem Results.density_odd_lower : (7/30:ℝ) ≤ density :=
  SmallRoots.density_odd_lower

/-- Convergence of the finite Euler products. -/
theorem Results.product_limit : Tendsto productTo atTop (𝓝 density) :=
  SmallRoots.product_limit

/-- Asymptotic proportion of indices in the minimal sector. -/
theorem Results.natural_density : Tendsto (fun X : ℕ => (sector X:ℝ)/X) atTop (𝓝 density) :=
  SmallRoots.natural_density

/-- Transfer of limits by a one-sided Abel inequality. -/
theorem Results.log_of_ordinary {f : ℕ → ℝ} {b : ℝ} (h : Tendsto (fun n : ℕ => total f n/n) atTop (𝓝 b)) :
    Tendsto (fun n : ℕ => logSum f n/Real.log n) atTop (𝓝 b) :=
  SmallRoots.log_of_ordinary h

/-- The same positive density with logarithmic weighting. -/
theorem Results.logarithmic_density :
    Tendsto (fun n : ℕ => logSum (fun i => if part (D i)=2 then 1 else 0) n/Real.log n)
      atTop (𝓝 density) :=
  SmallRoots.logarithmic_density

/-- Inverse map of the trace parametrization. -/
theorem Results.inverse_trace (hd : Squarefree d) (hu : fundamental d u) (hp : unitPair d u v)
    (hv : u*v=1) (hm : 9≤m) (hc : m%6=3) (he : 2*(u+v)+5=(m:ℝ)^2) :
    let n := (m-3)/6
    n ∈ regular ∧ U n=u ∧ sf (D n)=d :=
  SmallRoots.inverse_trace hd hu hp hv hm hc he

/-- The trace family bijection. -/
theorem Results.field_bijection : Set.BijOn (fun n => sf (D n)) regular family :=
  SmallRoots.field_bijection

/-- The Möbius sign of the field. -/
theorem Results.signed_identity (hn : 0<n) :
    liouville n * liouville (n+1) * liouville (3*n+1) * liouville (3*n+2) =
      moebius (sf (D n)) :=
  SmallRoots.signed_identity hn

end
end SmallRoots
end
