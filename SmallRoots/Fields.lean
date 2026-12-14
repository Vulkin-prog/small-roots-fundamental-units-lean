module

public import SmallRoots.Radicand
public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-! # The trace family with its Liouville sign -/
open ArithmeticFunction
namespace SmallRoots
@[expose] public section

/-- Positive indices at which the distinguished unit is fundamental. -/
def regular : Set ℕ := {n | 0<n ∧ fundamental (sf (D n)) (U n)}

/-- Radicands specified by the norm and trace of a fundamental unit. -/
def family : Set ℕ :=
  {d | 1<d ∧ Squarefree d ∧
    ∃ u v, fundamental d u ∧ unitPair d u v ∧ u*v=1 ∧
      ∃ m : ℕ, 9≤m ∧ m%6=3 ∧ 2*(u+v)+5=(m:ℝ)^2}

end
public section
variable {n m d : ℕ} {u v : ℝ}

theorem family_forward (h : n ∈ regular) : sf (D n) ∈ family := by
  obtain ⟨hn,hf⟩ := h
  refine ⟨field_large hn,free _,U n,2*A n-U n,hf,U_pair _,plus_minus _,
    6*n+3,by omega,by omega,?_⟩
  unfold A
  push_cast;ring

theorem fundamental_unique (hu : fundamental d u) (hv : fundamental d v) : u=v :=
  le_antisymm (hu.2.2 _ hv.1 hv.2.1) (hv.2.2 _ hu.1 hu.2.1)

theorem index_unique : Set.InjOn (fun n => sf (D n)) regular := by
  intro n hn m hm he
  obtain ⟨hn,hf⟩ := hn
  obtain ⟨hm,hg⟩ := hm
  change sf (D n) = sf (D m) at he
  rw [he] at hf
  have hh := fundamental_unique hf hg
  rcases lt_trichotomy n m with h|h|h
  · exact False.elim ((U_strict hn h).ne hh)
  · exact h
  exact False.elim ((U_strict hm h).ne hh.symm)

/-- Inverting the positive trace m recovers both the generating unit
and the original squarefree radicand. -/
theorem inverse_trace (hd : Squarefree d) (hu : fundamental d u) (hp : unitPair d u v)
    (hv : u*v=1) (hm : 9≤m) (hc : m%6=3) (he : 2*(u+v)+5=(m:ℝ)^2) :
    let n := (m-3)/6
    n ∈ regular ∧ U n=u ∧ sf (D n)=d := by
  let n := (m-3)/6
  have hn : 0<n := by unfold n;omega
  have hq : u+v=2*A n := by
    have hi : m=6*n+3 := by unfold n; omega
    rw [hi] at he
    unfold A
    push_cast at he ⊢
    nlinarith
  have hh := U_eq_trace hn hu.2.1 hv hq
  have ht : (A n:ℝ)^2=9*D n+1 := by exact_mod_cast coordinate n
  have h' : (u-v)^2=((6^2*D n:ℕ):ℝ) := by
    push_cast
    nlinarith [congrArg (fun z : ℝ => z^2) hq]
  have hs := difference_class hd hp.1 (by have := D_pos hn; positivity) h'
  rw [mul_square (by decide : 0<6) (D_pos hn)] at hs
  exact ⟨⟨hn,by change fundamental (sf (D n)) (U n);rw [hs,←hh];exact hu⟩,hh.symm,hs⟩

theorem field_bijection : Set.BijOn (fun n => sf (D n)) regular family := by
  refine ⟨fun _ h => family_forward h,index_unique,?_⟩
  rintro d ⟨_,hd,u,v,hu,hp,hv,m,hm,hc,he⟩
  obtain ⟨hn,_,hs⟩ := inverse_trace hd hu hp hv hm hc he
  exact ⟨_,hn,hs⟩

theorem lambda_kernel (hn : 0<n) : liouville n=moebius (sf n) := by
  have hq : liouville (part n)^2=1 := by
    rw [liouville_apply (part_pos hn).ne',←pow_mul,mul_comm,pow_mul]
    norm_num
  have hh := congrArg liouville (split n)
  rw [liouville_apply_mul,sq (part n),liouville_apply_mul,←sq,hq,one_mul] at hh
  rw [← hh,liouville_apply (positive n).ne',moebius_apply_of_squarefree (free n)]

theorem signed_identity (hn : 0<n) :
    liouville n * liouville (n+1) * liouville (3*n+1) * liouville (3*n+2) =
      moebius (sf (D n)) := by
  rw [← lambda_kernel (D_pos hn)]
  simp only [D,liouville_apply_mul,mul_assoc]

end
end SmallRoots
