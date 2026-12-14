module

public import SmallRoots.Algebra

/-! # Discreteness and proper powers in the full group -/
open scoped Classical
namespace SmallRoots
public section
variable {d n : ℕ} {u v w : ℝ}

theorem conjugate_bounds (ha : unitPair d u v) (hu : 1<u) : -1<v ∧ v<1 := by
  rcases ha.2.2.2 with h|h <;> constructor <;> nlinarith

theorem trace_pos (ha : unitPair d u v) (hu : 1<u) : ∃ x : ℕ, 1≤x ∧ u+v=x := by
  obtain ⟨x,hx⟩ := integral_trace ha
  have hh := (conjugate_bounds ha hu).1
  have hp : (0:ℝ)<x := by linarith
  have h : (0:ℤ)<x := by exact_mod_cast hp
  exact ⟨x.toNat,by omega,by rw [hx];exact_mod_cast (Int.toNat_of_nonneg h.le).symm⟩

theorem positive_norm_trace (ha : unitPair d u v) (hu : 1<u) (hn : u*v=1) :
    ∃ x : ℕ, 3≤x ∧ u+v=x := by
  obtain ⟨x,_,hx⟩ := trace_pos ha hu
  have hl : 2<u+v := by nlinarith [sq_pos_of_pos (sub_pos.mpr hu)]
  have he : 2<x := by exact_mod_cast (show (2:ℝ)<x by linarith)
  exact ⟨x,he,hx⟩

theorem unit_gap (ha : fieldUnit d u) (hu : 1<u) : 3/2<u := by
  obtain ⟨v,hv⟩ := ha
  rcases hv.2.2.2 with h|h
  · obtain ⟨x,hx,he⟩ := positive_norm_trace hv hu h
    linarith [(conjugate_bounds hv hu).2,show (3:ℝ)≤x by exact_mod_cast hx]
  obtain ⟨x,hx,he⟩ := trace_pos hv hu
  have hh : 1≤u+v := by exact_mod_cast (show (1:ℝ)≤u+v by rw [he];exact_mod_cast hx)
  by_contra! h'
  nlinarith

theorem unit_pow (hu : fieldUnit d u) (n : ℕ) : fieldUnit d (u^n) := by
  obtain ⟨v,hv⟩ := hu
  exact ⟨_,pair_pow hv _⟩

/-- An elementary discreteness argument supplies a fundamental generator
as soon as the field has one unit greater than one. -/
theorem least_unit (ha : fieldUnit d u) (hu : 1<u) : ∃ w, fundamental d w := by
  let P (n : ℕ) := ∃ w, fieldUnit d w ∧ 1<w ∧ w ≤ (3/2:ℝ)^n
  obtain ⟨n,_,hn⟩ := exists_nat_pow_near hu.le (by norm_num : (1:ℝ)<3/2)
  have he : ∃ n, P n := ⟨n+1,u,ha,hu,hn.le⟩
  obtain ⟨w,hw,hw',hw''⟩ := Nat.find_spec he
  refine ⟨w,hw,hw',?_⟩
  intro z hz hz'
  by_contra! h
  have hzp : 0<z := by linarith
  have hq := (lt_div_iff₀ hzp).mp (unit_gap (unit_div hw hz) ((one_lt_div hzp).mpr h))
  have hm : 0<Nat.find he := Nat.pos_of_ne_zero (fun e => by rw [e,pow_zero] at hw'';linarith)
  have hs : P (Nat.find he-1) := by
    refine ⟨z,hz,hz',?_⟩
    rw [show (3/2:ℝ)^Nat.find he=(3/2:ℝ)^(Nat.find he-1)*(3/2) by
      rw [← pow_succ,Nat.sub_add_cancel hm]] at hw''
    linarith
  exact Nat.find_min he (Nat.sub_lt hm (by decide)) hs

theorem generator (hw : fundamental d w) (ha : fieldUnit d u) (hu : 1<u) :
    ∃ k : ℕ, 1≤k ∧ w^k=u := by
  obtain ⟨n,hn,hs⟩ := exists_nat_pow_near hu.le hw.2.1
  have he : w^n=u := by
    rcases hn.eq_or_lt with h|h
    · exact h
    have hp : 0<w^n := pow_pos (by linarith [hw.2.1]) _
    have hb := hw.2.2 _ (unit_div ha (unit_pow hw.1 n)) ((one_lt_div hp).mpr h)
    rw [pow_succ,mul_comm] at hs
    exact False.elim ((not_le.mpr hs) ((le_div_iff₀ hp).mp hb))
  exact ⟨n,Nat.pos_of_ne_zero (fun e => by rw [e,pow_zero] at he;linarith),he⟩

theorem proper_iff (ha : fieldUnit d u) (hu : 1<u) :
    ¬ fundamental d u ↔ ∃ w, fieldUnit d w ∧ 1<w ∧ ∃ k : ℕ, 2≤k ∧ w^k=u := by
  constructor
  · intro hn
    obtain ⟨w,hw⟩ := least_unit ha hu
    obtain ⟨k,hk,he⟩ := generator hw ha hu
    refine ⟨w,hw.1,hw.2.1,k,?_,he⟩
    by_contra! hk'
    rw [show k=1 by omega,pow_one] at he
    exact hn (he ▸ hw)
  rintro ⟨w,hw,hw',k,hk,rfl⟩ hf
  have h := pow_lt_pow_right₀ hw' (by omega : 1<k)
  rw [pow_one] at h
  exact (not_le.mpr h) (hf.2.2 w hw hw')

end
end SmallRoots
