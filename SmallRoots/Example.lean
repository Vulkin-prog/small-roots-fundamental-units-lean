module

public import SmallRoots.Slopes

/-! # A strict gain from the rational denominator -/
namespace SmallRoots
public section

/-- At modulus five the root gives slope 51. The minimum uses a square of denominator two. -/
theorem five : firstRoot 5=4 ∧ K 5=7 := by
  constructor
  · have hf : 4∈roots 5 := ⟨by decide,by decide⟩
    refine le_antisymm (Nat.sInf_le hf) ?_
    have hr := (root_minimum (n:=5) (by decide)).1
    generalize firstRoot 5=u at *
    rcases hr with ⟨hu,he⟩
    by_contra! h
    interval_cases u <;> revert he <;> decide
  have hf : 7∈slopes 5 := ⟨by decide,by decide,3/2,by norm_num⟩
  refine le_antisymm (Nat.sInf_le hf) ?_
  have hr := (slope_minimum (n:=5) (by decide)).1
  generalize K 5=k at *
  obtain ⟨hk,he,hs⟩ := hr
  have hq : IsSquare (k*5+1) := by
    rw [← Rat.isSquare_natCast_iff]
    convert hs.mul (IsSquare.sq (4:ℚ)) using 1
    push_cast
    ring
  obtain ⟨t,ht⟩ := hq
  by_contra! h
  have : t≤5 := by nlinarith
  interval_cases t <;> omega

end
end SmallRoots
