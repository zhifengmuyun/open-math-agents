import OMAStatements.S_oeis_a290653

-- Reduction oeis-a290653.R1 of A290653: Number of perfect dissections of equilateral triangles into n equilateral triangles with integer sides.
-- Credit: @zhifengmuyun
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a290653_R1

/-- Construct an actual perfect dissection of order 15. -/
def H1 : Prop := OMA.S_oeis_a290653.HasPerfectDissection 15

/-- Exclude every smaller nontrivial order in the exhaustive classification. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 14 → ¬ OMA.S_oeis_a290653.HasPerfectDissection n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a290653.main := by
  intro exists15 exclude
  refine ⟨⟨by decide, exists15⟩, ?_⟩
  intro n hn
  by_contra! small
  exact exclude n hn.1 (by omega) hn.2

end OMA.R_oeis_a290653_R1
