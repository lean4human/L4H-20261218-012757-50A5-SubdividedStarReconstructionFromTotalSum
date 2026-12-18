import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-- The printed total-sum reading of Dailly and Lehtilä, §6, p. 28. -/
def wishpool_target_prop : Prop :=
  -- The center is `none`. Each arm is indexed by distance from the center minus one.
  let Vertex (lengths : Fin 3 → ℕ) := Option (Σ arm : Fin 3, Fin (lengths arm))
  let spider (lengths : Fin 3 → ℕ) : SimpleGraph (Vertex lengths) :=
    { Adj := fun u v => match u, v with
        | none, none => False
        | none, some q => q.2.val = 0
        | some p, none => p.2.val = 0
        | some p, some q => p.1 = q.1 ∧
            (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)
      symm := by
        constructor
        intro u v h
        cases u <;> cases v
        · exact h
        · exact h
        · exact h
        · exact ⟨h.1.symm, h.2.symm⟩
      loopless := by
        constructor
        intro u h
        obtain _ | ⟨a, j⟩ := u
        · exact h
        · change a = a ∧ (j.val + 1 = j.val ∨ j.val + 1 = j.val) at h
          omega }
  -- Sum one symbol coordinate over connected induced sets of all sizes.
  let totalComposition {V Symbol : Type} [Fintype V]
      (G : SimpleGraph V) (label : V → Symbol) (symbol : Symbol) : ℕ := by
    classical
    exact ∑ U ∈ Finset.univ.filter
      (fun U : Finset V => (G.induce (U : Set V)).Connected),
      ∑ v ∈ U, if label v = symbol then 1 else 0
  let lengths (k ell : ℕ) : Fin 3 → ℕ := ![1, k, ell]
  ∃ k : ℕ, 1 < k ∧ ∀ bound : ℕ, ∃ ell : ℕ, bound < ell ∧
    ∀ q : ℕ, 2 ≤ q → ∀ label₁ label₂ : Vertex (lengths k ell) → Fin q,
      totalComposition (spider (lengths k ell)) label₁ =
        totalComposition (spider (lengths k ell)) label₂ →
      ∃ e : SimpleGraph.Iso (spider (lengths k ell)) (spider (lengths k ell)),
        ∀ v, label₁ v = label₂ (e v)
