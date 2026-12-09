import Mathlib.Combinatorics.Matroid.Map
import Mathlib.Combinatorics.Matroid.Minor.Order

open Set Matroid

universe u v

/-- A native minor on X whose relabeling to Fin 4 has exactly the independent sets of U₂,₄. -/
def LaoTransversalUniformMinor.HasUniform24MinorOn {L : Type u}
    (M : Matroid L) (X : Set L) : Prop :=
  ∃ N : Matroid L, N ≤m M ∧ N.E = X ∧
    ∃ e : N.E ≃ (univ : Set (Fin 4)),
      ∀ I : Set (Fin 4), (N.mapSetEquiv e).Indep I ↔ I.ncard ≤ 2

/-- One full right neighborhood supports a matching onto it for every pair in X. -/
def LaoTransversalUniformMinor.NeighborhoodCertificate {L : Type u} {R : Type v}
    (A : L → R → Prop) (X : Set L) : Prop :=
  ∃ C : Set L, Disjoint C X ∧
    let B : Set R := {r | ∃ x ∈ C ∪ X, A x r}
    B.ncard = C.ncard + 2 ∧
      ∀ P : Set L, P ⊆ X → P.ncard = 2 →
        ∃ f : (C ∪ P : Set L) → B, Function.Bijective f ∧
          ∀ x : (C ∪ P : Set L), A x (f x)

/-- Lao, Question 7.0.2, with the graph criterion given by full neighborhoods and pair matchings. -/
def wishpool_target_prop : Prop :=
  ∀ (L : Type u) (R : Type v) [Finite L] [Finite R]
      (A : L → R → Prop) (M : Matroid L),
    M.E = univ →
    (∀ I : Set L, M.Indep I ↔
      ∃ f : I → R, Function.Injective f ∧ ∀ x : I, A x (f x)) →
    ((∃ X : Set L, X.ncard = 4 ∧ LaoTransversalUniformMinor.HasUniform24MinorOn M X) ↔
      ∃ X : Set L, X.ncard = 4 ∧ LaoTransversalUniformMinor.NeighborhoodCertificate A X)
