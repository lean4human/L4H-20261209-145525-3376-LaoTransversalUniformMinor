-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Combinatorics.Matroids.LaoTransversalUniformMinor

open Set Matroid

private theorem lao_uniform24_relabel_iff {L : Type*} (N : Matroid L) :
    (∃ e : N.E ≃ (univ : Set (Fin 4)),
      ∀ I : Set (Fin 4), (N.mapSetEquiv e).Indep I ↔ I.ncard ≤ 2) ↔
    (∃ e : N.E ≃ (univ : Set (Fin 4)), N.mapSetEquiv e = D5.S3.Combinatorics.Matroids.LaoTransversalUniformMinor.uniform24) := by
  constructor
  · rintro ⟨e, hIndep⟩
    exact ⟨e, Matroid.ext_indep rfl (fun {I} _ ↦ hIndep I)⟩
  · rintro ⟨e, he⟩
    refine ⟨e, fun I ↦ ?_⟩
    simpa only [he] using
      (Iff.rfl : D5.S3.Combinatorics.Matroids.LaoTransversalUniformMinor.uniform24.Indep I ↔ I.ncard ≤ 2)

theorem wishpool_solution : wishpool_target_prop := by
  intro L R leftFinite rightFinite A M hGround hIndep
  have hM : M = D5.S3.Combinatorics.Matroids.LaoTransversalUniformMinor.transversal A :=
    Matroid.ext_indep (hGround.trans (D5.S3.Combinatorics.Matroids.LaoTransversalUniformMinor.transversal_ground (A := A)).symm)
      (fun {I} _ ↦ (hIndep I).trans
        (D5.S3.Combinatorics.Matroids.LaoTransversalUniformMinor.transversal_indep_iff (A := A) I (Set.toFinite I)).symm)
  subst M
  have fixedGround (X : Set L) (hX : X.ncard = 4) :
      LaoTransversalUniformMinor.HasUniform24MinorOn (D5.S3.Combinatorics.Matroids.LaoTransversalUniformMinor.transversal A) X ↔
        LaoTransversalUniformMinor.NeighborhoodCertificate A X := by
    simpa only [LaoTransversalUniformMinor.HasUniform24MinorOn,
      LaoTransversalUniformMinor.NeighborhoodCertificate, ← lao_uniform24_relabel_iff,
      D5.S3.Combinatorics.Matroids.LaoTransversalUniformMinor.neighborhood] using
      D5.S3.Combinatorics.Matroids.LaoTransversalUniformMinor.has_uniform24_minor_iff A X hX
  constructor
  · rintro ⟨X, hX, hMinor⟩
    exact ⟨X, hX, (fixedGround X hX).mp hMinor⟩
  · rintro ⟨X, hX, hCertificate⟩
    exact ⟨X, hX, (fixedGround X hX).mpr hCertificate⟩
