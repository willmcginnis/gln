import ProjectNative238

/-!
Ours, on top of itzikgolo's `ProjectNative238` (GLN-238-Spectrum, Apache-2.0), which is imported unchanged.
For every `B : AbelianMotives.Base`, zones `Z'` of `B.L`, sites `S` over `Z'.D`, system `W` and `I : W.In S`,
some element of `W` has nonzero height. It is the case `q = 1/2`, `t = 1` of their `base_original`.
-/

open Height238 in
theorem ours_in_base_ne_zero (B : AbelianMotives.Base) {Z' : ShtukaTheory.ModelOverPrimes.Zones B.L}
    {S : ShtukaTheory.ModelOverPrimes.Sites Z'.D} {W : ShtukaTheory.HeightedPlaceSystem} (I : W.In S) :
    ∃ (Ω : Type) (X : W.L Ω), W.ht X ≠ 0 := by
  obtain ⟨Ω, _, _, X, _, h⟩ := Height238.base_original B I (q := 1 / 2) (t := 1) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨Ω, X, by rw [h]; simp⟩

#print axioms ours_in_base_ne_zero
