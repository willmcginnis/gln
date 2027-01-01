import GaussianModel.AllRanks.ShtukaField.Legs

/-!
Notes file of this folder (ShtukaNotes), added 2027-01-01. Compiled at gln 9924a353 (Lean 4.34.1); the axiom
reports list only `propext`, `Classical.choice`, `Quot.sound`. Posted in upstream issue 288.
-/

noncomputable section
namespace LegHeightNoGo
open Grand GaussianFoundations GaussianFoundations.Galois Maass Filter Topology 𝔸 Far Matrix

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n]

theorem exists_linearGL_log_absDet (u : ℝ) : ∃ g ∈ linearGL n, (absDet g).log = u := by
  refine ⟨joinGL (GeneralLinearGroup.scalar (Fin n) (.mk0 _ (Real.exp_ne_zero (u / n)))) 1,
    joinGL_mem_linearGL.2 ⟨scalar_mem_linearIn _, one_mem _⟩, ?_⟩
  rw [absDet_joinGL _ (one_mem _)]
  simp [← Real.exp_nat_mul, mul_div_cancel₀, NeZero.ne]

variable (L n) in
/-- Some bundle in the leg field has positive height. -/
theorem exists_leg_bundle_pos : ∃ Z : L.Sub Unit, legField L n Z ∧ Bdl Z ∧ 0 < ht Z := by
  obtain ⟨s, t, ne⟩ := (thetaCode L).exists_ne
  have mem : legField L n ((thetaCode L).A s) := intField_le_legField L n (Integers.fieldOf_self (thetaCode L).A s)
  have bdl : Bdl ((thetaCode L).A s) := by obtain ⟨C, h⟩ := (thetaCode L).ht_le; exact (h s).1
  refine ⟨_, mem, bdl, lt_of_le_of_ne (ht_nonneg bdl) fun e => ne ?_⟩
  have fixed : ∀ ξ, frob L ξ ((thetaCode L).A s) = (thetaCode L).A s := fun ξ =>
    (closedFlow L).neutral ξ ⟨bdl, e.symm⟩
  have := fixed (t - s)
  rw [(closedFlow L).theta, add_sub_cancel] at this
  exact this.symm

/-- No real function on `Sht` restricts to the height along the second leg and is invariant under
the action of `linearGL n`. -/
theorem no_act_invariant_leg₂
    (H : (Sht (matrices L) n).Sub Unit → ℝ)
    (leg : ∀ Z : L.Sub Unit, legField L n Z → Bdl Z → H (Sht.leg₂ L n Z) = ht Z)
    (inv : ∀ g ∈ linearGL n, ∀ X, H (Sht.act _ g X) = H X) : False := by
  obtain ⟨Z, mem, bdl, pos⟩ := exists_leg_bundle_pos L n
  obtain ⟨g, m, e⟩ := exists_linearGL_log_absDet (n := n) 1
  have fr := bdl_frob_and_ht_frob_eq (legField_le_closure L n mem) bdl (absDet g).log
  have h := inv g m (Sht.leg₂ L n Z)
  rw [Sht.act_leg₂ mem m, leg _ (legField_frob mem _) fr.1, leg _ mem bdl, fr.2, e] at h
  have : Real.exp 1 > 1 := by simp
  nlinarith

/-- The same along the first leg, with the flow of `Sht` in place of the action. -/
theorem no_flow_invariant_leg₁
    (H : (Sht (matrices L) n).Sub Unit → ℝ)
    (leg : ∀ Z : L.Sub Unit, legField L n Z → Bdl Z → H (Sht.leg₁ L n Z) = ht Z)
    (inv : ∀ ξ X, H (Sht.flow _ n ξ X) = H X) : False := by
  obtain ⟨Z, mem, bdl, pos⟩ := exists_leg_bundle_pos L n
  have fr := bdl_frob_and_ht_frob_eq (legField_le_closure L n mem) bdl 1
  have h := inv 1 (Sht.leg₁ L n Z)
  rw [Sht.flow_leg₁ mem, leg _ (legField_frob mem _) fr.1, leg _ mem bdl, fr.2] at h
  have : Real.exp 1 > 1 := by simp
  nlinarith

/-- Corollary for a `World` structure on `Sht`. -/
theorem no_world_act_invariant_leg₂ (w : World (Sht (matrices L) n))
    (leg : ∀ Z : L.Sub Unit, legField L n Z → Bdl Z → w.ht (Sht.leg₂ L n Z) = ht Z)
    (inv : ∀ g ∈ linearGL n, ∀ X : (Sht (matrices L) n).Sub Unit, w.ht (Sht.act _ g X) = w.ht X) : False :=
  no_act_invariant_leg₂ (fun X => w.ht X) leg inv

end LegHeightNoGo

#print axioms LegHeightNoGo.exists_leg_bundle_pos
#print axioms LegHeightNoGo.no_act_invariant_leg₂
#print axioms LegHeightNoGo.no_flow_invariant_leg₁
#print axioms LegHeightNoGo.no_world_act_invariant_leg₂
