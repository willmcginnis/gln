-- Ours, on top of `OtherSide277.lean` of itzikgolo's GLN-277-Research archive (Apache-2.0, carried in `../itzikgolo-GLN-277-Research/`). Not from that archive. Added 2027-01-01; compiled at gln 9924a353.
import OtherSide277
noncomputable section
namespace OneSidedProductNotes
open FormsAsCovers.Blur.Dense Grand Grand.Count GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Real
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
variable (L : Lin) [World L] [Arith L] (n : ℕ) [HasField n] [NeZero n]

/-- Both one-sided flows together: an action of ℝ × ℝ on `Prod₀`, flowing the two copies independently. -/
theorem spec₀_two_flows : ∃ Φ : ℝ × ℝ → SitedFieldEmbedding (Prod₀ L n) (Prod₀ L n),
    (∀ p, (Φ p).comp (spec₀ L n).fst = (spec₀ L n).fst.comp (Sht.flow (matrices L) n p.1)) ∧
    (∀ p, (Φ p).comp (spec₀ L n).snd = (spec₀ L n).snd.comp (Sht.flow (matrices L) n p.2)) ∧
    Φ 0 = .id _ ∧ (∀ p q, (Φ p).comp (Φ q) = Φ (p + q)) ∧ (∀ b, Φ (0, b) = (spec₀ L n).φ b) := by
  obtain ⟨χ, a, b, z, add, comm⟩ := Mixed277.commuting_action (spec₀ L n) (spec₀_generated L n) sht_otherSide (sht_zero L n) (sht_add L n)
  obtain ⟨z', add'⟩ := spec₀_isAction L n
  have l (u) {ι : Type} [Finite ι] (X : (Sht (matrices L) n).Sub ι) : χ u ((spec₀ L n).fst X) = (spec₀ L n).fst (Sht.flow (matrices L) n u X) := congr($(a u) X)
  have r (u) {ι : Type} [Finite ι] (X : (Sht (matrices L) n).Sub ι) : χ u ((spec₀ L n).snd X) = (spec₀ L n).snd X := congr($(b u) X)
  refine ⟨fun p => (χ p.1).comp ((spec₀ L n).φ p.2), fun p => ?_, fun p => ?_, ?_, fun p q => ?_, fun b => ?_⟩
  · exact SitedFieldEmbedding.ext fun _ _ X => by simp only [SitedFieldEmbedding.comp_apply, (spec₀ L n).φ_fst, l]
  · exact SitedFieldEmbedding.ext fun _ _ X => by simp only [SitedFieldEmbedding.comp_apply, (spec₀ L n).φ_snd, r]
  · show (χ 0).comp ((spec₀ L n).φ 0) = _
    rw [z, z']; rfl
  · apply Mixed277.ext (i := (spec₀ L n).fst) (j := (spec₀ L n).snd) (spec₀_generated L n)
    · exact SitedFieldEmbedding.ext fun _ _ X => by simp only [SitedFieldEmbedding.comp_apply, (spec₀ L n).φ_fst, l, sht_add, Prod.fst_add]
    · exact SitedFieldEmbedding.ext fun _ _ X => by simp only [SitedFieldEmbedding.comp_apply, (spec₀ L n).φ_snd, r, sht_add, Prod.snd_add]
  · show (χ 0).comp _ = _
    rw [z]; rfl

#check @spec₀_isAction
#print axioms spec₀_two_flows
end OneSidedProductNotes
