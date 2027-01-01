import ShtukaNotes.FlowBundles
import Canonical

/-! Ours, on top of itzikgolo's `PrimeReturn.GLN.answer290_marked`: its two hypotheses `m` and `shifted`
hold for the second leg of `Grand.Sht` and the library's theta family. -/

noncomputable section
namespace AbsoluteShtukaNotes2
open Grand GaussianFoundations GaussianFoundations.Galois Maass Filter Topology 𝔸 Far

variable (L : Lin) [World L] [Arith L] (n : ℕ) [HasField n] [NeZero n]

theorem marked_on_second_legs {Ω : Lin} [Tensor Ω]
    (T : PrimeReturn.GLN.TwoFactor (Sht (matrices L) n) Ω (Sht.consts (matrices L) n) (Sht.flow (matrices L) n))
    (a : ℝ × ℝ) :
    ∃ B : PrimeReturn.GLN.Rays Ω, B.Φ = T.Φ ∧
      (∀ s, B.f s = T.fst (Sht.leg₂ L n ((thetaCode L).A s))) ∧ (∀ s, B.g s = T.snd (Sht.leg₂ L n ((thetaCode L).A s))) ∧
      (∀ u : ℝ × ℝ, u ≠ 0 → T.Φ u (B.obj a) ≠ B.obj a) ∧ PrimeReturn.GLN.PairedAgreement (thetaCode L) B a := by
  have m : ∀ t, (legField L n) ((thetaCode L).A t) := fun t => (LegBundle.theta L n t).mem
  have shifted : ∀ u t, Sht.flow (matrices L) n u (Sht.leg₂ L n ((thetaCode L).A t)) = Sht.leg₂ L n ((thetaCode L).A (t + u)) := fun u t => by
    have := LegBundle.flow_leg₂ (LegBundle.theta L n t) u
    rw [LegBundle.theta_twist] at this
    exact this
  have h := PrimeReturn.GLN.answer290_marked (thetaCode L) (thetaCode L).cover.toAbove T (Sht.leg₂ L n) m shifted a
  exact ⟨_, rfl, fun _ => rfl, fun _ => rfl, h.1, h.2⟩

end AbsoluteShtukaNotes2
#print axioms AbsoluteShtukaNotes2.marked_on_second_legs
