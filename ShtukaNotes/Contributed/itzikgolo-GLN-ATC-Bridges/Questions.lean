/- בס״ד
   Direct statements for 289 and the marked version of 290.3.
   TwoFactor below is the signature in Will McGinnis's issue 290, in a new namespace.
   https://github.com/constantterm/gln/issues/290. Apache-2.0. AI-assisted.
-/
import Marked
noncomputable section
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers
open Filter Topology Real
namespace PrimeReturn.GLN
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {L : Lin} [World L] [Reductions L] {Z : Flow} (Θ : Integers.Theta L) (N : Above Θ Z)

/-- A stronger agreement predicate that tests the whole bounded perturbation profile. -/
def Agreement (t : ℝ) : Prop :=
  ∀ (δ : P → ℝ) (j : P → ℕ) (r : P → ℝ),
    (∃ R : ℝ, ∀ᶠ p in cofinite, |δ p| ≤ R) →
    (∀ p, 0 < r p ∧ r p ≤ 1) →
    (Tendsto (fun p => distAt (r p • Θ.primes.div p)
        (N.act (Z.real (δ p + j p * log p)) (Θ.A t)) (Θ.A t)) cofinite (𝓝 0)
      ↔ Tendsto δ cofinite (𝓝 0))

theorem answer289 (t : ℝ) :
    Bdl (Θ.A t) ∧ 0 < ht (Θ.A t) ∧
    (∀ u : ℝ, u ≠ 0 → N.act (Z.real u) (Θ.A t) ≠ Θ.A t) ∧ Agreement Θ N t := by
  refine ⟨(Θ.ht_le.choose_spec t).1,ht_pos Θ N t,?_,?_⟩
  · intro u ne
    rw [move]
    exact fun e => ne (add_left_cancel ((injective Θ N e).trans (add_zero t).symm))
  · intro δ j r bd depth
    simp only [move]
    exact (model Θ N).twists_iff (separates Θ N) t δ j r bd depth

theorem obstruction {ξ : ℝ} (ne : ξ ≠ 0) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ p : P in cofinite, ∀ t : ℝ, ∀ r : ℝ, 0 < r →
      b ≤ distAt (r • Θ.primes.div p) (N.act (Z.real ξ) (Θ.A t)) (Θ.A t) := by
  simp only [move]
  exact (model Θ N).persistent (separates Θ N) ne

structure TwoFactor (S Ω : Lin) [Tensor S] [Tensor Ω] [Complete S] (k : SubField S)
    (flow : ℝ → SitedFieldEmbedding S S) where
  fst : SitedFieldEmbedding S Ω
  snd : SitedFieldEmbedding S Ω
  Φ : ℝ × ℝ → SitedFieldEmbedding Ω Ω
  Φ_fst : ∀ p, (Φ p).comp fst = fst.comp (flow p.1)
  Φ_snd : ∀ p, (Φ p).comp snd = snd.comp (flow p.2)
  Φ_zero : Φ 0 = .id Ω
  Φ_add : ∀ p q, (Φ p).comp (Φ q) = Φ (p + q)
  meet : fst.range ⊓ snd.range ≤ k.image snd
  agree : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : S.Sub ι⦄, k X → fst X = snd X
  generated : fst.range ⊔ snd.range = ⊤

variable {S Ω : Lin} [Tensor S] [Tensor Ω] [Complete S]
    {k : SubField S} {flow : ℝ → SitedFieldEmbedding S S}

def marked (T : TwoFactor S Ω k flow) {F : SubField L} (e : PartialFieldEmb F S)
    (m : ∀ t, F (Θ.A t)) (shifted : ∀ u t, flow u (e (Θ.A t)) = e (Θ.A (t+u)))
    (N : Above Θ Z) : Rays Ω where
  f t := T.fst (e (Θ.A t))
  g t := T.snd (e (Θ.A t))
  fi := fun s t h => injective Θ N ((e.toPartialRankEmbedding.eq_iff (m s) (m t)).mp
    (T.fst.toEmb.eq_iff.mp h))
  gi := fun s t h => injective Θ N ((e.toPartialRankEmbedding.eq_iff (m s) (m t)).mp
    (T.snd.toEmb.eq_iff.mp h))
  Φ := T.Φ
  left u t := by
    change (T.Φ u).comp T.fst (e (Θ.A t)) = _
    rw [T.Φ_fst,SitedFieldEmbedding.comp_apply,shifted]
  right u t := by
    change (T.Φ u).comp T.snd (e (Θ.A t)) = _
    rw [T.Φ_snd,SitedFieldEmbedding.comp_apply,shifted]

def PairedAgreement (B : Rays Ω) (a : ℝ × ℝ) : Prop :=
  ∀ (δ η : P → ℝ) (j l : P → ℕ) (r : P → ℝ),
    (∃ R : ℝ, ∀ᶠ p in cofinite, |δ p| ≤ R) →
    (∃ R : ℝ, ∀ᶠ p in cofinite, |η p| ≤ R) →
    (∀ p, 0 < r p ∧ r p ≤ 1) →
    (Tendsto (fun p => B.defect Θ p (r p)
      (B.twist (δ p + j p * log p,η p + l p * log p) (B.mark a)) (B.mark a)) cofinite (𝓝 0)
    ↔ Tendsto δ cofinite (𝓝 0) ∧ Tendsto η cofinite (𝓝 0))

theorem answer290_marked (T : TwoFactor S Ω k flow) {F : SubField L} (e : PartialFieldEmb F S)
    (m : ∀ t, F (Θ.A t)) (shifted : ∀ u t, flow u (e (Θ.A t)) = e (Θ.A (t+u))) (a : ℝ × ℝ) :
    let B := marked Θ T e m shifted N
    (∀ u : ℝ × ℝ, u ≠ 0 → T.Φ u (B.obj a) ≠ B.obj a) ∧ PairedAgreement Θ B a :=
  ⟨fun u => (marked Θ T e m shifted N).moved a u,
    (marked Θ T e m shifted N).independent Θ N a⟩

end PrimeReturn.GLN
#print axioms PrimeReturn.GLN.answer289
#print axioms PrimeReturn.GLN.obstruction
#print axioms PrimeReturn.GLN.answer290_marked
