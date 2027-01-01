/- בס״ד
   Descent to actual marked subobjects in an ambient product. No ambient height.
   Apache-2.0. Uses precisely the two equivariance laws of issue 290.
-/
import ThetaGLN
import Twists
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers
open Filter Topology Real
noncomputable section
namespace PrimeReturn.GLN
set_option autoImplicit false
set_option maxHeartbeats 900000

/-- The two labelled theta rays in a TwoFactor, obtained from the images
    of the second leg. It suffices to retain these data from a TwoFactor. -/
structure Rays (Ω : Lin) [Tensor Ω] where
  f : ℝ → Ω.Sub Unit
  g : ℝ → Ω.Sub Unit
  fi : Function.Injective f
  gi : Function.Injective g
  Φ : ℝ × ℝ → SitedFieldEmbedding Ω Ω
  left : ∀ u t, Φ u (f t) = f (t + u.1)
  right : ∀ u t, Φ u (g t) = g (t + u.2)

namespace Rays
variable {Ω : Lin} [Tensor Ω] (T : Rays Ω)
def obj (a : ℝ × ℝ) := (T.f a.1).prod (T.g a.2)

theorem inj : Function.Injective T.obj := by
  intro a b e
  have h := Lin.Sub.prod_inj.mp e
  exact Prod.ext (T.fi h.1) (T.gi h.2)

theorem flow (a u : ℝ × ℝ) : T.Φ u (T.obj a) = T.obj (a + u) := by
  simp only [obj,Lax.map_prod,T.left,T.right,Prod.fst_add,Prod.snd_add]

theorem moved (a u : ℝ × ℝ) (h : u ≠ 0) : T.Φ u (T.obj a) ≠ T.obj a := by
  rw [flow]
  exact fun e => h (add_left_cancel ((T.inj e).trans (add_zero a).symm))

abbrev Mark := Set.range T.obj
def mark (a : ℝ × ℝ) : T.Mark := ⟨T.obj a, a, rfl⟩
def coord (x : T.Mark) : ℝ × ℝ := x.property.choose
@[simp] lemma recover (a : ℝ × ℝ) : T.coord (T.mark a) = a :=
  T.inj ((T.mark a).property.choose_spec)
def twist (u : ℝ × ℝ) (x : T.Mark) : T.Mark :=
  ⟨T.Φ u x.val,T.coord x + u, (T.flow (T.coord x) u).symm.trans
    (congrArg (fun X : Ω.Sub (Unit ⊕ Unit) => T.Φ u X) x.property.choose_spec)⟩
@[simp] lemma twist_mark (u a : ℝ × ℝ) : T.twist u (T.mark a) = T.mark (a+u) :=
  Subtype.ext (T.flow a u)

variable {L : Lin} [World L] {Z : Flow} (Θ : Integers.Theta L)
def pull (x : T.Mark) := (Θ.A (T.coord x).1).prod (Θ.A (T.coord x).2)
def defect (p : P) (r : ℝ) (x y : T.Mark) :=
  distAt (r • Θ.primes.div p) (T.pull Θ x) (T.pull Θ y)

variable [Reductions L] (N : Above Θ Z)
include N in
theorem criterion (A B : Test) (same : A.r = B.r) :
    Tendsto (fun p => T.defect Θ p (A.r p)
      (T.twist (A.j p * log p,B.j p * log p) (T.mark (A.s p,B.s p)))
      (T.twist (A.k p * log p,B.k p * log p) (T.mark (A.t p,B.t p)))) cofinite (𝓝 0)
    ↔ Tendsto A.circle cofinite (𝓝 0) ∧ Tendsto B.circle cofinite (𝓝 0) := by
  simp only [defect,pull,twist_mark,recover,Prod.fst_add,Prod.snd_add]
  exact product_test Θ N A B same

/- A single marked object with a genuinely moving independent pullback.
    With positive bounded depths one can detect BOTH bounded phase errors. -/
include N in
theorem independent (a : ℝ × ℝ) (δ η : P → ℝ) (j k : P → ℕ) (r : P → ℝ)
    (bd : ∃ R : ℝ, ∀ᶠ p in cofinite, |δ p| ≤ R)
    (be : ∃ R : ℝ, ∀ᶠ p in cofinite, |η p| ≤ R)
    (depth : ∀ p, 0 < r p ∧ r p ≤ 1) :
    Tendsto (fun p => T.defect Θ p (r p)
      (T.twist (δ p + j p * log p,η p + k p * log p) (T.mark a)) (T.mark a)) cofinite (𝓝 0)
    ↔ Tendsto δ cofinite (𝓝 0) ∧ Tendsto η cofinite (𝓝 0) := by
  obtain ⟨x,y⟩ := a
  have h := T.criterion Θ N (perturbed x δ j r bd depth) (perturbed y η k r be depth) rfl
  rw [Test.circle_iff,Test.circle_iff] at h
  unfold Test.res at h
  simp only [twist_mark,perturbed,Prod.mk_add_mk,add_sub_cancel_left,Nat.cast_zero,zero_mul,add_zero,
    add_assoc] at h
  simpa only [twist_mark,Prod.mk_add_mk,add_assoc] using h
end Rays
end PrimeReturn.GLN
#print axioms PrimeReturn.GLN.Rays.moved
#print axioms PrimeReturn.GLN.Rays.independent
