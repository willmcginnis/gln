/- בס״ד
   A finite simultaneous test, in right-action convention (GLn Weil.pair_pair).
   Apache-2.0. No Galois extension, no number theory assumed by the group lemma.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Group
import Mathlib.Algebra.Group.Subgroup.Basic

namespace Orbit277
set_option autoImplicit false
universe u v w
variable {G : Type u} [Group G] {A : Type v}

/-- R is the image of the radial objects in the square, D the diagonal,
    U the second action. Markers can be chosen among second legs.
    The finite probes can live in a disjoint sum over finite arities. -/
structure Square (G : Type u) [Group G] (A : Type v) where
  H : Subgroup G
  R : A → Prop
  D : G → A → A
  U : G → A → A
  D1 : ∀ a, D 1 a = a
  DD : ∀ x y a, D y (D x a) = D (x*y) a
  UU : ∀ x y a, U y (U x a) = U (x*y) a
  DU : ∀ x g a, D x (U (x*g*x⁻¹) (D x⁻¹ a)) = U g a
  stable : ∀ x a, R a → R (D x a)
  diag : ∀ h ∈ H, ∀ a, R a → D h a = a
  marker : ∀ t, t ∉ H → ∃ b, R b ∧ (∀ h ∈ H, U h b = b) ∧ U t b ≠ b ∧ D t b ≠ b
  reps : ∃ T : Set G, T.Finite ∧ ∀ x, ∃ t ∈ T, ∃ h ∈ H, x = h*t

namespace Square
variable (S : Square G A)

theorem normal : S.H.Normal := by
  constructor
  intro h hh x
  by_contra out
  obtain ⟨b,hb,_,_,m⟩ := S.marker _ out
  apply m
  rw [← S.DD,← S.DD,S.diag h hh _ (S.stable x b hb),S.DD,mul_inv_cancel,S.D1]

/-- This is the only Chebotarev input. Its simultaneous form comes from applying
    the single-object test to one finite labelled product, including the markers. -/
def Cheb : Prop :=
  S.H.Normal → ∀ F : Set A, F.Finite → (∀ a ∈ F, S.R a) →
    (∀ z, (∀ a ∈ F, S.U z a = a) → z ∈ S.H) →
      ∀ g ∈ S.H, ∃ x, ∀ a ∈ F, S.U (x*g*x⁻¹) a = a

theorem simultaneous (cheb : S.Cheb) (a : A) (ha : S.R a) (g : G) (hg : g ∈ S.H) :
    S.U g a = a := by
  classical
  obtain ⟨T,ft,reps⟩ := S.reps
  let W := T \ (S.H : Set G)
  have choices (t : W) := S.marker t t.property.2
  let b : W → A := fun t => (choices t).choose
  have facts (t : W) : S.R (b t) ∧ (∀ h ∈ S.H, S.U h (b t) = b t) ∧
      S.U t (b t) ≠ b t ∧ S.D t (b t) ≠ b t := (choices t).choose_spec
  let F := (fun t => S.D t a) '' T ∪ Set.range b
  have fw : W.Finite := ft.subset fun _ h => h.1
  let _ : Finite W := fw.to_subtype
  have ff : F.Finite := (ft.image _).union (Set.finite_range _)
  have rad : ∀ d ∈ F, S.R d := by
    rintro d (⟨t,_,rfl⟩|⟨t,rfl⟩)
    · exact S.stable _ _ ha
    · exact (facts t).1
  have pin : ∀ z, (∀ d ∈ F, S.U z d = d) → z ∈ S.H := by
    intro z fix
    obtain ⟨t,ht,h,hh,rfl⟩ := reps z
    by_cases m : t ∈ S.H
    · exact S.H.mul_mem hh m
    let w : W := ⟨t,ht,m⟩
    have e := fix (b w) (.inr ⟨w,rfl⟩)
    rw [← S.UU,(facts w).2.1 h hh] at e
    exact ((facts w).2.2.1 e).elim
  obtain ⟨x,hx⟩ := cheb S.normal F ff rad pin g hg
  have mem : S.D x⁻¹ a ∈ F := by
    obtain ⟨t,ht,h,hh,e⟩ := reps x⁻¹
    rw [e,← S.DD,S.diag h hh a ha]
    exact .inl ⟨t,ht,rfl⟩
  rw [← S.DU x g a,hx _ mem,S.DD,inv_mul_cancel,S.D1]
end Square

/-- Covariance of formula gaps on the standard ray transports radiality.
    The relabelling equality below is required only inside gap, not for formula syntax. -/
theorem transfer {B : Type v} [MetricSpace B] {F : Type w}
    (gap : B → F → ℝ) (dist_le : ∀ X Y e, dist X Y ≤ gap X e + gap Y e)
    (dense : ∀ X ε, 0 < ε → ∃ e, gap X e < ε)
    (X Y Yg : B) (γ u g : F → F)
    (transport : ∀ e, gap Y (γ e) = gap X e)
    (fixed : ∀ e, gap X (u e) = gap X e)
    (move : ∀ e, gap Yg (g e) = gap Y e)
    (square : ∀ e, gap Y (g (γ e)) = gap Y (γ (u e))) : Yg = Y := by
  by_contra ne
  have pos := dist_pos.mpr ne
  obtain ⟨e,he⟩ := dense X _ (half_pos pos)
  have h := dist_le Yg Y (g (γ e))
  rw [move,square,transport,transport,fixed] at h
  linarith

/-- Field multiplication and its rational conjugate represent the same torus.
    The key consequence is normalisation of the centraliser. -/
theorem normalizer {I : Type*} (M : I → G) (γ : G) (κ : I → I)
    (conj : ∀ c, γ * M c = M (κ c) * γ)
    (g : G) (lin : ∀ c, g * M c = M c * g) (c : I) :
    (γ⁻¹ * g * γ) * M c = M c * (γ⁻¹ * g * γ) := by
  apply mul_left_cancel (a := γ)
  calc
    _ = g * (γ * M c) := by group
    _ = M (κ c) * (g * γ) := by rw [conj,← mul_assoc,lin,mul_assoc]
    _ = (γ * M c) * (γ⁻¹ * g * γ) := by rw [conj]; group
    _ = _ := by group

end Orbit277
#print axioms Orbit277.Square.simultaneous
#print axioms Orbit277.transfer
#print axioms Orbit277.normalizer
