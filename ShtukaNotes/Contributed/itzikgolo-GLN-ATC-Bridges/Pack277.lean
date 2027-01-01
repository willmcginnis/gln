/- בס״ד
   The simultaneous Chebotarev test needs only one-object Chebotarev.
   Apache-2.0. Right-action convention as in the GLn square.
-/
import Orbit277
namespace Orbit277.Square
set_option autoImplicit false
variable {G A : Type*} [Group G] (S : Square G A)

/-- The empty product, and a labelled binary product. A join or an
    object determined only up to permutation would not suffice. -/
structure Pack : Prop where
  empty : ∃ a, S.R a ∧ ∀ z, S.U z a = a
  append : ∀ a b, S.R a → S.R b → ∃ c, S.R c ∧
    ∀ z, S.U z c = c ↔ S.U z a = a ∧ S.U z b = b

def Single : Prop := S.H.Normal → ∀ a, S.R a → (∀ z, S.U z a = a → z ∈ S.H) →
    ∀ g ∈ S.H, ∃ x, S.U (x*g*x⁻¹) a = a

theorem finite_code (b : S.Pack) (F : Set A) (fin : F.Finite) (r : ∀ a ∈ F, S.R a) :
    ∃ c, S.R c ∧ ∀ z, S.U z c = c ↔ ∀ a ∈ F, S.U z a = a := by
  induction F, fin using Set.Finite.induction_on with
  | empty =>
    obtain ⟨c,hc,h⟩ := b.empty
    exact ⟨c,hc,fun z => by simp [h z]⟩
  | @insert a F _ _ ih =>
    obtain ⟨c,hc,h⟩ := ih fun y hy => r y (Set.mem_insert_of_mem _ hy)
    obtain ⟨d,hd,e⟩ := b.append a c (r a (Set.mem_insert _ _)) hc
    refine ⟨d,hd,fun z => ?_⟩
    rw [e,h,Set.forall_mem_insert]

theorem of_single (b : S.Pack) (single : S.Single) : S.Cheb := by
  intro hn F fin rad pin g hg
  obtain ⟨c,hc,h⟩ := S.finite_code b F fin rad
  obtain ⟨x,fix⟩ := single hn c hc (fun z e => pin z ((h z).mp e)) g hg
  exact ⟨x,(h _).mp fix⟩

theorem conclusion (b : S.Pack) (single : S.Single)
    (a : A) (ha : S.R a) (g : G) (hg : g ∈ S.H) : S.U g a = a :=
  S.simultaneous (S.of_single b single) a ha g hg
end Orbit277.Square
#print axioms Orbit277.Square.conclusion
