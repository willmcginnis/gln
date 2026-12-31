/-
Changing the degree theory preserves every System.In witness.
The same maps still work, even in the fullness axiom, since its
premises quantify over all admissible changes of coordinates.
Developed with AI assistance. Apache-2.0. See LICENSE.
-/
import Motives.AbelianVarieties.Shtukas.Flat.World
import Motives.AbelianVarieties.Model.EmbeddedSystem

noncomputable section
namespace ShtukaTheory
open GaussianFoundations (Lin World)
open GaussianFoundations.Flat

variable {L : Lin} [World L] {T : System}

def System.In.flat (J : T.In L) : T.In (Geometry L) where
  sub := J.sub
  embed _ := J.embed _
  sites := J.sites
  countable := J.countable
  on_sub X := J.on_sub X
  iso e := by
    obtain ⟨τ, a, b⟩ := J.iso e
    exact ⟨includeAut L τ, a, b⟩
  prod Ω Γ _ _ _ _ := by
    obtain ⟨φ, ψ, ⟨τ, u, w, d, a, b⟩, h, k⟩ := J.prod Ω Γ
    exact ⟨φ, ψ, ⟨includeAut L τ, u, w, d, a, b⟩, h, k⟩
  clear _ _ _ := height_zero _
  full Ω := by
    intro Y a b
    exact J.full Ω (Y := Y) (fun σ τ => a (includeAut L σ) (includeAut L τ))
      (fun τ => b (includeAut L τ))

theorem System.In.flat_sub (J : T.In L) {Ω : Type} (X : T.L Ω) :
    J.flat.sub X = J.sub X := rfl

theorem System.In.flat_sites (J : T.In L) : J.flat.sites = J.sites := rfl

end ShtukaTheory
