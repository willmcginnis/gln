/-
The same Gaussian register data and the same constants still work.
Consequently the generic construction alone does not force positive
height. This does not assert that the arithmetic base survives.
Developed with AI assistance. Apache-2.0. See LICENSE.
-/
import Motives.AbelianVarieties.Shtukas.Flat.World
import Motives.AbelianVarieties.Model.GaussianModel

noncomputable section
namespace GaussianFoundations.Flat
open FiniteCoverTheory.Entropy (Gauss)
open FiniteCoverTheory.Systems.Frame (generic)
open ShtukaTheory

variable {L : Lin} [World L]

def constants (C : Constants L) : Constants (Geometry L) where
  toClass := C.toClass
  ample := C.ample
  neutral _ := neutral _

variable {C : Constants L}

def registers (G : Gauss C) : Gauss (constants C) where
  site := G.site
  flag := G.flag
  neg := G.neg
  gate := (includeAut L).comp G.gate
  const_flag := G.const_flag
  const_neg := G.const_neg
  const_gate := G.const_gate
  on_flag := G.on_flag
  on_neg := G.on_neg
  on_gate := G.on_gate
  gate_flag := G.gate_flag
  gate_smul_neg := G.gate_smul_neg
  law_flag := G.law_flag
  law_neg := G.law_neg
  flag_add_neg := G.flag_add_neg
  joint_neg := G.joint_neg
  part := G.part

theorem registers_sites (G : Gauss C) : (registers G).sites = G.sites := rfl

/-- This is the library's own generic construction on the new world. -/
theorem generic_neutral (G : Gauss C) {Ω : Type}
    (X : (generic (Geometry L)).Space (registers G) Ω) :
    Neutral (Generic.sub (G := registers G) X) := neutral _

end GaussianFoundations.Flat
