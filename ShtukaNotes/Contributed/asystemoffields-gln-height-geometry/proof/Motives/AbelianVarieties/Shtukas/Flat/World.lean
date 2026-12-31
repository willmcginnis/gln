/-
A second world on precisely the same ranked, sited tensor geometry.
Every subobject is a neutral bundle. The divisor group and volume
are changed together with the height.
Developed with AI assistance. Apache-2.0. See LICENSE.
-/
import Motives.AbelianVarieties.Shtukas.Flat.FreeSlopes
import GaussianModel.Foundations.Motives.FlagGeometry.Height
import GaussianModel.Foundations.Motives.FlagAutomorphisms

noncomputable section
namespace GaussianFoundations.Flat
open Motives

@[instance_reducible] private def buildWorld (L : Lin) [Tensor L] [Complete L]
    (pack : ∀ (ι : Type) [Finite ι] [Nonempty ι],
      ∃ Φ : L.Sub (ι ⊕ Unit), IsPacking Φ) : World L := by
  letI := degrees L
  letI := invariant L
  exact (free L).c4.world fun ι _ _ =>
    (pack ι).imp fun _ h => ⟨h, trivial, rfl⟩

def Geometry (L : Lin) : Lin := L

instance geometryWorld (L : Lin) [World L] : World (Geometry L) :=
  buildWorld L fun ι _ _ => (World.exists_packing (L := L) ι).imp fun _ h => h.1

variable {L : Lin} [World L]

theorem neutral {ι : Type} [Finite ι] (X : (Geometry L).Sub ι) : Neutral X :=
  ⟨trivial, rfl⟩

@[simp] theorem height_zero {ι : Type} [Finite ι] (X : (Geometry L).Sub ι) :
    Flag.extendedHeight X = 0 := Flag.eheight_eq_zero.mpr (neutral X)

/-- All former changes of coordinates are still allowed.
The group of admissible changes may grow. -/
def includeAut (L : Lin) [World L] : Aut L →* Aut (Geometry L) where
  toFun τ := ⟨τ.val, neutral _, neutral _⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem injective_includeAut : Function.Injective (includeAut L) :=
  fun _ _ h => Subtype.ext (congrArg (fun τ : Aut (Geometry L) => τ.val) h)

theorem graph_includeAut (τ : Aut L) : Aut.graph (includeAut L τ) = Aut.graph τ := rfl

theorem action_includeAut (τ : Aut L) (X : L.Sub Unit) :
    includeAut L τ • (show (Geometry L).Sub Unit from X) = τ • X := rfl

end GaussianFoundations.Flat
