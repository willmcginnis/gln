/-
A common finite representation for arbitrary pairs of tilted
degrees, with no smoothness assumptions on the added subobjects.
Developed with AI assistance. Apache-2.0. See LICENSE.
-/
import Motives.AbelianVarieties.Shtukas.Flat.JointFamily
import GaussianModel.Foundations.LargeExtensions.Splitting.Defs

noncomputable section
namespace GaussianFoundations.Flat
open Lin.Sub Splitting

attribute [local instance] degrees

variable {L : Lin} [Sited L] [Complete L] {ι κ : Type} [Finite ι] [Finite κ] {S : Set Site}
  {t : Tilt (L.Sub ι)} {u : Tilt (L.Sub κ)}

omit [Complete L] in
theorem tilted (t : Tilt (L.Sub ι)) (D : ι → Div) (X : L.Sub ι) :
    t.deg D X = volumeOf D X + t.sum (fun A => rk (X ⊓ A)) := by
  change volumeOf D X - 0 + _ = _
  rw [sub_zero]

theorem attach_left {F : L.Sub ι → ℝ} {G : L.Sub κ → ℝ} {H : L.Sub (ι × κ) → ℝ}
    (e : JointFamily S F G H) (a : t.All (On S).Mem) :
    JointFamily S (fun X => F X + t.sum fun A => rk (X ⊓ A)) G
      (fun T => H T + t.sum fun A => rk (T ⊓ A.left κ)) := by
  induction t with
  | nil => simpa using e
  | cons c A t ih =>
    simpa only [Tilt.sum, add_assoc, add_left_comm, add_comm] using! (ih a.2).left a.1 c.2

theorem attach_right {F : L.Sub ι → ℝ} {G : L.Sub κ → ℝ} {H : L.Sub (ι × κ) → ℝ}
    (e : JointFamily S F G H) (b : u.All (On Sᶜ).Mem) :
    JointFamily S F (fun Y => G Y + u.sum fun A => rk (Y ⊓ A))
      (fun T => H T + u.sum fun A => rk (T ⊓ A.right ι)) := by
  induction u with
  | nil => simpa using e
  | cons c A t ih =>
    simpa only [Tilt.sum, add_assoc, add_left_comm, add_comm] using! (ih b.2).right b.1 c.2

theorem joint_tilts (D : ι → Div) (E : κ → Div)
    (a : t.All (On S).Mem) (b : u.All (On Sᶜ).Mem) :
    JointFamily S (t.deg D) (u.deg E) ((t.tens u).deg fun p => D p.1 + E p.2) := by
  have h := attach_right (attach_left (from_primes (L := L) D E S) a) b
  have m {μ : Type} [Finite μ] (t : Tilt (L.Sub μ)) (D : μ → Div) :
      t.deg D = fun X => volumeOf D X + t.sum fun A => rk (X ⊓ A) :=
    funext (tilted t D)
  simpa only [m, Tilt.tens, Tilt.sum_append, Tilt.sum_map, add_assoc] using h

end GaussianFoundations.Flat
