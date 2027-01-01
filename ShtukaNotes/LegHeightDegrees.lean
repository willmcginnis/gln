import GaussianModel.AllRanks.Growth.Tame
import GaussianModel.Foundations.LargeExtensions.Roots.Descent
import ShtukaNotes.LegHeightFar

/-!
Notes file of this folder (ShtukaNotes), added 2027-01-01. Compiled at gln 9924a353 (Lean 4.34.1); the axiom
reports list only `propext`, `Classical.choice`, `Quot.sound`. Posted in upstream issue 288.
-/

/-! A library far height pulls a `Degrees` structure back to `Sht`, by the library's `Roots.induced` and
the density of tame subobjects. -/

namespace LegHeightDegrees
open Grand GaussianFoundations GaussianFoundations.Galois Maass Filter Topology 𝔸 Far

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n]

/-- The `Degrees` structure on `Sht` pulled back along `H.emb`: bounded means bounded after `H.emb`, and the
height is `ht (H.emb X)`. -/
@[reducible] noncomputable def farDegrees (H : FarHeight (matrices L) n) : Degrees (Sht (matrices L) n) :=
  Roots.induced H.emb.toEmb fun ι _ => (Sht.dense_tame (L := L) (n := n) (ι := ι)).mono fun _ a =>
    a.2.bdl (FarHeightComposite.second H)

theorem farDegrees_ht (H : FarHeight (matrices L) n) {ι : Type} [Finite ι] (X : (Sht (matrices L) n).Sub ι) :
    (farDegrees H).ht X = ht (H.emb X) := rfl

/-- The packing field of `World` transfers: a neutral packing of the constants, pushed into `Sht`, is a
packing that is bounded of height zero for the pulled-back structure. -/
theorem farDegrees_exists_packing (H : FarHeight (matrices L) n) (ι : Type) [Finite ι] [Nonempty ι] :
    ∃ Φ : (Sht (matrices L) n).Sub (ι ⊕ Unit), IsPacking Φ ∧ Bdl (H.emb Φ) ∧ ht (H.emb Φ) = 0 := by
  obtain ⟨Φ, p, C, -, rfl⟩ := Sht.packings (matrices L) n ι
  exact ⟨_, p, by rw [H.emb_const]; exact H.neutral_coeff C⟩

/-- The `Invariant` part of `World` transfers too, because `H.emb` commutes with the site permutations. -/
theorem farDegrees_invariant (H : FarHeight (matrices L) n) : @Invariant (Sht (matrices L) n) _ (farDegrees H) :=
  @Invariant.mk (Sht (matrices L) n) _ (farDegrees H)
    (fun g X b => show Bdl (H.emb (perm g X)) by rw [H.emb.map_perm]; exact Invariant.bdl_perm g b)
    (fun g X b => show ht (H.emb (perm g X)) = ht (H.emb X) by rw [H.emb.map_perm]; exact Invariant.ht_perm g b)
    (fun g D X => show Degrees.vol (L := H.world) D (H.emb (perm g X)) = Degrees.vol (L := H.world) D (H.emb X) by
      rw [H.emb.map_perm]; exact Invariant.vol_perm (L := H.world) g D _)

end LegHeightDegrees

#print axioms LegHeightDegrees.farDegrees
#print axioms LegHeightDegrees.farDegrees_ht
#print axioms LegHeightDegrees.farDegrees_exists_packing
#print axioms LegHeightDegrees.farDegrees_invariant
