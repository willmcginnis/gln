/-
Coordinate flags on disjoint sets of sites form independent factors.
We use this to apply the product theorem for random flag barycentres.

Developed with AI assistance. Apache-2.0. See LICENSE.
-/
import Motives.AbelianVarieties.Shtukas.Flat.UnitRank

noncomputable section
namespace GaussianFoundations.Flat.UnitRank
open GaussianFoundations.Flag Lin.Sub

variable {L : Lin} {ι κ : Type} [Finite ι] [Nonempty ι] [Finite κ] [Nonempty κ]

section
variable [Ranked L]

theorem rk_fst (X : UnitRank L ι) :
    rk (down ((raw X).left κ)) = rk X := by
  rw [rk_def, raw_down, rk_left, Nat.card_prod, Nat.cast_mul, rk_raw]
  have := card_pos ι
  have := card_pos κ
  field_simp

theorem rk_snd (Y : UnitRank L κ) :
    rk (down ((raw Y).right ι)) = rk Y := by
  rw [rk_def, raw_down, rk_right, Nat.card_prod, Nat.cast_mul, rk_raw]
  have := card_pos ι
  have := card_pos κ
  field_simp

def fst (κ : Type) [Finite κ] [Nonempty κ] :
    Flag.Map (UnitRank L ι) (UnitRank L (ι × κ)) :=
  .ofRk (fun a => down ((raw a).left κ))
    (fun _ _ h _ h' => mem_left.mpr (fun k => h (mem_left.mp h' k)))
    (by change (⊤ : L.Sub ι).left κ = ⊤; ext; simp) rk_fst

def snd (ι : Type) [Finite ι] [Nonempty ι] :
    Flag.Map (UnitRank L κ) (UnitRank L (ι × κ)) :=
  .ofRk (fun a => down ((raw a).right ι))
    (fun _ _ h _ h' => mem_right.mpr (fun k => h (mem_right.mp h' k)))
    (by change (⊤ : L.Sub κ).right ι = ⊤; ext; simp) rk_snd

theorem emb_fst : (fst (L := L) (ι := ι) κ).IsEmb := by
  refine ⟨⟨rk_fst⟩, fun a b => ?_⟩
  change (raw a ⊓ raw b).left κ = (raw a).left κ ⊓ (raw b).left κ
  ext; simp [forall_and]

theorem emb_snd : (snd (L := L) (κ := κ) ι).IsEmb := by
  refine ⟨⟨rk_snd⟩, fun a b => ?_⟩
  change (raw a ⊓ raw b).right ι = (raw a).right ι ⊓ (raw b).right ι
  ext; simp [forall_and]

end

section
variable [Sited L] {α : Type} [Lattice α] [BoundedOrder α] [RankLattice α]
    {f : Flag.Map (UnitRank L ι) α} {S : Set Site}

def fromSide (f : Flag.Map (UnitRank L ι) α) (S : Set Site) (a : α) : Prop :=
  ∃ X, On S (raw X) ∧ f X = a

theorem lat_side (e : f.IsEmb) : IsLat (fromSide f S) where
  bot := ⟨⊥, (On S).bot, f.bot⟩
  top := ⟨⊤, (On S).top, f.top⟩
  inf := by
    rintro _ _ ⟨X, x, rfl⟩ ⟨Y, y, rfl⟩
    exact ⟨X ⊓ Y, (On S).inf x y, e.inf X Y⟩
  sup := by
    rintro _ _ ⟨X, x, rfl⟩ ⟨Y, y, rfl⟩
    exact ⟨X ⊔ Y, (On S).sup x y, e.sup X Y⟩

theorem closed_side [Complete L] (e : f.IsEmb) : IsClosed {a | fromSide f S a} := by
  have i : Isometry f := .of_dist_eq fun X Y => by
    rw [dist_eq_rk, dist_eq_rk, ← e.inf, ← e.sup, e.rk_eq, e.rk_eq]
  have h : IsClosed {X : UnitRank L ι | On S (raw X)} :=
    (On.closed S ι).preimage inducing.uniformContinuous.continuous
  exact i.isClosedEmbedding.isClosed_iff_image_isClosed.mp h

theorem map_on {y : Flag (UnitRank L ι)} (a : ∀ t, On S (raw (y t))) :
    (y.map f).In (fromSide f S) := fun t => ⟨y t, a t, rfl⟩

end

theorem factors [Tensor L] [Complete L] (S : Set Site) :
    Factors (fromSide (fst (L := L) (ι := ι) κ) S) (fromSide (snd ι) Sᶜ) := by
  refine ⟨lat_side emb_fst, lat_side emb_snd, closed_side emb_fst, closed_side emb_snd, ?_⟩
  rintro _ _ ⟨X, x, rfl⟩ ⟨Y, y, rfl⟩
  rw [emb_fst.rk_eq, emb_snd.rk_eq]
  change rk ((raw X).tens (raw Y)) / Nat.card (ι × κ) = _
  rw [Tensor.rk_tens x y, rk_raw, rk_raw, Nat.card_prod, Nat.cast_mul]
  have := card_pos ι
  have := card_pos κ
  field_simp

end GaussianFoundations.Flat.UnitRank
