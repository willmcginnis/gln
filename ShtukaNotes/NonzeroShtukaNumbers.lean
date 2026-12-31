import GaussianModel.AllRanks.Defs.Shtukas
import GaussianModel.AllRanks.Limit.ToricClasses.TubeGreenFunction

/-!
No chain in the tube has value zero, and the numbers of any `Grand.Shtukas n` are nonzero.

Submitted by Will McGinnis (willmcginnis). The Lean and the comments were written by AI models
(Claude), then checked with `lake env lean` and `#print axioms` at commit 9924a353 (Lean 4.34.1).
Not by, and not endorsed by, the author of this library. Notes only: not a Lake target.
Apache-2.0, as the library.

Convention: see `README.md`. Prose summarises and the Lean statement is authoritative. Instance arguments on this
file's `variable` lines: `[HasField n]`.
-/

/-! Re-check scratch file (not for submission).
1. Every chain is "balanced": each value of `c.G` is a value of `c.val`.
2. Hence a chain in the tube has `c.val ≠ 0` (library lemma `val_ne_zero`, hypothesis discharged).
3. Hence the numbers of any `Grand.Shtukas n` are not the zero functional. -/

noncomputable section
open Grand Filter Topology MeasureTheory 𝔸 Matrix Grand.Chain

namespace ShtukaNumbersNotes

variable {n : ℕ}

theorem balance (c : Chain n) (φ : Test (Fin n) ℝ) : ∃ ψ : Exponent n, c.G φ = c.val ψ := by
  have i := integral_origin c.dim_ne_zero
  refine ⟨⟨φ - φ 0 • origin n - (∫ x, φ x) • Test.mirror (origin n), by simp [i], by
    rw [← Test.mass_apply, map_sub, map_sub, map_smul, map_smul]; simp [i]⟩, ?_⟩
  simp

theorem val_ne_zero_of_inTube {c : Chain n} (tube : c.InTube) : c.val ≠ 0 :=
  Limit.Build.val_ne_zero tube (balance c)

theorem no_zero_chain_in_tube : ¬ ∃ c : Chain n, c.val = 0 ∧ c.InTube :=
  fun ⟨_, hv, ht⟩ => val_ne_zero_of_inTube ht hv

variable [HasField n]

theorem shtukas_num_ne_zero (Y : Shtukas n) : Y.numbers.num ≠ 0 := by
  classical
  intro h0
  obtain ⟨k, hk⟩ := Y.exceptional
  obtain ⟨c, m, -, hm, tube, sees⟩ := hk (fun _ => 0) (by simp [Test.gauge])
  have hv := val_ne_zero_of_inTube tube
  obtain ⟨ψ, hψ⟩ : ∃ ψ, c.val ψ ≠ 0 := by
    by_contra h; exact hv (AddMonoidHom.ext fun ψ => by simpa using not_exists.1 h ψ)
  let P : Val (Exponent n) → ℝ := fun G => ({ψ, -ψ} : Finset (Exponent n)).sup' (by simp) G
  let Q : Val (Exponent n) → ℝ := fun G => ({0} : Finset (Exponent n)).sup' (by simp) G
  have hP : IsPolytope P := ⟨_, _, rfl⟩
  have hQ : IsPolytope Q := ⟨_, _, rfl⟩
  have key := sees (fun c' => (P - Q) c'.val) (fun _ => P - Q) (fun c' => by
      show (0:ℝ) ≤ (P - Q) c'.val
      simp only [P, Q, Pi.sub_apply, Finset.sup'_singleton, map_zero, sub_zero]
      rw [Finset.le_sup'_iff]
      rcases le_total 0 (c'.val ψ) with h | h
      · exact ⟨ψ, by simp, h⟩
      · exact ⟨-ψ, by simp, by simpa using h⟩)
    (fun _ => ⟨P, Q, hP, hQ, rfl⟩)
    (fun ε hε => Eventually.of_forall fun _ c' m' _ hm' => by
      have : 0 ≤ m' := hm'.nonneg fun _ => abs_nonneg _
      simpa using mul_nonneg hε.le this)
    (fun Z a Δ _ _ _ => by simp [h0])
  have : (P - Q) c.val = |c.val ψ| := by
    simp only [P, Q, Pi.sub_apply, Finset.sup'_singleton, map_zero, sub_zero]
    rw [Finset.sup'_insert (by simp)]
    simp [abs_eq_max_neg]
  rw [this] at key
  exact hψ (abs_eq_zero.1 key)

end ShtukaNumbersNotes

#print axioms ShtukaNumbersNotes.balance
#print axioms ShtukaNumbersNotes.val_ne_zero_of_inTube
#print axioms ShtukaNumbersNotes.no_zero_chain_in_tube
#print axioms ShtukaNumbersNotes.shtukas_num_ne_zero
