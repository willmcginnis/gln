import Interfaces
set_option maxHeartbeats 6000000
namespace Height11

theorem two_good_relative {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (good : Finset G) (k : G) (h : Fintype.card G < 2*good.card) :
    ∃ a ∈ good, a*k ∈ good := by
  let other := good.image (fun a => a*k)
  have hc : other.card = good.card := Finset.card_image_of_injective _ (fun a b e => mul_right_cancel e)
  by_contra! no
  have hd : Disjoint good other := by
    refine Finset.disjoint_left.2 ?_
    intro x hx hy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
    exact no a ha hx
  have hcard := Finset.card_le_univ (good ∪ other)
  rw [Finset.card_union_of_disjoint hd,hc] at hcard
  omega

theorem conjugation_preserves_depth {R : Type*} [Ring R]
    (a : Rˣ) (x : R) (n : ℕ) :
    (∃ d : R, (a:R)*x*(↑a⁻¹:R)=n • d) ↔ ∃ d : R, x=n • d := by
  constructor
  · rintro ⟨d,e⟩
    refine ⟨(↑a⁻¹:R)*d*(a:R),?_⟩
    calc
      x = (↑a⁻¹:R)*((a:R)*x*(↑a⁻¹:R))*(a:R) := by simp [mul_assoc]
      _ = _ := by rw [e,mul_smul_comm,smul_mul_assoc]
  · rintro ⟨d,rfl⟩
    exact ⟨(a:R)*d*(↑a⁻¹:R),by rw [mul_smul_comm,smul_mul_assoc]⟩

#print axioms two_good_relative
#print axioms conjugation_preserves_depth
end Height11
