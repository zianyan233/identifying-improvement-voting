import Guarantees

/-!
# Unnormalized scores and tie-breaking

The invisible case exhibits one lottery assigning exactly 1/m to every
name at every table. This suffices for arbitrary ties. The hard profiles
have a single maximizer, so allowing tied winners cannot raise the value.
-/
noncomputable section
namespace Improvement
open Finset
variable {V : Type*} [Fintype V] [LinearOrder V]

def InSpan (K : Kernel V) (s : V → ℝ) : Prop :=
  ∃ b d c : ℝ, ∀ i, s i = b + (if i = K.first then d else 0) + c * K.col i

def shift (K : Kernel V) (s : V → ℝ) (i : V) : ℝ := s i - s K.last

theorem span_iff (K : Kernel V) (s : V → ℝ) : InSpan K s ↔ Visible K (shift K s) := by
  constructor
  · rintro ⟨b,d,c,h⟩
    refine ⟨c,fun i hi => ?_⟩
    rw [shift,h i,h K.last,if_neg hi,if_neg K.lt.ne',K.col_last]
    ring
  · rintro ⟨c,h⟩
    refine ⟨s K.last,s K.first - s K.last - c*K.col K.first,c,?_⟩
    intro i
    by_cases hi : i = K.first
    · rw [if_pos hi,hi]
      ring
    · rw [if_neg hi,add_zero]
      have h1 := h i hi
      rw [shift] at h1
      linarith only [h1]

theorem shifted_score (K : Kernel V) (s : V → ℝ) (w : Weight V) (a : V) :
    score w (shift K s) a = score w s a - mass w * s K.last := by
  simp only [score,rank,shift,total,mass,mul_sub,sum_sub_distrib,Finset.sum_mul]

theorem positional_all (K : Kernel V) (s : V → ℝ) :
    (InSpan K s ∧ ∃ A : Table V → V, ∀ w a, score w s a ≤ score w s (A (obs w K.p))) ∨
    (¬ InSpan K s ∧
      (∃ R : Table V → V → ℝ, Lottery R ∧ ∀ q a, (Fintype.card V : ℝ)*R q a = 1) ∧
      (∀ R : Table V → V → ℝ, Lottery R → ∃ w a, prob w ∧ lead s w a ∧
        (Fintype.card V : ℝ)*R (obs w K.p) a ≤ 1)) := by
  rw [span_iff]
  have hz : shift K s K.last = 0 := sub_self _
  rcases positional_classification K hz with ⟨hv,A,hA⟩|⟨hn,_,bad⟩
  · refine .inl ⟨hv,A,?_⟩
    intro w a
    have h := hA w a
    rw [shifted_score,shifted_score] at h
    linarith only [h]
  · refine .inr ⟨hn,?_,?_⟩
    · have hm : 0 < (Fintype.card V : ℝ) :=
        Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨K.first⟩)
      refine ⟨fun _ _ => (Fintype.card V : ℝ)⁻¹,⟨fun _ _ => (inv_pos.mpr hm).le,?_⟩,
        fun _ _ => mul_inv_cancel₀ hm.ne'⟩
      intro q
      rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ hm.ne']
    · intro R hR
      obtain ⟨w,a,hw,h,he⟩ := bad R hR
      refine ⟨w,a,hw,?_,he⟩
      intro b hb
      specialize h b hb
      rw [shifted_score,shifted_score] at h
      linarith only [h]

theorem two_visible (K : Kernel V) (h : Fintype.card V ≤ 2) : Visible K borda := by
  refine ⟨0,?_⟩
  intro i hi
  rw [(two_ranks K h i).resolve_left hi,zero_mul]
  exact sum_eq_zero fun j _ => if_neg (not_lt.mpr (K.greatest j))

namespace Head
variable {K : Kernel V} (H : Head K)

theorem three_visible (hm : Fintype.card V = 3) :
    Visible K borda ↔ 0 < K.p H.k H.j := by
  refine ⟨H.positive_return hm,?_⟩
  intro hp
  obtain ⟨_,hj,hk⟩ := H.three_borda hm
  refine ⟨(K.p H.k H.j)⁻¹,?_⟩
  intro i hi
  rcases (H.three_ranks hm i).resolve_left hi with e|e
  · rw [e,hj,H.col_two,H.no_tail hm,sum_empty,add_zero,inv_mul_cancel₀ hp.ne']
  · rw [e,hk,H.col_three,H.no_tail hm,sum_empty,mul_zero]

end Head
end Improvement
