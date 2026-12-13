import Feedback

/-!
# Alternating triples

The signed six-ballot calculation is an identity for any rank matrix,
including *every* query involving candidates outside the triple.
-/
noncomputable section
namespace Improvement
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] [LinearOrder V]

structure Names (V : Type*) where
  a : V
  b : V
  d : V
  ab : a ≠ b
  ad : a ≠ d
  bd : b ≠ d

structure Slots (V : Type*) [LinearOrder V] where
  i : V
  j : V
  k : V
  ij : i < j
  jk : j < k

def Names.sign (T : Names V) (u v : V) : ℝ :=
  if (u = T.b ∧ v = T.a) ∨ (u = T.d ∧ v = T.b) ∨ (u = T.a ∧ v = T.d) then 1
  else if (u = T.a ∧ v = T.b) ∨ (u = T.b ∧ v = T.d) ∨ (u = T.d ∧ v = T.a)
    then -1 else 0

def coef (p : Table V) (i j k : V) : ℝ :=
  p j i + p k j + p i k - p i j - p j k - p k i

def Slots.c (S : Slots V) (K : Kernel V) : ℝ :=
  K.p S.j S.i + K.p S.k S.j - K.p S.k S.i

omit [Fintype V] in
theorem place (T : Names V) (S : Slots V) :
    ∃ σ : Ballot V, σ T.a = S.i ∧ σ T.b = S.j ∧ σ T.d = S.k := by
  let e := Equiv.swap T.a S.i
  have he : e T.a = S.i := Equiv.swap_apply_left _ _
  have hi : S.i ≠ e T.b := he ▸ e.injective.ne T.ab
  let f := e.trans (Equiv.swap (e T.b) S.j)
  have fa : f T.a = S.i := by
    change Equiv.swap (e T.b) S.j (e T.a) = S.i
    rw [he,Equiv.swap_apply_of_ne_of_ne hi S.ij.ne]
  have fb : f T.b = S.j := Equiv.swap_apply_left _ _
  have fid : S.i ≠ f T.d := fa ▸ f.injective.ne T.ad
  have fjd : S.j ≠ f T.d := fb ▸ f.injective.ne T.bd
  refine ⟨f.trans (Equiv.swap (f T.d) S.k),?_,?_,Equiv.swap_apply_left _ _⟩
  · rw [Equiv.trans_apply,fa,Equiv.swap_apply_of_ne_of_ne fid (S.ij.trans S.jk).ne]
  · rw [Equiv.trans_apply,fb,Equiv.swap_apply_of_ne_of_ne fjd S.jk.ne]

def atom (σ : Ballot V) : Weight V := fun τ => if τ = σ then 1 else 0

theorem eval_atom (σ : Ballot V) (X : Weight V) : total (atom σ) X = X σ := by
  simp [total,atom,ite_mul]

def alternating (T : Names V) (σ : Ballot V) : Weight V :=
  atom σ +
  atom (((Equiv.swap T.a T.b).trans (Equiv.swap T.a T.d)).trans σ) +
  atom (((Equiv.swap T.a T.d).trans (Equiv.swap T.a T.b)).trans σ) -
  atom ((Equiv.swap T.a T.b).trans σ) -
  atom ((Equiv.swap T.b T.d).trans σ) -
  atom ((Equiv.swap T.a T.d).trans σ)

theorem alternating_entry (T : Names V) (σ : Ballot V) (p : Table V) (u v : V) :
    obs (alternating T σ) p u v = coef p (σ T.a) (σ T.b) (σ T.d) * T.sign u v := by
  have casesOf (x : V) : x = T.a ∨ x = T.b ∨ x = T.d ∨
      (x ≠ T.a ∧ x ≠ T.b ∧ x ≠ T.d) := by
    by_cases ha : x = T.a
    · exact .inl ha
    by_cases hb : x = T.b
    · exact .inr (.inl hb)
    by_cases hd : x = T.d
    · exact .inr (.inr (.inl hd))
    exact .inr (.inr (.inr ⟨ha,hb,hd⟩))
  simp only [obs,alternating,total_plus,total_minus,eval_atom,item,Equiv.trans_apply]
  rcases casesOf u with rfl|rfl|rfl|⟨ua,ub,ud⟩ <;>
    rcases casesOf v with rfl|rfl|rfl|⟨va,vb,vd⟩ <;>
    simp [coef,Names.sign,Equiv.swap_apply_def,T.ab,T.ab.symm,T.ad,T.ad.symm,T.bd,T.bd.symm, *] <;>
    ring

theorem triple (T : Names V) (S : Slots V) (K : Kernel V) :
    ∃ z : Weight V, (∀ u v, obs z K.p u v = S.c K * T.sign u v) ∧
      ∀ u v, obs z ahead u v = T.sign u v := by
  obtain ⟨σ,ha,hb,hd⟩ := place T S
  refine ⟨alternating T σ,?_,?_⟩
  · intro u v
    rw [alternating_entry,ha,hb,hd]
    simp [coef,Slots.c,K.above _ _ S.ij,K.above _ _ S.jk,K.above _ _ (S.ij.trans S.jk)]
  · intro u v
    rw [alternating_entry,ha,hb,hd]
    have h : coef ahead S.i S.j S.k = 1 := by
      simp [coef,ahead,S.ij,S.jk,S.ij.trans S.jk,not_lt.mpr S.ij.le,not_lt.mpr S.jk.le,
        not_lt.mpr (S.ij.trans S.jk).le]
    rw [h,one_mul]

def Gap (K : Kernel V) : Prop := ∃ S U : Slots V, U.c K < S.c K

theorem cycle_direction (K : Kernel V) (h : Gap K) (T : Names V) :
    ∃ z : Weight V, (∀ u v, obs z K.p u v = 0) ∧ ∀ u v, obs z ahead u v = T.sign u v := by
  obtain ⟨S,U,hs⟩ := h
  obtain ⟨x,fx,gx⟩ := triple T S K
  obtain ⟨y,fy,gy⟩ := triple T U K
  refine ⟨scale (S.c K - U.c K)⁻¹ (scale (S.c K) y - scale (U.c K) x),?_,?_⟩
  · intro u v
    specialize fx u v
    specialize fy u v
    simp only [obs,total_scale,total_minus] at fx fy ⊢
    rw [fx,fy]
    ring
  · intro u v
    specialize gx u v
    specialize gy u v
    simp only [obs,total_scale,total_minus] at gx gy ⊢
    rw [gx,gy,← sub_mul,← mul_assoc,inv_mul_cancel₀ (sub_pos.mpr hs).ne',one_mul]

end Improvement
