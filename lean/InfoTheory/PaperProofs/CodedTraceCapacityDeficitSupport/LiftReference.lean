import InfoTheory.PaperProofs.CodedTraceCapacityDeficitSupport.Histogram

/-! Lift a multiset reference by uniform ordering. This keeps both
information radii unchanged on the full ordered trace channel. -/
namespace InfoTheory.PaperProofs.CodedTraceCapacityDeficit
open InfoTheory.Bridge InfoTheory.Solutions.DnaStorageUnorderedChannel Classical
noncomputable section

variable {Y Z : Type} [Fintype Y] [Fintype Z]

private theorem sum_fiber (f : Y → Z) (hf : Function.Surjective f) (Q : ProbDist Z) (z : Z) :
    (∑ y, if f y = z then Q.pmf (f y) / (Fintype.card {i // f i = f y} : ℝ) else 0) =
      Q.pmf z := by
  obtain ⟨y,hy⟩ := hf z
  have hn : Nonempty {i // f i = z} := ⟨⟨y,hy⟩⟩
  have he (i : Y) : (if f i = z then Q.pmf (f i) / (Fintype.card {j // f j = f i} : ℝ)
      else 0) = (if f i = z then Q.pmf z / (Fintype.card {j // f j = z} : ℝ) else 0) := by
    by_cases h : f i = z <;> simp [h]
  simp_rw [he]
  rw [← Finset.sum_filter, Finset.sum_const,nsmul_eq_mul,Fintype.card_subtype]
  have hp : 0 < (Finset.univ.filter (fun i => f i = z)).card :=
    Finset.card_pos.mpr ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩⟩
  field_simp

def liftUniform (f : Y → Z) (hf : Function.Surjective f) (Q : ProbDist Z) : ProbDist Y where
  pmf y := Q.pmf (f y) / (Fintype.card {i // f i = f y} : ℝ)
  nonneg _ := div_nonneg (Q.nonneg _) (Nat.cast_nonneg _)
  sum_one := by
    have h := Q.sum_one
    conv at h => lhs; arg 2; ext z; rw [← sum_fiber f hf Q z]
    rw [Finset.sum_comm] at h
    simpa using h

theorem liftUniform_map (f : Y → Z) (hf : Function.Surjective f) (Q : ProbDist Z) :
    (liftUniform f hf Q).map f = Q := by
  have ext {A B : ProbDist Z} (hh : ∀ z, A.pmf z = B.pmf z) : A = B := by
    cases A; cases B; congr; exact funext hh
  exact ext (sum_fiber f hf Q)

theorem liftUniform_fibers (f : Y → Z) (hf : Function.Surjective f) (Q : ProbDist Z) :
    OnFibers f (liftUniform f hf Q) := by
  intro i j hij
  simp [liftUniform,hij]

theorem liftUniform_absCont (f : Y → Z) (hf : Function.Surjective f) (Q : ProbDist Z)
    (P : ProbDist Y) (hp : OnFibers f P) (hac : AbsCont (P.map f) Q) :
    AbsCont P (liftUniform f hf Q) := by
  intro y hy
  have hn : Nonempty {i // f i = f y} := ⟨⟨y,rfl⟩⟩
  have hc : (Fintype.card {i // f i = f y} : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  change Q.pmf (f y) / (Fintype.card {i // f i = f y}:ℝ) = 0 at hy
  have hz := hac (f y) ((div_eq_zero_iff.mp hy).resolve_right hc)
  rw [mass_on_fiber _ _ hp] at hz
  exact (mul_eq_zero.mp hz).resolve_left hc

theorem bag_surj (m T : ℕ) : Function.Surjective (@bag m T) := by
  rintro ⟨_,y,rfl⟩
  exact ⟨y,rfl⟩

def orderedReference {m T : ℕ} (Q : ProbDist (TraceBags m T)) :=
  liftUniform bag (bag_surj m T) Q

theorem ordered_radii {m T : ℕ} (Q : ProbDist (TraceBags m T)) (w : Fin m → Bool)
    (α : ℝ) (h : AbsCont (dmcRow (halfBagChannel m T) w) Q) :
    let W := halfChannel m T
    let R := orderedReference Q
    AbsCont (dmcRow W w) R ∧
      klDivergence (dmcRow W w) R = klDivergence (dmcRow (halfBagChannel m T) w) Q ∧
      renyiRow W R α w = renyiRow (halfBagChannel m T) Q α w := by
  intro W R
  have hW : ∀ i, OnFibers bag (dmcRow W i) := trace_fibers _ _ _ _ _
  have hR : OnFibers bag R := liftUniform_fibers _ _ _
  have hr : R.map bag = Q := liftUniform_map _ _ _
  refine ⟨liftUniform_absCont _ (bag_surj m T) Q _ (hW w) h,?_,?_⟩
  · have he := kl_compressed _ _ _ (hW w) hR
    rw [hr] at he
    exact he.symm
  · have he := renyi_compressed W bag R hW hR α w
    rw [hr] at he
    exact he.symm

theorem moment_as_row {X : Type} [Fintype X] (W : DMC X Y) (Q : ProbDist Y)
    (w : X) (h : AbsCont (dmcRow W w) Q) {s : ℝ} (hs : 0 < s) :
    renyiMoment W Q (1+s) w = ∑ y, W.trans w y * (W.trans w y / Q.pmf y)^s := by
  apply Finset.sum_congr rfl
  intro y _
  by_cases hp : W.trans w y = 0
  · simp [hp,Real.zero_rpow (by linarith : 1+s ≠ 0)]
  have hq : 0 < Q.pmf y := (Q.nonneg y).lt_of_ne (fun e => hp (h y e.symm))
  have hu := (W.nonneg w y).lt_of_ne (Ne.symm hp)
  rw [Real.rpow_add (div_pos hu hq),Real.rpow_one,← mul_assoc,mul_div_cancel₀ _ hq.ne']

end
end InfoTheory.PaperProofs.CodedTraceCapacityDeficit

open Lean InfoTheory.PaperProofs.CodedTraceCapacityDeficit in
run_cmd do
  for result in [``liftUniform_map,``liftUniform_fibers,``liftUniform_absCont,
      ``bag_surj,``ordered_radii,``moment_as_row] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
