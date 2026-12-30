import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.WalshProjection
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.CellPairSum

/-! Weighted BSC energy of the actual output law and the resulting
finite-block loss for the repaired cell input. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge InfoTheory.Known.Operational
noncomputable section
variable {T : ℕ}

def energy (P : ProbDist (Words T)) (x : ℝ) :=
  walshWeight univ (centeredCoef P) x

lemma bsc_coeff (P : ProbDist (Words T)) (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1)
    (s : Finset (Fin T)) :
    centeredCoef (noisy P p hp hu) s = (1-2*p)^s.card * centeredCoef P s := by
  by_cases h : s = ∅
  · simp [centeredCoef,h]
  simp only [centeredCoef,ite_eq_right h]
  unfold walshCoef cellCharacter
  rw [bsc_character]
  simp only [prod_mul_distrib,prod_const,av_scale]

lemma bsc_energy (P : ProbDist (Words T)) (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) (c : ℝ) :
    energy (noisy P p hp hu) c = energy P (c*(1-2*p)^2) := by
  unfold energy walshWeight
  refine sum_congr rfl fun s _ => ?_
  rw [bsc_coeff, mul_pow,← pow_mul,mul_comm s.card,pow_mul,← mul_assoc,← mul_pow]

theorem bsc_energy_loss (P : ProbDist (Words T)) (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) :
    let t := (1-2*p)^2
    T*(Real.log 2-Real.binEntropy p) - blockNats (bsc p hp hu) P ≤
      energy P t/2 + Real.sqrt (energy P t) * energy P (3*t) / 2 := by
  intro t
  rw [bsc_block_loss]
  have h := (full_walsh_KL (noisy P p hp hu)).2
  change _ ≤ energy (noisy P p hp hu) 1/2 +
    Real.sqrt (energy (noisy P p hp hu) 1) * energy (noisy P p hp hu) 3/2 at h
  rwa [bsc_energy,bsc_energy,one_mul] at h

lemma cell_single_cost (n T : ℕ) (x : ℝ) :
    ∑ s : Finset (Fin T) with s.card = 1, x^s.card * (centeredCoef (cellLaw n T) s)^2 =
      (T:ℝ)*x/(4*((n:ℝ)+1)^2) := by
  have he : (univ : Finset (Finset (Fin T))).filter (fun s => s.card = 1) =
      (univ : Finset (Fin T)).image (fun i => ({i} : Finset (Fin T))) := by
    ext s
    simp [card_eq_one,eq_comm]
  rw [he,sum_image (by intro i _ j _ h; simpa using h)]
  have h (i : Fin T) :
      centeredCoef (cellLaw n T) {i} = 1/(2*((n:ℝ)+1)) := by
    have hi := cell_single n T i.val i.isLt
    simp only [centeredCoef,singleton_ne_empty,ite_false]
    unfold walshCoef cellCharacter
    simpa [bitAt] using hi
  simp only [card_singleton,pow_one,h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp <;> ring

lemma cell_pair_cost (n T : ℕ) (x : ℝ) :
    ∑ s : Finset (Fin T) with s.card = 2, x^s.card * (centeredCoef (cellLaw n T) s)^2 ≤
      x^2*((T:ℝ)*(n+1)/3 + (T:ℝ)^2/(4*((n:ℝ)+1)^3)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cell_pair_sum n T) (sq_nonneg x))
  rw [mul_sum]
  refine sum_le_sum fun s hs => ?_
  have he := (mem_filter.mp hs).2
  have hn : s ≠ ∅ := by intro h; simp [h] at he
  simp only [he,centeredCoef,ite_eq_right hn]
  exact le_rfl

def cellQ (n T : ℕ) (c t : ℝ) :=
  c*T*t/(4*((n:ℝ)+1)^2) + c^2*t^2*((T:ℝ)*(n+1)/3 + (T:ℝ)^2/(4*((n:ℝ)+1)^3)) +
  (2*c^3*(T:ℝ)^2*(n+1)*t^3 + c^3*(T:ℝ)^3*t^3/(8*((n:ℝ)+1)^4))

theorem cell_energy (n T : ℕ) {c t : ℝ} (hc : 1 ≤ c) (ht : 0 ≤ t) (hct : c*T*t ≤ 1) :
    energy (cellLaw n T) (c*t) ≤ cellQ n T c t := by
  classical
  let f := fun s : Finset (Fin T) => (c*t)^s.card * (centeredCoef (cellLaw n T) s)^2
  have he : energy (cellLaw n T) (c*t) =
      (∑ s : Finset (Fin T) with s.card = 1, f s) +
      (∑ s : Finset (Fin T) with s.card = 2, f s) +
      ∑ s : Finset (Fin T) with 3 ≤ s.card, (c*t)^s.card * (cellMoment n s)^2 := by
    unfold energy walshWeight
    rw [powerset_univ,sum_filter,sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    by_cases hs : s = ∅
    · simp [hs,centeredCoef,f]
    have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr hs)
    unfold f
    split_ifs <;> first | omega | simp [centeredCoef,hs,cellMoment,walshCoef]
  rw [he]
  refine (add_le_add (add_le_add (cell_single_cost n T (c*t)).le (cell_pair_cost n T (c*t)))
    (cell_tail n T hc ht hct)).trans_eq ?_
  unfold cellQ
  ring

theorem bsc_cell_loss (n T : ℕ) (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1)
    (ht : 3*(T:ℝ)*(1-2*p)^2 ≤ 1) :
    let t := (1-2*p)^2
    T*(Real.log 2-Real.binEntropy p) - blockNats (bsc p hp hu) (cellLaw n T) ≤
      cellQ n T 1 t/2 + Real.sqrt (cellQ n T 1 t)*cellQ n T 3 t/2 := by
  intro t
  have h1 : energy (cellLaw n T) t ≤ cellQ n T 1 t := by
    have h := cell_energy n T (le_refl (1:ℝ)) (sq_nonneg (1-2*p)) (by linarith)
    rwa [one_mul] at h
  have h3 := cell_energy n T (by norm_num : (1:ℝ) ≤ 3) (sq_nonneg (1-2*p)) ht
  have hn : 0 ≤ energy (cellLaw n T) (3*t) :=
    walshWeight_nonneg _ _ (mul_nonneg (by norm_num) (sq_nonneg _))
  exact (bsc_energy_loss (cellLaw n T) p hp hu).trans
    (add_le_add (div_le_div_of_nonneg_right h1 (by norm_num))
      (div_le_div_of_nonneg_right (mul_le_mul (Real.sqrt_le_sqrt h1) h3 hn
        (Real.sqrt_nonneg _)) (by norm_num)))

end
run_cmd do
  for result in #[``bsc_coeff, ``bsc_energy, ``bsc_energy_loss, ``cell_single_cost,
      ``cell_pair_cost, ``cell_energy, ``bsc_cell_loss] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
