import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Face

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
open Set Real
open scoped Classical

namespace Gibbs
variable {U V Q : Type} [Fintype U] [Fintype V] [Nonempty V]

def supported (p z : U → ℝ) := ∀ i, 0 < p i → 0 < z i

def variational (p z : U → ℝ) := ∑ i, p i * (log (z i) - log (p i))

lemma upper {p z : U → ℝ} (hp : p ∈ stdSimplex ℝ U) (hz : ∀ i, 0 ≤ z i)
    (hs : supported p z) : exp (variational p z) ≤ ∑ i, z i := by
  let c := variational p z
  have h (i : U) : p i * (log (z i) - log (p i)) - p i*c ≤ z i / exp c - p i := by
    rcases (hp.1 i).eq_or_lt with e|e
    · simp [← e,div_nonneg (hz i) (exp_pos c).le]
    have hu := log_le_sub_one_of_pos (div_pos (hs i e) (mul_pos e (exp_pos c)))
    rw [log_div (hs i e).ne' (by positivity),log_mul e.ne' (exp_pos c).ne',log_exp] at hu
    have hv := mul_le_mul_of_nonneg_left hu e.le
    have he : p i * (z i / (p i * exp c)) = z i / exp c := by field_simp
    rw [mul_sub (p i) (z i / _),he] at hv
    linarith only [hv]
  have hu := Finset.sum_le_sum (s:=Finset.univ) fun i _ => h i
  simp only [Finset.sum_sub_distrib,← Finset.sum_mul,hp.2,one_mul,← Finset.sum_div] at hu
  change c-c ≤ (∑ i, z i) / exp c - 1 at hu
  exact (one_le_div (exp_pos c)).mp (by linarith)

lemma lower {z : U → ℝ} {G : ℝ} (hz : ∀ i, 0 ≤ z i)
    (h : ∀ p ∈ stdSimplex ℝ U, supported p z → variational p z ≤ G) :
    ∑ i, z i ≤ exp G := by
  let c := ∑ i, z i
  rcases le_or_gt c 0 with he|he
  · exact he.trans (exp_pos _).le
  let p : U → ℝ := fun i => z i/c
  have hp : p ∈ stdSimplex ℝ U :=
    ⟨fun i => div_nonneg (hz i) he.le,by
      unfold p
      rw [← Finset.sum_div]
      exact div_self he.ne'⟩
  have hs : supported p z := by
    intro i hi
    rcases (hz i).eq_or_lt with e|e
    · simp [p,← e] at hi
    exact e
  have hu (i : U) : p i * (log (z i) - log (p i)) = p i * log c := by
    rcases (hp.1 i).eq_or_lt with e|e
    · simp [← e]
    unfold p
    rw [log_div (hs i e).ne' he.ne']
    ring
  have hb := h p hp hs
  simp only [variational,hu,← Finset.sum_mul,hp.2,one_mul] at hb
  exact (log_le_iff_le_exp he).mp hb

def pick (z : Q → U → V → ℝ) (q : Q) (i : U) :=
  Finset.univ.sup' Finset.univ_nonempty (z q i)

/-- The quantum inputs are Klein's inequality for supported labels and equality
at the mixture. Unsupported labels have exponential score zero. -/
theorem formula (z : Q → U → V → ℝ) (F : (U → V) → (U → ℝ) → ℝ) (G : ℝ)
    (hz : ∀ q i j, 0 ≤ z q i j)
    (hk : ∀ g p q, p ∈ stdSimplex ℝ U → supported p (fun i => z q i (g i)) →
      variational p (fun i => z q i (g i)) ≤ F g p)
    (he : ∀ g p, p ∈ stdSimplex ℝ U → ∃ q, supported p (fun i => z q i (g i)) ∧
      F g p = variational p (fun i => z q i (g i)))
    (hG : IsGreatest {v | ∃ g p, p ∈ stdSimplex ℝ U ∧ F g p = v} G) :
    IsGreatest (Set.range fun q => ∑ i, pick z q i) (exp G) := by
  have hb (q : Q) : ∑ i, pick z q i ≤ exp G := by
    choose g hg using fun i => Finset.exists_mem_eq_sup' Finset.univ_nonempty (z q i)
    have hh (i : U) : pick z q i = z q i (g i) := (hg i).2
    simp_rw [hh]
    exact lower (fun i => hz _ _ _) (fun p hp hs =>
      (hk g p q hp hs).trans (hG.2 ⟨g,p,hp,rfl⟩))
  refine ⟨?_,?_⟩
  · obtain ⟨g,p,hp,hh⟩ := hG.1
    obtain ⟨q,hs,hv⟩ := he g p hp
    refine ⟨q,le_antisymm (hb q) ?_⟩
    rw [← hh,hv]
    exact (upper hp (fun i => hz _ _ _) hs).trans
      (Finset.sum_le_sum fun i _ => Finset.le_sup' (z q i) (Finset.mem_univ (g i)))
  rintro _ ⟨q,rfl⟩
  exact hb q

end Gibbs

open Lean in
run_cmd do
  for n in #[``Gibbs.formula] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality
end
