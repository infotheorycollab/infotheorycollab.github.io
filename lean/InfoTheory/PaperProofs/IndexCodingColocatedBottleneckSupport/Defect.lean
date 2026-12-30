import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Coloring
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Concatenate
import Mathlib.Analysis.Subadditive
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.Known.Certificates.IndexCodingSingleLetter
variable {n t u m : ℕ} {G : IndexCodingInstance n} {A B : Type}

def deficit (G : IndexCodingInstance n) (t : ℕ) : ℝ :=
  n*(t:ℝ) - log2 (alpha G t)

theorem alpha_pos (G : IndexCodingInstance n) (t : ℕ) : 0 < (alpha G t : ℝ) :=
  Nat.cast_pos.mpr (independence_pos G _)

theorem alpha_cap (G : IndexCodingInstance n) (t : ℕ) : alpha G t ≤ 2^(n*t) :=
  (card_le_univ (maximumSet G (Word t))).trans_eq (tuple_card n t)

theorem bits_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log2 (x*y) = log2 x + log2 y := by
  unfold log2
  rw [Real.log_mul hx.ne' hy.ne',add_div]

theorem deficit_subadditive (G : IndexCodingInstance n) : Subadditive (deficit G) := by
  intro t u
  have h := log2_le_log2 (mul_pos (alpha_pos G t) (alpha_pos G u))
    (by exact_mod_cast alpha_mul G t u : (alpha G t:ℝ)*alpha G u ≤ alpha G (t+u))
  rw [bits_mul (alpha_pos G t) (alpha_pos G u)] at h
  simp only [deficit,Nat.cast_add]
  linarith

theorem deficit_bdd (G : IndexCodingInstance n) :
    BddBelow (Set.range fun t : ℕ => deficit G t / t) := by
  refine ⟨0,?_⟩
  rintro _ ⟨t,rfl⟩
  have hh := log2_le_log2 (alpha_pos G t) ((Nat.cast_le (α := ℝ)).mpr (alpha_cap G t))
  rw [Nat.cast_pow,Nat.cast_ofNat,log2_two_pow,Nat.cast_mul] at hh
  exact div_nonneg (sub_nonneg.mpr hh) (by positivity)

theorem limit_lower (G : IndexCodingInstance n) :
    (deficit_subadditive G).lim ≤ indexCodingBroadcastRate G := by
  apply le_csInf (betaSet_nonempty G)
  rintro _ ⟨t,m,ht,hm,f,d,hs,hd,rfl⟩
  have hf : Separates G f := by
    intro i x y he hv
    exact (hd x i).symm.trans ((hs i (f x) x y hv).trans (by rw [he,hd]))
  have hc := hf.count
  rw [Fintype.card_fin] at hc
  change Fintype.card (TupleOf n t) ≤ alpha G t * m at hc
  rw [tuple_card] at hc
  have hh := log2_le_log2 (by positivity : 0 < ((2^(n*t):ℕ):ℝ)) (Nat.cast_le.mpr hc)
  rw [Nat.cast_pow,Nat.cast_ofNat,log2_two_pow,Nat.cast_mul,Nat.cast_mul,
    bits_mul (alpha_pos G t) (by positivity)] at hh
  apply le_trans ((deficit_subadditive G).lim_le_div (deficit_bdd G) ht.ne')
  exact div_le_div_of_nonneg_right (by unfold deficit; linarith) (by positivity)

open Lean in
run_cmd do
  for n in #[``deficit, ``alpha_pos, ``alpha_cap, ``bits_mul, ``deficit_subadditive, ``deficit_bdd, ``limit_lower] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
