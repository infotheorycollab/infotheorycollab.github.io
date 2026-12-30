import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaAndLocal
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaStationarity
import Mathlib.Analysis.Convex.Jensen

/-! # Exact one-letter concave-envelope contact identities -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory
open InfoTheory.Known.Operational (marginalFst)

def oneBitPrior (t : ℝ) (h : t ∈ Set.Icc (0 : ℝ) 1) : ProbDist (BoolVec 1) :=
  prodBern (fun _ => t) (fun _ => h.1) (fun _ => h.2)

lemma oneBitPrior_pmf (t : ℝ) (h : t ∈ Set.Icc (0 : ℝ) 1) (x : BoolVec 1) :
    (oneBitPrior t h).pmf x = if x 0 then t else 1 - t := by
  simp [oneBitPrior, prodBern]

private lemma mass_in_unit {X : Type*} [Fintype X] (p : ProbDist X) (x : X) :
    p.pmf x ∈ Set.Icc (0 : ℝ) 1 := ⟨p.nonneg x, Bridge.pmf_le_one p x⟩

/-- A function on one-bit words has exactly two summands in its full sum. -/
lemma oneBit_sum (f : BoolVec 1 → ℝ) :
    ∑ x : BoolVec 1, f x = f (fun _ => false) + f (fun _ => true) := by
  classical
  let e : BoolVec 1 ≃ Bool := Equiv.funUnique (Fin 1) Bool
  rw [Fintype.sum_equiv e f (fun b => f (fun _ => b)) (fun x => by
    congr 1
    funext i
    fin_cases i
    rfl)]
  simp [add_comm]

/-- A one-bit law is determined by its mass on input one. -/
theorem oneBitPrior_eq_of_mass (p : ProbDist (BoolVec 1)) :
    p = oneBitPrior (p.pmf (fun _ => true)) (mass_in_unit p (fun _ => true)) := by
  have hSum : p.pmf (fun _ => false) + p.pmf (fun _ => true) = 1 := by
    simpa only [oneBit_sum] using p.sum_one
  refine probDist_eq_of_pmf_eq fun x => ?_
  rw [oneBitPrior_pmf]
  have hx : x = fun _ => x 0 := by
    funext i
    fin_cases i
    rfl
  cases hb : x 0
  · have he : x = fun _ => false := by simpa only [hb] using hx
    simp only [he, Bool.false_eq_true, ite_false]
    linarith only [hSum]
  · have he : x = fun _ => true := by simpa only [hb] using hx
    simp only [he, ite_true]

/-- The numeric prior used at the center is exactly the finite uniform law. -/
theorem oneBitPrior_half :
    oneBitPrior (1 / 2) (by norm_num) = (ProbDist.uniform : ProbDist (BoolVec 1)) := by
  refine probDist_eq_of_pmf_eq fun x => ?_
  rw [oneBitPrior_pmf]
  cases h : x 0 <;> norm_num [h, ProbDist.uniform, Fintype.card_fun]

/-- Reflecting the input replaces the one-bit prior by its complementary mass. -/
theorem oneBit_complement_mass (p : ProbDist (BoolVec 1)) :
    (p.map (tauBoolVecEquiv 1).symm).pmf (fun _ => true) = 1 - p.pmf (fun _ => true) := by
  classical
  have hSum : p.pmf (fun _ => false) + p.pmf (fun _ => true) = 1 := by
    simpa only [oneBit_sum] using p.sum_one
  have hFalse : (tauBoolVecEquiv 1).symm (fun _ => false) = fun _ => true := rfl
  have hTrue : (tauBoolVecEquiv 1).symm (fun _ => true) = fun _ => false := rfl
  have hne : (fun _ => false : BoolVec 1) ≠ fun _ => true := by
    intro h
    cases congrFun h 0
  unfold ProbDist.map
  dsimp only
  rw [oneBit_sum]
  simp only [hFalse, hTrue, ite_true, ite_eq_right hne, add_zero]
  linarith only [hSum]

/-- The scalar function appearing in the exact root system is the mutual information
of the same finite auxiliary law and the same one-bit prior. -/
theorem auxiliaryInfo_eq_dmc (g₀ g₁ : ℝ) (h₀ : g₀ ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : g₁ ∈ Set.Icc (0 : ℝ) 1) (p : ProbDist (BoolVec 1)) :
    auxiliaryInfo g₀ g₁ (p.pmf (fun _ => true)) = (oneBitBinaryAux g₀ g₁ h₀ h₁).mutualInfo p :=
  (oneBitBinaryAux_mutualInfo_eq g₀ g₁ h₀ h₁ p).symm

/-- The auxiliary's Blackwell reflection evaluates at the complementary input mass. -/
theorem auxiliaryInfo_eq_reflected_blackwellMI (g₀ g₁ : ℝ)
    (h₀ : g₀ ∈ Set.Icc (0 : ℝ) 1) (h₁ : g₁ ∈ Set.Icc (0 : ℝ) 1)
    (p : ProbDist (BoolVec 1)) :
    blackwellMI ((dmcToBlackwellMeasure (oneBitBinaryAux g₀ g₁ h₀ h₁)).reindex (tauBoolVecEquiv 1)) p =
      auxiliaryInfo g₀ g₁ (1 - p.pmf (fun _ => true)) := by
  rw [blackwellMI_reindex, blackwellMI_dmcToBlackwellMeasure, ← auxiliaryInfo_eq_dmc, oneBit_complement_mass]

/-- The exact symmetric auxiliary curve is invariant under input complementation. -/
theorem auxiliaryInfo_symmetric_prior (a t : ℝ) :
    auxiliaryInfo a (1 - a) (1 - t) = auxiliaryInfo a (1 - a) t := by
  unfold auxiliaryInfo
  rw [← Known.binaryEntropy_symm a, show (1 - (1 - t)) * a + (1 - t) * (1 - a) =
    1 - ((1 - t) * a + t * (1 - a)) by ring,
    ← Known.binaryEntropy_symm ((1 - t) * a + t * (1 - a))]
  ring

/-- The exact left-receiver curve in the same root system is the mutual information
of the BSSC Z-channel, with the finite output labels used by the converse. -/
theorem leftReceiverInfo_eq_dmc (p : ProbDist (BoolVec 1)) :
    leftReceiverInfo (p.pmf (fun _ => true)) =
      (oneBitBinaryAux 1 (1 / 2) (by norm_num) (by norm_num)).mutualInfo p := by
  rw [← auxiliaryInfo_eq_dmc]
  let t := p.pmf (fun _ => true)
  change leftReceiverInfo t = auxiliaryInfo 1 (1 / 2) t
  have hOne : binaryEntropy 1 = 0 := by norm_num [binaryEntropy, negPLogP, log2]
  unfold leftReceiverInfo auxiliaryInfo
  rw [hOne, Known.binaryEntropy_half, show (1 - t) * 1 + t * (1 / 2) = 1 - t / 2 by ring,
    ← Known.binaryEntropy_symm (t / 2)]
  ring

/-- The scalar curve in the certificate also represents the actual left marginal
of the power channel used by the global Blackwell minorant. -/
theorem leftReceiverInfo_eq_bssc_power (p : ProbDist (BoolVec 1)) :
    leftReceiverInfo (p.pmf (fun _ => true)) =
      (marginalFst (bcPower binarySkewSymmetricBC 1)).mutualInfo p := by
  let t := p.pmf (fun _ => true)
  have ht := mass_in_unit p (fun _ => true)
  have hp : p = oneBitPrior t ht := oneBitPrior_eq_of_mass p
  have hy := bssc_y_mi_prodBern (fun _ : Fin 1 => t) (fun _ => ht.1) (fun _ => ht.2)
  rw [Fin.sum_univ_one] at hy
  change (marginalFst (bcPower binarySkewSymmetricBC 1)).mutualInfo (oneBitPrior t ht) = f_a (1 / 2) t at hy
  change leftReceiverInfo t = _
  rw [hp, hy]
  unfold leftReceiverInfo f_a
  rw [Known.binaryEntropy_half, mul_one, show (1 / 2 : ℝ) * t = t / 2 by ring]

/-- A concave majorant on one probability coordinate is a valid upper bound for
the envelope on the full finite simplex. -/
theorem concaveEnv_le_of_scalar_majorant {X : Type*} [Fintype X]
    (f : ProbDist X → ℝ) (M : ℝ → ℝ) (x : X)
    (hConc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) M)
    (hMajor : ∀ p, f p ≤ M (p.pmf x)) (p : ProbDist X) :
    concaveEnv f p ≤ M (p.pmf x) := by
  apply concaveEnv_le_of_concave (g := fun q => M (q.pmf x)) ?_ hMajor
  intro r w q q₀ hPos hSum hMean
  have hJensen := hConc.le_map_sum (t := Finset.univ) (w := w) (p := fun j => (q j).pmf x)
    (fun j _ => hPos j) hSum (fun j _ => mass_in_unit (q j) x)
  simp only [smul_eq_mul] at hJensen
  rwa [hMean x] at hJensen

/-- With a global concave majorant and two contact points, a chord attains the exact
binary-input envelope whenever the majorant equals that chord at the target prior. -/
theorem oneBit_envelope_eq_of_chord (f M : ℝ → ℝ)
    (hf : BddAbove (Set.range (fun q : ProbDist (BoolVec 1) => f (q.pmf (fun _ => true)))))
    (hConc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) M)
    (hMajor : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≤ M t)
    {t₀ t₁ a : ℝ} (h₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) (h₁ : t₁ ∈ Set.Icc (0 : ℝ) 1)
    (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hChord : M ((1 - a) * t₀ + a * t₁) = (1 - a) * f t₀ + a * f t₁)
    (p : ProbDist (BoolVec 1)) (hp : p = oneBitPrior ((1 - a) * t₀ + a * t₁)
      ((convex_Icc 0 1) h₀ h₁ (sub_nonneg.mpr ha.2) ha.1 (by ring))) :
    concaveEnv (fun q => f (q.pmf (fun _ => true))) p = (1 - a) * f t₀ + a * f t₁ := by
  let x : BoolVec 1 := fun _ => true
  let w : Fin 2 → ℝ := ![1 - a, a]
  let q : Fin 2 → ProbDist (BoolVec 1) := ![oneBitPrior t₀ h₀, oneBitPrior t₁ h₁]
  have hPos (i : Fin 2) : 0 ≤ w i := by fin_cases i <;> simp [w, ha.1, ha.2]
  have hSum : ∑ i, w i = 1 := by rw [Fin.sum_univ_two]; simp [w]
  have hMean (y : BoolVec 1) : ∑ i, w i * (q i).pmf y = p.pmf y := by
    rw [Fin.sum_univ_two, hp]
    simp only [w, q, Matrix.cons_val_zero, Matrix.cons_val_one, oneBitPrior_pmf]
    cases y 0 <;> simp
    ring
  have hValue : (∑ i, w i * f ((q i).pmf x)) = (1 - a) * f t₀ + a * f t₁ := by
    rw [Fin.sum_univ_two]
    simp [x, w, q, oneBitPrior_pmf]
  have hpMass : p.pmf x = (1 - a) * t₀ + a * t₁ := by rw [hp]; simp [x, oneBitPrior_pmf]
  refine le_antisymm ?_ ?_
  · have h := concaveEnv_le_of_scalar_majorant (fun q => f (q.pmf x)) M x hConc
      (fun q => hMajor _ (mass_in_unit q x)) p
    rwa [hpMass, hChord] at h
  · rw [← hValue]
    exact convexComb_le_concaveEnv hf p w q hPos hSum hMean

/-- Once the inner chord is an exact majorant, the envelope equals that chord before
the tangent contact and equals the original function after the contact. -/
theorem oneBit_envelope_eq_piecewise_majorant (f : ℝ → ℝ) {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1)
    (hf₀ : f 0 = 0)
    (hf : BddAbove (Set.range (fun q : ProbDist (BoolVec 1) => f (q.pmf (fun _ => true)))))
    (hConc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (piecewiseMajorant f r (f r / r)))
    (hMajor : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≤ piecewiseMajorant f r (f r / r) t)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    concaveEnv (fun q => f (q.pmf (fun _ => true))) (oneBitPrior t ht) =
      piecewiseMajorant f r (f r / r) t := by
  let M := piecewiseMajorant f r (f r / r)
  let p := oneBitPrior t ht
  let x : BoolVec 1 := fun _ => true
  have hp : p.pmf x = t := by simp [p, x, oneBitPrior_pmf]
  by_cases htr : t ≤ r
  · let a := t / r
    have ha : a ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht.1 hr.1.le, (div_le_one hr.1).mpr htr⟩
    have hmean : (1 - a) * 0 + a * r = t := by
      simp only [mul_zero, zero_add, a]
      exact div_mul_cancel₀ t hr.1.ne'
    have hvalue : M t = (1 - a) * f 0 + a * f r := by
      rw [hf₀, mul_zero, zero_add]
      simp only [M, piecewiseMajorant, ite_eq_left htr, a]
      ring
    change concaveEnv (fun q => f (q.pmf x)) p = M t
    rw [hvalue]
    refine oneBit_envelope_eq_of_chord f M hf hConc hMajor ?_ ⟨hr.1.le, hr.2⟩ ha ?_ p ?_
    · exact ⟨le_rfl, zero_le_one⟩
    · rwa [hmean]
    · dsimp only [p]
      congr 1
      exact hmean.symm
  · have hBound := concaveEnv_le_of_scalar_majorant (fun q => f (q.pmf x)) M x hConc
      (fun q => hMajor _ (mass_in_unit q x)) p
    rw [hp] at hBound
    refine le_antisymm hBound ?_
    have hLower := le_concaveEnv hf p
    change f (p.pmf x) ≤ _ at hLower
    rw [hp] at hLower
    simpa only [M, piecewiseMajorant, ite_eq_right htr, div_mul_cancel₀ _ hr.1.ne',
      sub_self, add_zero] using hLower

private lemma affine_scalar_concave (b c : ℝ) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun t => c + b * t) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x _ y _ u v _ _ huv
  dsimp only
  simp only [smul_eq_mul]
  have hEq : u * (c + b * x) + v * (c + b * y) = c + b * (u * x + v * y) := by
    linear_combination c * huv
  exact hEq.le

/-- The two scalar majorants used in the finite numerical certificate give the
corresponding upper bound for the actual nested envelope. -/
theorem oneBit_nested_envelope_le_of_majorants
    (d M : ℝ → ℝ) (c a b : ℝ)
    (hInnerConc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) M)
    (hInner : ∀ t ∈ Set.Icc (0 : ℝ) 1, d t ≤ M t)
    (hOuter : ∀ t ∈ Set.Icc (0 : ℝ) 1, c * d t + M t ≤ a + b * t)
    (p : ProbDist (BoolVec 1)) :
    let x : BoolVec 1 := fun _ => true
    let D := fun q : ProbDist (BoolVec 1) => d (q.pmf x)
    concaveEnv (fun q => c * D q + concaveEnv D q) p ≤ a + b * p.pmf x := by
  intro x D
  apply concaveEnv_le_of_scalar_majorant (fun q => c * D q + concaveEnv D q)
    (fun t => a + b * t) x (affine_scalar_concave b a) ?_ p
  intro q
  have hBound := concaveEnv_le_of_scalar_majorant D M x hInnerConc
    (fun q' => hInner _ (mass_in_unit q' x)) q
  exact (add_le_add le_rfl hBound).trans (hOuter _ (mass_in_unit q x))

/-- Two contacts with an affine majorant certify exact envelope attainment at the
uniform prior, including the one-ray case with a contact at zero. -/
theorem oneBit_envelope_eq_of_affine_contacts (f : ℝ → ℝ)
    (hf : BddAbove (Set.range (fun q : ProbDist (BoolVec 1) => f (q.pmf (fun _ => true)))))
    (b c : ℝ) (hMajor : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≤ c + b * t)
    {t₀ t₁ a : ℝ} (h₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) (h₁ : t₁ ∈ Set.Icc (0 : ℝ) 1)
    (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hMean : (1 - a) * t₀ + a * t₁ = 1 / 2)
    (he₀ : f t₀ = c + b * t₀) (he₁ : f t₁ = c + b * t₁) :
    concaveEnv (fun q : ProbDist (BoolVec 1) => f (q.pmf (fun _ => true))) ProbDist.uniform =
      (1 - a) * f t₀ + a * f t₁ := by
  let M := fun t : ℝ => c + b * t
  have hConc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) M := affine_scalar_concave b c
  refine oneBit_envelope_eq_of_chord f M hf hConc hMajor h₀ h₁ ha ?_ ProbDist.uniform ?_
  · rw [he₀, he₁]
    unfold M
    ring
  · rw [← oneBitPrior_half]
    congr 1
    exact hMean.symm

/-- The actual nested edge envelope is attained by the outer chord once the
inner piecewise certificate and the two outer affine contacts have been checked. -/
theorem oneBit_nested_envelope_eq_of_contacts
    (d : ℝ → ℝ) (c : ℝ) {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) (hd₀ : d 0 = 0)
    (hd : BddAbove (Set.range (fun q : ProbDist (BoolVec 1) => d (q.pmf (fun _ => true)))))
    (hInnerConc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (piecewiseMajorant d r (d r / r)))
    (hInnerMajor : ∀ t ∈ Set.Icc (0 : ℝ) 1, d t ≤ piecewiseMajorant d r (d r / r) t)
    {t₀ t₁ a b h : ℝ}
    (h₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) (h₁ : t₁ ∈ Set.Icc (0 : ℝ) 1) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hMean : (1 - a) * t₀ + a * t₁ = 1 / 2)
    (hOuterMajor : ∀ t ∈ Set.Icc (0 : ℝ) 1, c * d t + piecewiseMajorant d r (d r / r) t ≤ h + b * t)
    (he₀ : c * d t₀ + piecewiseMajorant d r (d r / r) t₀ = h + b * t₀)
    (he₁ : c * d t₁ + piecewiseMajorant d r (d r / r) t₁ = h + b * t₁) :
    let x : BoolVec 1 := fun _ => true
    let D := fun q : ProbDist (BoolVec 1) => d (q.pmf x)
    let F := fun t : ℝ => c * d t + piecewiseMajorant d r (d r / r) t
    concaveEnv (fun p => c * D p + concaveEnv D p) ProbDist.uniform =
      (1 - a) * F t₀ + a * F t₁ := by
  intro x D F
  have hEq : (fun p => c * D p + concaveEnv D p) = fun p => F (p.pmf x) := by
    funext p
    have hi := oneBit_envelope_eq_piecewise_majorant d hr hd₀ hd hInnerConc hInnerMajor
      (mass_in_unit p x)
    rw [← oneBitPrior_eq_of_mass p] at hi
    change c * d (p.pmf x) + concaveEnv D p =
      c * d (p.pmf x) + piecewiseMajorant d r (d r / r) (p.pmf x)
    rw [hi]
  have hBound : BddAbove (Set.range (fun p : ProbDist (BoolVec 1) => F (p.pmf x))) := by
    refine ⟨h + |b|, ?_⟩
    rintro _ ⟨p, rfl⟩
    have hp := mass_in_unit p x
    refine (hOuterMajor _ hp).trans (add_le_add le_rfl ?_)
    calc b * p.pmf x ≤ |b| * p.pmf x := mul_le_mul_of_nonneg_right (le_abs_self _) hp.1
      _ ≤ |b| := by simpa using mul_le_mul_of_nonneg_left hp.2 (abs_nonneg b)
  rw [hEq]
  exact oneBit_envelope_eq_of_affine_contacts F hBound b h hOuterMajor h₀ h₁ ha hMean he₀ he₁

/-- At the uniform prior, each pair of mirror-related envelopes in the exact
four-node objective has a single common value. -/
theorem funcFGKlam_uniform_mirror_legs (IY IZ : ProbDist (BoolVec 1) → ℝ) (lam : ℝ)
    (ν : BlackwellMeasure 1)
    (hZ : ∀ p, IZ p = IY (p.map (tauBoolVecEquiv 1).symm)) :
    let u : ProbDist (BoolVec 1) := ProbDist.uniform
    let νK := ν.reindex (tauBoolVecEquiv 1)
    let Yleg := fun q => ((1 - lam) / 2) * (IY q - blackwellMI ν q) +
      concaveEnv (fun r => blackwellMI ν r - IY r) q
    let Gleg := fun q => ((1 - lam) / 2) * blackwellMI νK q - ((1 + lam) / 2) * blackwellMI ν q
    funcFGKlam IY IZ lam ν νK u =
      (1 + lam) * IY u + 2 * concaveEnv Yleg u + 2 * concaveEnv Gleg u := by
  intro u νK Yleg Gleg
  let flip := (tauBoolVecEquiv 1).symm
  have hu : u.map flip = u := probDist_uniform_map_equiv flip
  have hFlip (p : ProbDist (BoolVec 1)) : (p.map flip).map flip = p := by
    rw [Bridge.map_comp_eq]
    have he : flip ∘ flip = id := funext fun x => funext fun i => Bool.not_not (x i)
    rw [he, Known.Certificates.BroadcastChannel.map_id_eq]
  have hK (p : ProbDist (BoolVec 1)) : blackwellMI νK p = blackwellMI ν (p.map flip) :=
    blackwellMI_reindex (tauBoolVecEquiv 1) ν p
  have hEnv (f g : ProbDist (BoolVec 1) → ℝ) (hg : ∀ p, g p = f (p.map flip)) :
      concaveEnv g u = concaveEnv f u := by
    rw [funext hg, concaveEnv_map_equiv flip, hu]
  have hZleg : concaveEnv (fun q => ((1 - lam) / 2) * (IZ q - blackwellMI νK q) +
      concaveEnv (fun r => blackwellMI νK r - IZ r) q) u = concaveEnv Yleg u := by
    apply hEnv
    intro q
    unfold Yleg
    rw [← concaveEnv_map_equiv flip]
    have hInner : (fun r => blackwellMI ν (r.map flip) - IY (r.map flip)) =
        fun r => blackwellMI νK r - IZ r := funext fun r => by rw [hK, hZ]
    rw [hInner, ← hK q, ← hZ q]
  have hKleg : concaveEnv (fun q => ((1 - lam) / 2) * blackwellMI ν q -
      ((1 + lam) / 2) * blackwellMI νK q) u = concaveEnv Gleg u := by
    apply hEnv
    intro q
    unfold Gleg
    rw [hK (q.map flip), hFlip, ← hK q]
  have hSum : IZ u = IY u := (hZ u).trans (congrArg IY hu)
  change ((1 + lam) / 2) * (IY u + IZ u) + concaveEnv Yleg u +
    concaveEnv (fun q => ((1 - lam) / 2) * (IZ q - blackwellMI νK q) +
      concaveEnv (fun r => blackwellMI νK r - IZ r) q) u +
    concaveEnv Gleg u +
    concaveEnv (fun q => ((1 - lam) / 2) * blackwellMI ν q -
      ((1 + lam) / 2) * blackwellMI νK q) u = _
  rw [hSum, hZleg, hKleg]
  ring

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.oneBit_sum,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.oneBitPrior_pmf,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.oneBitPrior_eq_of_mass,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.oneBitPrior_half,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.oneBit_complement_mass,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.auxiliaryInfo_eq_dmc,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.auxiliaryInfo_eq_reflected_blackwellMI,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.auxiliaryInfo_symmetric_prior,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.leftReceiverInfo_eq_dmc,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.leftReceiverInfo_eq_bssc_power,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.concaveEnv_le_of_scalar_majorant,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.oneBit_envelope_eq_of_chord,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.oneBit_envelope_eq_piecewise_majorant,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.oneBit_envelope_eq_of_affine_contacts,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.oneBit_nested_envelope_le_of_majorants,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.oneBit_nested_envelope_eq_of_contacts,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.funcFGKlam_uniform_mirror_legs] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
