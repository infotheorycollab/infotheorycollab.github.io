import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.GammaMeanField
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Theorem 9(1), sign test at the candidate line a=w b. Along the
tangency equation the logarithmic derivative has a polynomial numerator.
Its two lowest coefficients decide the sign, including the critical case. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Probe
open Filter Topology Real Set

def C2 (n m w : ℝ) := w^2-(2-m*(n+1))*w-n*(1-m*(n+1)/2)
def C3 (n m w : ℝ) :=
  let S := w+n
  let T := w^2+n
  let U := w^3+n
  let l1 := m*(S+1)-2
  let l2 := 1-m-2*m*(S+1)+m^2*(S+1)^2
  l2*S+(1-m)*l1*T+(1-m+m^2/3)*U-m^2*S^3/3

def D (n m w b : ℝ) := 1-m*b*(w+n+1-b)
def X (n m w b : ℝ) := 1-m*(w+n)*b
def P (w b : ℝ) := 1-w*b
def J (n w : ℝ) := 1+w*(n+w-1)
def E (n m w b : ℝ) := 1-(w+m*(n+1))*b+m*J n w*b^2
def A (n w b : ℝ) := -(n+1)+2*J n w*b-w*J n w*b^2
def B (n m w b : ℝ) := 1-2*b+m*(n+w)*b^2
def U (n m w b : ℝ) := A n w b*D n m w b*X n m w b +
  (n+1)*B n m w b*E n m w b*P w b
def H (n m w b : ℝ) := log (E n m w b)-log (P w b) +
  (n+1)*(log (X n m w b)-log (D n m w b))

/-- Terms of degree three and higher in a product of two quadratics and
one linear polynomial, after division by the cube of the variable. -/
def tail (a b c d e f h z : ℝ) :=
  (a*f+b*e+c*d)*h+b*f+c*e+z*((b*f+c*e)*h+c*f)+z^2*c*f*h

def V (n m w b : ℝ) :=
  tail (-(n+1)) (2*J n w) (-w*J n w) 1 (-m*(w+n+1)) m (-m*(w+n)) b +
  (n+1)*tail 1 (-2) (m*(n+w)) 1 (-(w+m*(n+1))) (m*J n w) (-w) b

def coefficient (n m w b : ℝ) := 3*C3 n m w +
  2*C2 n m w*(-(w+m*(n+1))-w-m*(w+n)-m*(w+n+1)) + b*V n m w b

lemma factor (n m w b : ℝ) :
    U n m w b = b*(2*C2 n m w + b*coefficient n m w b) := by
  unfold U A B D X E P coefficient V tail J C2 C3
  dsimp
  ring

def good (n m w b : ℝ) := 0 < E n m w b ∧ 0 < P w b ∧ 0 < X n m w b ∧ 0 < D n m w b

def derivH (n m w b : ℝ) :=
  m*U n m w b/(E n m w b*P w b*X n m w b*D n m w b)

lemma derivative {n m w b : ℝ} (hg : good n m w b) :
    HasDerivAt (H n m w) (derivH n m w b) b := by
  obtain ⟨he,hp,hx,hd⟩ := hg
  have h := hasDerivAt_id' b
  have hE : HasDerivAt (E n m w) (-(w+m*(n+1))+2*m*J n w*b) b := by
    convert ((h.const_mul (w+m*(n+1))).const_sub 1).add
      ((h.pow 2).const_mul (m*J n w)) using 1
    · rfl
    · norm_num; ring
  have hP : HasDerivAt (P w) (-w) b := by
    unfold P; simpa using (h.const_mul w).const_sub 1
  have hX : HasDerivAt (X n m w) (-(m*(w+n))) b := by
    unfold X; simpa using (h.const_mul (m*(w+n))).const_sub 1
  have hD : HasDerivAt (D n m w) (-m*(w+n+1-2*b)) b := by
    convert (((h.const_mul m).mul (h.const_sub (w+n+1))).const_sub 1) using 1
    · rfl
    · ring
  have hh := ((hE.log he.ne').sub (hP.log hp.ne')).add
    (((hX.log hx.ne').sub (hD.log hd.ne')).const_mul (n+1))
  have hA : (-(w+m*(n+1))+2*m*J n w*b)*P w b+w*E n m w b = m*A n w b := by
    unfold P E A; ring
  have hB : -(m*(w+n))*D n m w b + m*(w+n+1-2*b)*X n m w b = m*B n m w b := by
    unfold D X B; ring
  convert hh using 1
  · rfl
  · unfold derivH U
    field_simp
    linear_combination -(X n m w b*D n m w b)*hA - ((n+1)*E n m w b*P w b)*hB

lemma near (n m w : ℝ) : ∀ᶠ b in 𝓝 (0:ℝ), good n m w b := by
  have hE : Continuous (E n m w) := by unfold E; fun_prop
  have hP : Continuous (P w) := by unfold P; fun_prop
  have hX : Continuous (X n m w) := by unfold X; fun_prop
  have hD : Continuous (D n m w) := by unfold D; fun_prop
  exact (hE.continuousAt.eventually (lt_mem_nhds (by norm_num [E]))).and
    ((hP.continuousAt.eventually (lt_mem_nhds (by norm_num [P]))).and
     ((hX.continuousAt.eventually (lt_mem_nhds (by norm_num [X]))).and
      (hD.continuousAt.eventually (lt_mem_nhds (by norm_num [D])))))

lemma signs {n m w : ℝ} (hm : 0 < m) (hcrit : C2 n m w = 0 → 0 < C3 n m w) :
    ∀ᶠ b in 𝓝[>] (0:ℝ),
      (C2 n m w < 0 → H n m w b < 0) ∧ (0 ≤ C2 n m w → 0 < H n m w b) := by
  let f := fun b => 2*C2 n m w+b*coefficient n m w b
  have hc : Continuous (coefficient n m w) := by unfold coefficient V tail; fun_prop
  have hf : Continuous f := by unfold f; fun_prop
  have h0 : f 0 = 2*C2 n m w := by simp [f]
  have he : ∀ᶠ b in 𝓝[>] (0:ℝ),
      (C2 n m w < 0 → f b < 0) ∧ (0 ≤ C2 n m w → 0 < f b) := by
    rcases lt_trichotomy (C2 n m w) 0 with h|h|h
    · have hn : ∀ᶠ b in 𝓝 (0:ℝ), f b < 0 :=
        hf.continuousAt.eventually (gt_mem_nhds (by linarith : f 0 < 0))
      exact (hn.filter_mono nhdsWithin_le_nhds).mono fun _ hh =>
        ⟨fun _ => hh,fun h' => False.elim (h.not_ge h')⟩
    · have hp : 0 < coefficient n m w 0 := by
        simp [coefficient,h,hcrit h]
      have hn : ∀ᶠ b in 𝓝 (0:ℝ), 0 < coefficient n m w b :=
        hc.continuousAt.eventually (lt_mem_nhds hp)
      filter_upwards [hn.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
        with b hb hb'
      have hs : 0 < b := hb'
      exact ⟨fun h' => False.elim (h'.ne h),fun _ => by simpa [f,h] using mul_pos hs hb⟩
    · have hn : ∀ᶠ b in 𝓝 (0:ℝ), 0 < f b :=
        hf.continuousAt.eventually (lt_mem_nhds (by linarith : 0 < f 0))
      exact (hn.filter_mono nhdsWithin_le_nhds).mono fun _ hh =>
        ⟨fun h' => False.elim (h.not_gt h'),fun _ => hh⟩
  obtain ⟨r,hr,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (he.and ((near n m w).filter_mono nhdsWithin_le_nhds))
  have ht : ∀ᶠ b in 𝓝[>] (0:ℝ), b < r :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show 0 < r from hr))
  filter_upwards [ht,self_mem_nhdsWithin] with b hb hb'
  have hb₀ : 0 < b := hb'
  have hg (z : ℝ) (hz : z ∈ Icc 0 b) : good n m w z := by
    rcases hz.1.eq_or_lt with h|h
    · rw [← h]; exact (near n m w).self_of_nhds
    · exact (hs (show z ∈ Ioo 0 r from ⟨h,hz.2.trans_lt hb⟩)).2
  have hD (z : ℝ) (hz : z ∈ Icc 0 b) := derivative (hg z hz)
  obtain ⟨z,hz,hder⟩ := exists_hasDerivAt_eq_slope (H n m w) (derivH n m w)
    hb₀ (fun z hz => (hD z hz).continuousAt.continuousWithinAt)
    (fun z hz => hD z (Ioo_subset_Icc_self hz))
  rw [show H n m w 0 = 0 by simp [H,E,P,X,D],sub_zero,sub_zero] at hder
  have hd : 0 < E n m w z*P w z*X n m w z*D n m w z := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hg z (Ioo_subset_Icc_self hz)
    positivity
  obtain ⟨hneg,hpos⟩ := (hs (show z ∈ Ioo 0 r from ⟨hz.1,hz.2.trans hb⟩)).1
  have hEq : H n m w b = m*(z*f z)/(E n m w z*P w z*X n m w z*D n m w z)*b := by
    rw [← (eq_div_iff hb₀.ne').mp hder]
    simp only [derivH,factor,f]
  rw [hEq]
  exact ⟨fun h => mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hm
    (mul_neg_of_pos_of_neg hz.1 (hneg h))) hd) hb₀,
    fun h => mul_pos (div_pos (mul_pos hm (mul_pos hz.1 (hpos h))) hd) hb₀⟩

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Probe
