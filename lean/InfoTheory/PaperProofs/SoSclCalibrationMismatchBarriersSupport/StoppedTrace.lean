import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.Transitions
import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.StoppedKL

/-! Fine-label KL by telescoping over first-pruning events. The potential
is the sum of subprobability KL terms over the already missed prefixes.
Each newly pruned prefix inserts exactly its fine-label contribution. -/
noncomputable section
namespace InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.Prefix.Code
open MeasureTheory Real Frontier Filter
open scoped Classical

variable {n : ℕ} {A : Set (Fin n)} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (d : Code A) (W : WordChannel μ (Fin n)) (L : ℕ)
variable {i j : Fin n}

theorem term_int {x z : Ω → ℝ} (ix : Integrable x μ) (iz : Integrable z μ)
    (hx : ∀ y, 0 ≤ x y) (hz : ∀ y, 0 ≤ z y) {R : ℝ}
    (hr : 0 < R) (dom : ∀ y, x y ≤ R*z y) : Integrable (fun y => term (x y) (z y)) μ := by
  have hs (y : Ω) (h : 0 < x y) : 0 < z y := pos_of_mul_pos_right (h.trans_le (dom y)) hr.le
  apply ((ix.mul_const |log R|).add iz).mono'
  · exact (ix.aemeasurable.mul (ix.aemeasurable.div iz.aemeasurable).log).aestronglyMeasurable
  refine Eventually.of_forall fun y => ?_
  simp only [norm_eq_abs, Pi.add_apply]
  apply abs_le.mpr
  have h := mul_nonneg (hx y) (abs_nonneg (log R))
  constructor
  · linarith [tangent (hx y) (hz y) (hs y), hx y]
  rcases (hx y).eq_or_lt with hm|hm
  · simp [term, ← hm,hz y]
  have hu := log_le_log (div_pos hm (hs y hm)) ((div_le_iff₀ (hs y hm)).mpr (dom y))
  exact (mul_le_mul_of_nonneg_left (hu.trans (le_abs_self _)) hm.le).trans
    (le_add_of_nonneg_right (hz y))

def node (i : Fin n) (b : Info A) (y : Ω) := term (d.trueMass W i b y) (d.disc W i b y)

theorem disc_int (i : Fin n) (b : Info A) : Integrable (d.disc W i b) μ :=
  (translations A W).avg_integrable i (d.tm_int W i b)

theorem disc_nn (i : Fin n) (b : Info A) (y : Ω) : 0 ≤ d.disc W i b y :=
  (translations A W).avg_nonneg i (d.tm_nn W i b) y

theorem disc_dom (i : Fin n) (b : Info A) (y : Ω) :
    d.trueMass W i b y ≤ Fintype.card (Future A i) * d.disc W i b y := by
  rw [disc,Translation.avg,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  have h := Finset.single_le_sum
    (f := fun r => d.trueMass W i b ((translations A W).shift i r y))
    (fun r _ => d.tm_nn W _ _ _) (Finset.mem_univ (0 : Future A i))
  rwa [Translation.zero] at h

theorem node_int (i : Fin n) (b : Info A) : Integrable (d.node W i b) μ :=
  term_int (d.tm_int W i b) (d.disc_int W i b) (d.tm_nn W i b) (d.disc_nn W i b)
    (Nat.cast_pos.mpr Fintype.card_pos) (d.disc_dom W i b)

def dead (k : ℕ) (b : Info A) : Set Ω := {y | b ∉ d.active W L y k}

theorem dead_meas (hm : ∀ u, Measurable (W.density u)) (k : ℕ) (b : Info A) :
    MeasurableSet (d.dead W L k b) := (d.active_measurable W hm L k b).compl

theorem dead_pres (hm : ∀ u, Measurable (W.density u)) (i : Fin n)
    (b : Info A) (r : Future A i) :
    MeasurePreserving (W.shift (lift i r)) (μ.restrict (d.dead W L (i.val+1) b))
      (μ.restrict (d.dead W L (i.val+1) b)) := by
  have e : W.shift (lift i r) ⁻¹' d.dead W L (i.val+1) b = d.dead W L (i.val+1) b := by
    ext y
    simp only [Set.mem_preimage,dead,Set.mem_ofPred_eq,
      d.trace_deterministic W L i (W.shift (lift i r) y) y
        (fun _ h => d.history W h r y) _ le_rfl]
  simpa only [e] using (W.preserve (lift i r)).restrict_preimage (d.dead_meas W L hm (i.val+1) b)

def credit (j : Fin n) (b : Info A) (y : Ω) :=
  d.trueMass W j b y * gain (d.disc W j b y) (d.disc W j b (W.shift (pulse j) y))

theorem frozen_node (hm : ∀ u, Measurable (W.density u)) (h : i.val+1=j.val)
    (hj : j ∉ A) (b : Info A) :
    (∫ y in d.dead W L j.val b, d.node W i b y ∂μ) =
      (∫ y in d.dead W L j.val b, d.node W j b y ∂μ) +
      ∫ y in d.dead W L j.val b, d.credit W j b y ∂μ := by
  have hi : i < j := by omega
  let S := d.dead W L j.val b
  have hp (r : Future A i) : MeasurePreserving (W.shift (lift i r)) (μ.restrict S) (μ.restrict S) :=
    by simpa only [S,h] using d.dead_pres W L hm i b r
  let G : Translation (μ.restrict S) (fun _ : Unit => Future A j) :=
    { shift := fun _ r => W.shift (lift j r)
      preserve := fun _ r => by rw [← lift_extend hi.le]; exact hp _
      zero := fun _ y => by rw [lift_zero,W.zero]
      act := fun _ r t y => by rw [W.add,lift_add] }
  let x := d.trueMass W j b
  let u := d.disc W j b
  let v := fun y => u (W.shift (pulse j) y)
  have ix : Integrable x (μ.restrict S) := (d.tm_int W j b).integrableOn
  have iu : Integrable u (μ.restrict S) := (d.disc_int W j b).integrableOn
  have fp : MeasurePreserving (W.shift (pulse j)) (μ.restrict S) (μ.restrict S) := by
    rw [← pulse_lift hi hj]; exact hp _
  have iv : Integrable v (μ.restrict S) := fp.integrable_comp_of_integrable iu
  have hv (y : Ω) : 0 ≤ v y := d.disc_nn W j b _
  have e := exchange G () x v (d.tm_nn W j b) hv ix iv (W.shift (pulse j)) fp
    (fun _ => rfl) (fun y => by unfold v; rw [pulse_twice]; rfl)
    (fun r y => by
      change u (W.shift (pulse j) ((translations A W).shift j r y)) = _
      rw [shift_pulse]
      exact (translations A W).avg_shift j x r _)
  have il := log_int (d.tm_nn W j b) (d.disc_nn W j b) hv ix iu iv
    (Nat.cast_nonneg _) (d.disc_dom W j b)
  change _ = _ + ∫ y in S, x y * gain (G.avg () x y) (v y) ∂μ
  erw [← e,← integral_add (d.node_int W j b).integrableOn il]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  have ht := d.frozen_transition W h hj b
  rw [node, ht.2.1,ht.2.2]
  exact frozen (d.tm_nn W j b y) (hv y) ((translations A W).avg_pos j (d.tm_nn W j b))

def debit (hj : j ∈ A) (b : Info A) (y : Ω) :=
  let x := d.trueMass W j b y
  let z := d.trueMass W j (setOne hj b) y
  (x+z) * posterior x z (d.disc W j b y) (d.disc W j (setOne hj b) y)

theorem debit_nn (hj : j ∈ A) (b : Info A) (y : Ω) : 0 ≤ d.debit W hj b y := by
  have hx := d.tm_nn W j b y
  have hz := d.tm_nn W j (setOne hj b) y
  have hu := d.disc_nn W j b y
  have hv := d.disc_nn W j (setOne hj b) y
  have hs := (translations A W).avg_pos j (d.tm_nn W j b) (y:=y)
  have ht := (translations A W).avg_pos j (d.tm_nn W j (setOne hj b)) (y:=y)
  have e := Frontier.split hx hz hu hv hs ht
  have q := log_sum (fun t : Bool => d.trueMass W j (if t then b else setOne hj b) y)
    (fun t => d.disc W j (if t then b else setOne hj b) y)
    (fun _ => d.tm_nn W _ _ _) (fun _ => d.disc_nn W _ _ _)
    (fun _ => (translations A W).avg_pos j (d.tm_nn W _ _))
  simp at q
  unfold debit
  dsimp
  linarith only [q,e]

theorem info_node (h : i.val+1=j.val) (hj : j ∈ A) {b : Info A} (hb : b ∈ tags A i) :
    (∫ y in d.dead W L j.val b, d.node W j b y ∂μ) +
      (∫ y in d.dead W L j.val (setOne hj b), d.node W j (setOne hj b) y ∂μ) =
    (∫ y in d.dead W L j.val b, d.node W i b y ∂μ) +
      ∫ y in d.dead W L j.val b, d.debit W hj b y ∂μ := by
  have es : d.dead W L j.val (setOne hj b) = d.dead W L j.val b := by
    ext y
    exact not_congr (d.trace_same W L i _ _ (one_same h hj b) y j.val h.ge)
  have e (y : Ω) : d.debit W hj b y =
      (d.node W j b y + d.node W j (setOne hj b) y) - d.node W i b y := by
    have ht := d.info_transition W h hj hb
    simp only [node,ht.1,ht.2,debit]
    have he := Frontier.split (d.tm_nn W j b y) (d.tm_nn W j (setOne hj b) y)
      (d.disc_nn W j b y) (d.disc_nn W j (setOne hj b) y)
      ((translations A W).avg_pos j (d.tm_nn W j b))
      ((translations A W).avg_pos j (d.tm_nn W j (setOne hj b)))
    linarith only [he]
  simp_rw [es,e]
  have h0 := (d.node_int W j b).integrableOn (s:=d.dead W L j.val b)
  have h1 := (d.node_int W j (setOne hj b)).integrableOn (s:=d.dead W L j.val b)
  erw [integral_sub (h0.add h1) (d.node_int W i b).integrableOn,integral_add h0 h1]
  ring

def potential (i : Fin n) (k : ℕ) :=
  ∑ b ∈ tags A i, ∫ y in d.dead W L k b, d.node W i b y ∂μ

def fine (i : Fin n) :=
  ∑ b ∈ tags A i, ∫ y in d.cutAt W L i b, d.node W i b y ∂μ

theorem insert_node (hm : ∀ u, Measurable (W.density u)) (i : Fin n) :
    d.potential W L i (i.val+1) = d.potential W L i i.val + d.fine W L i := by
  unfold potential fine
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  have he : d.dead W L (i.val+1) b = d.dead W L i.val b ∪ d.cutAt W L i b := by
    ext y
    simp only [dead,cutAt,Set.mem_union,Set.mem_ofPred_eq]
    have h : b ∈ d.active W L y (i.val+1) → b ∈ d.active W L y i.val := fun q =>
      d.antitone W L y (Nat.le_succ i.val) q
    tauto
  have hs : Disjoint (d.dead W L i.val b) (d.cutAt W L i b) :=
    Set.disjoint_left.mpr fun _ h g => h g.1
  have hc : MeasurableSet (d.cutAt W L i b) := (d.active_measurable W hm L i.val b).inter
    (d.dead_meas W L hm (i.val+1) b)
  rw [he,setIntegral_union hs hc (d.node_int W i b).integrableOn (d.node_int W i b).integrableOn]

def prev (i : Fin n) : Fin n := ⟨i.val-1,by omega⟩

def gainAt (j : Fin n) :=
  if j ∈ A then 0 else
    ∑ b ∈ tags A (prev j), ∫ y in d.dead W L j.val b, d.credit W j b y ∂μ

def chargeAt (j : Fin n) :=
  if hj : j ∈ A then
    ∑ b ∈ tags A (prev j), ∫ y in d.dead W L j.val b, d.debit W hj b y ∂μ
  else 0

theorem charge_nn (j : Fin n) : 0 ≤ d.chargeAt W L j := by
  unfold chargeAt
  split
  · exact Finset.sum_nonneg fun _ _ => integral_nonneg (d.debit_nn W _ _)
  exact le_rfl

theorem account (hm : ∀ u, Measurable (W.density u)) (j : Fin n) :
    d.fine W L j = d.gainAt W L j - d.chargeAt W L j +
    (d.potential W L j (j.val+1) - d.potential W L (prev j) j.val) := by
  rw [d.insert_node W L hm]
  by_cases hz : j.val = 0
  · have e (b : Info A) : d.dead W L 0 b = ∅ := by ext; simp [dead,active]
    simp [gainAt,chargeAt,potential,hz,e]
  have h : (prev j).val + 1 = j.val := by simp [prev]; omega
  by_cases hj : j ∈ A
  · have e : d.potential W L j j.val =
        d.potential W L (prev j) j.val + d.chargeAt W L j := by
      rw [potential, tags_sum h hj,potential,chargeAt,dite_eq_left hj,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b hb => d.info_node W L h hj hb
    rw [gainAt,ite_eq_left hj]
    linarith
  have e : d.potential W L (prev j) j.val =
      d.potential W L j j.val + d.gainAt W L j := by
    have et := (d.frozen_transition W h hj 0).1
    rw [potential,potential,gainAt,ite_eq_right hj,← et,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => d.frozen_node W L hm h hj b
  rw [chargeAt,dite_eq_right hj]
  linarith

theorem potential_last {m : ℕ} {A : Set (Fin (m+1))} (d : Code A)
    (W : WordChannel μ (Fin (m+1))) :
    d.potential W L (Fin.last m) (m+1) = 0 := by
  apply Finset.sum_eq_zero
  intro b _
  have e : d.disc W (Fin.last m) b = d.trueMass W (Fin.last m) b := by
    apply avg_const
    intro r y
    have z : r = 0 := by
      funext k
      exact False.elim ((not_lt_of_ge (Fin.le_last k.val)) k.property.2)
    rw [z,Translation.zero]
  have f (y : Ω) : d.node W (Fin.last m) b y = 0 := by
    rw [node,e,term]
    by_cases h : d.trueMass W (Fin.last m) b y = 0
    · simp [h]
    simp [div_self h]
  simp [f]

theorem telescope :
    ∑ j, (d.potential W L j (j.val+1) - d.potential W L (prev j) j.val) = 0 := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_sub_distrib,Fin.sum_univ_castSucc,Fin.sum_univ_succ (fun j =>
      d.potential W L (prev j) j.val)]
    have e : d.potential W L (prev 0) 0 = 0 := by
      have h (b : Info A) : d.dead W L 0 b = ∅ := by ext; simp [dead,active]
      simp [potential,h]
    have s (j : Fin m) : prev j.succ = j.castSucc := by ext; simp [prev]
    simp [s,e,potential_last]

/-- Theorem 3(a). True and discounted densities agree on survivors.
At each stage j the previous list failure event is dead j.val. The gain
uses the unrestricted bit entropy, and the debit uses both posterior
branches in the true-to-unrestricted direction. -/
theorem fine_kl (hm : ∀ u, Measurable (W.density u)) :
    (∑ i, d.fine W L i) = (∑ j, d.gainAt W L j) - ∑ j, d.chargeAt W L j := by
  simp_rw [d.account W L hm]
  rw [Finset.sum_add_distrib,d.telescope,add_zero,Finset.sum_sub_distrib]

def mask (i : Fin n) (b : Info A) := (d.cutAt W L i b).indicator (d.trueMass W i b)
def alt (i : Fin n) (b : Info A) := (d.cutAt W L i b).indicator (d.disc W i b)

theorem mask_sum (hm : ∀ u, Measurable (W.density u)) {L : ℕ} (hL : 0 < L) (i : Fin n) (y : Ω) :
    (∑ b ∈ tags A i, d.mask W L i b y) = (d.decoder W (d.scl W hm hL)).loss i y := by
  have e := d.tm_tags W i (fun b => if y ∈ d.cutAt W L i b then 1 else 0) y
  have eq (b : Info A) : y ∈ d.cutAt W L i (truncInfo i b) ↔ y ∈ d.cutAt W L i b := by
    have hs : same i (truncInfo i b) b := fun k hk => by simp [truncInfo,hk]
    exact and_congr (d.trace_same W L i _ _ hs y _ (Nat.le_succ _))
      (not_congr (d.trace_same W L i _ _ hs y _ le_rfl))
  simp only [eq,mul_ite,mul_one,mul_zero] at e
  exact e

theorem alt_avg (i : Fin n) (b : Info A) :
    d.alt W L i b = (translations A W).avg i (d.mask W L i b) := by
  funext y
  have e (r : Future A i) :
      (translations A W).shift i r y ∈ d.cutAt W L i b ↔ y ∈ d.cutAt W L i b := by
    simp only [cutAt,Set.mem_ofPred_eq,translations,
      d.trace_deterministic W L i (W.shift (lift i r) y) y
        (fun _ h => d.history W h r y) i.val (Nat.le_succ _),
      d.trace_deterministic W L i (W.shift (lift i r) y) y
        (fun _ h => d.history W h r y) _ le_rfl]
  by_cases h : y ∈ d.cutAt W L i b <;> simp [alt,mask,disc,Translation.avg,Set.indicator,e,h]

theorem alt_sum (hm : ∀ u, Measurable (W.density u)) {L : ℕ} (hL : 0 < L) (i : Fin n) (y : Ω) :
    (∑ b ∈ tags A i, d.alt W L i b y) = (d.decoder W (d.scl W hm hL)).released i y := by
  rw [Decoder.released_eq]
  simp_rw [d.alt_avg,Translation.avg,← d.mask_sum W hm hL]
  rw [← Finset.sum_div,Finset.sum_comm]
  rfl

theorem mask_log (hm : ∀ u, Measurable (W.density u)) {L : ℕ} (hL : 0 < L) (i : Fin n) (y : Ω) :
    let D := d.decoder W (d.scl W hm hL)
    term (D.loss i y) (D.released i y) ≤
      ∑ b ∈ tags A i, (d.cutAt W L i b).indicator (d.node W i b) y := by
  intro D
  have hx (b : Info A) (z : Ω) : 0 ≤ d.mask W L i b z := by
    unfold mask
    exact Set.indicator_nonneg (fun y _ => d.tm_nn W i b y) z
  have hz (b : Info A) : 0 ≤ d.alt W L i b y := by
    unfold alt
    exact Set.indicator_nonneg (fun y _ => d.disc_nn W i b y) y
  have hp (b : Info A) : 0 < d.mask W L i b y → 0 < d.alt W L i b y := by
    rw [d.alt_avg]
    exact (translations A W).avg_pos i (hx b)
  have e := log_sum (fun b : tags A i => d.mask W L i b.val y)
    (fun b => d.alt W L i b.val y) (fun b => hx b.val y)
    (fun b => hz b.val) (fun b => hp b.val)
  change term ((d.decoder W (d.scl W hm hL)).loss i y)
    ((d.decoder W (d.scl W hm hL)).released i y) ≤ _
  rw [← d.mask_sum W hm hL,← d.alt_sum W hm hL]
  have he (b : Info A) : (d.cutAt W L i b).indicator (d.node W i b) y =
      term (d.mask W L i b y) (d.alt W L i b y) := by
    by_cases h : y ∈ d.cutAt W L i b <;> simp [mask,alt,node,h,term]
  simp_rw [he]
  rw [← Finset.sum_attach, ← Finset.sum_attach (tags A i) (fun b => d.alt W L i b y),
    ← Finset.sum_attach (tags A i) (fun b => term (d.mask W L i b y) (d.alt W L i b y))]
  exact e

theorem coarse_fine (hm : ∀ u, Measurable (W.density u)) {L : ℕ} (hL : 0 < L) :
    let D := d.decoder W (d.scl W hm hL)
    (∫ y, term (D.raw y).M (D.raw y).H ∂μ) ≤ ∑ i, d.fine W L i := by
  intro D
  have e (y : Ω) : term (D.raw y).M (D.raw y).H ≤
      ∑ i, term (D.loss i y) (D.released i y) := by
    apply log_sum (fun i => D.loss i y) (fun i => D.released i y)
      (fun i => D.loss_nonneg i y) (fun i => D.released_nonneg i y)
    intro i
    rw [D.released_eq]
    exact D.G.avg_pos i (D.loss_nonneg i)
  have ik : Integrable (fun y => term (D.raw y).M (D.raw y).H) μ := by
    apply term_int D.densities.iM D.densities.iH (fun y => (D.raw y).hm)
      (fun y => (D.raw y).hh) (by positivity : 0 < 1 + ∑ i, (Fintype.card (Future A i) : ℝ))
    intro y
    change (∑ i, D.loss i y) ≤ _ * (∑ i, D.released i y)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    refine (D.dominates i y).trans (mul_le_mul_of_nonneg_right ?_ (D.released_nonneg i y))
    exact (Finset.single_le_sum (f := fun i => (Fintype.card (Future A i) : ℝ))
      (fun i _ => Nat.cast_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  let F (i : Fin n) (b : Info A) := (d.cutAt W L i b).indicator (d.node W i b)
  have iF (i : Fin n) (b : Info A) : Integrable (F i b) μ :=
    (d.node_int W i b).indicator ((d.scl W hm hL).measurable i b)
  have ih (i : Fin n) : Integrable (fun y => ∑ b ∈ tags A i, F i b y) μ :=
    integrable_finsetSum _ (f:=F i) (fun b _ => iF i b)
  have h := integral_mono ik (integrable_finsetSum _ (fun i _ => ih i))
    (fun y => (e y).trans (Finset.sum_le_sum fun i _ => d.mask_log W hm hL i y))
  rw [integral_finsetSum _ (fun i _ => ih i)] at h
  apply h.trans_eq
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (f:=F i) (fun b _ => iF i b)]
  apply Finset.sum_congr rfl
  intro b _
  exact integral_indicator ((d.scl W hm hL).measurable i b)

theorem mse_stopped (hm : ∀ u, Measurable (W.density u)) {L : ℕ} (hL : 0 < L) :
    let D := d.decoder W (d.scl W hm hL)
    2 * (∫ y, ((D.raw y).est-(D.raw y).q)^2 * (D.raw y).T ∂μ) ≤ ∑ j, d.gainAt W L j := by
  intro D
  have e := d.coarse_fine W hm hL
  dsimp only at e
  rw [d.fine_kl W L hm] at e
  exact D.mse_kl.trans (e.trans (sub_le_self _ (Finset.sum_nonneg fun j _ => d.charge_nn W L j)))

end InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.Prefix.Code
