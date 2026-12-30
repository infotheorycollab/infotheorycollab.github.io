import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.BalancedChannel

/-!
# Simultaneous selection of a common codebook and a private codebook
-/

open scoped BigOperators ENNReal NNReal
open InfoTheory InfoTheory.Bridge MeasureTheory ProbabilityTheory Filter Topology InformationTheory
namespace InfoTheory.PaperProofs.RdpLimitedCommonRandomness.BalancedChannel
open Classical TestChannel

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    {n m k j : ℕ} {R Rc Rd : ℝ}

lemma exp_sq (P : ProbDist A) (f : A → ℝ) :
    (expectDist P f)^2 ≤ expectDist P (fun a => (f a)^2) := by
  let z := expectDist P f
  have h := exp_le P (f := fun a => 2*z*f a-z^2) (g := fun a => (f a)^2)
    (fun a => by nlinarith [sq_nonneg (f a-z)])
  rw [exp_sub,exp_mul,exp_const] at h
  unfold z at h
  linarith

lemma iid_squared (P : ProbDist A) (f : A → ℝ) (h : expectDist P f = 0) (hn : 0 < n) :
    expectDist (iidDist P n) (fun x => (expectDist (flat hn) (fun i => f (x i)))^2) =
      expectDist P (fun a => (f a)^2)/n := by
  let Q := iidDist P n
  have h1 : ∀ x : Fin n → A, (expectDist (flat hn) (fun i => f (x i)))^2 =
      expectDist (flat hn) (fun i => expectDist (flat hn) (fun j => f (x i)*f (x j))) := by
    intro x
    simp only [sq,expectDist,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∀ i j : Fin n,expectDist Q (fun x => f (x i)*f (x j)) =
      if i=j then expectDist P (fun a => (f a)^2) else 0 := by
    intro i j
    by_cases hij : i=j
    · subst j
      rw [ite_eq_left rfl]
      simp only [sq]
      exact iidDist_sum_coord P (fun a => f a*f a) i
    · rw [ite_eq_right hij]
      exact (iidDist_sum_two_coords P f f hij).trans (by change expectDist P f * expectDist P f=0; rw [h,zero_mul])
  simp_rw [h1]
  rw [exp_comm (iidDist P n) (flat hn) (fun x i => expectDist (flat hn) (fun j => f (x i)*f (x j)))]
  refine Eq.trans ?_ (exp_const (flat hn) _)
  congr 1
  funext i
  rw [exp_comm (iidDist P n) (flat hn) (fun x j => f (x i)*f (x j))]
  simp_rw [show ∀ i j : Fin n,expectDist (iidDist P n) (fun x => f (x i)*f (x j)) = _ from h2,avg]
  simp [div_eq_mul_inv,mul_comm]

lemma iid_deviation (P : ProbDist A) (f : A → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, expectDist (iidDist P (n+1)) (fun x =>
      |expectDist (flat (Nat.succ_pos n)) (fun i => f (x i))-expectDist P f|) ≤ ε := by
  let g := fun a => f a-expectDist P f
  have hg : expectDist P g = 0 := by unfold g;rw [exp_sub,exp_const,sub_self]
  have ht : Tendsto (fun n : ℕ => expectDist P (fun a => (g a)^2)/((n+1 : ℕ) : ℝ))
      atTop (𝓝 0) := (tendsto_const_div_atTop_nhds_zero_nat _).comp (tendsto_add_atTop_nat 1)
  filter_upwards [ht.eventually (gt_mem_nhds (pow_pos hε 2))] with n hn
  rw [← iid_squared P g hg (Nat.succ_pos n)] at hn
  have h := exp_sq (iidDist P (n+1)) (fun x => |expectDist (flat (Nat.succ_pos n)) (fun i => g (x i))|)
  simp only [sq_abs] at h
  have hh := h.trans hn.le
  simp only [g,exp_sub,exp_const] at hh
  nlinarith only [hh,hε]

lemma iid_zip (P : ProbDist B) (Q : ProbDist C) (n : ℕ) (f : (Fin n → B × C) → ℝ) :
    expectDist (iidDist P n) (fun x => expectDist (iidDist Q n) (fun y => f (zip x y))) =
    expectDist (iidDist (P.prod Q) n) f := by
  let e : ((Fin n → B) × (Fin n → C)) ≃ (Fin n → B × C) :=
    ⟨fun p => zip p.1 p.2,fun z => (fun i => (z i).1,fun i => (z i).2),fun _ => rfl,fun _ => rfl⟩
  rw [← exp_prod _ _ (fun p => f (zip p.1 p.2))]
  exact Fintype.sum_equiv e _ _ fun p => by
    simp only [ProbDist.prod,iidDist,e,Equiv.coe_fn_mk,Finset.prod_mul_distrib]

lemma paired (P : ProbDist B) (Q : ProbDist C) (m j : ℕ) (i : Fin m) (l : Fin j)
    (f : B → C → ℝ) :
    expectDist ((iidDist P m).prod (iidDist Q j)) (fun p => f (p.1 i) (p.2 l)) =
      expectDist P (fun b => expectDist Q (f b)) := by
  rw [exp_prod]
  have h : ∀ x,expectDist (iidDist Q j) (fun y => f x (y l)) = expectDist Q (f x) :=
    fun x => iidDist_sum_coord Q (f x) l
  simp_rw [h]
  exact iidDist_sum_coord P (fun b => expectDist Q (f b)) i

lemma exp_abs (P : ProbDist A) (f : A → ℝ) :
    |expectDist P f| ≤ expectDist P (fun a => |f a|) := by
  unfold expectDist
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  simp only [abs_mul,abs_of_nonneg (P.nonneg _),le_refl]

lemma score_deviation (P : ProbDist B) (Q : ProbDist C) (g : B × C → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,∀ (m j : ℕ) (hm : 0 < m) (hj : 0 < j),
      expectDist ((iidDist (iidDist P (n+1)) m).prod (iidDist (iidDist Q (n+1)) j))
        (fun c => |score (Nat.succ_pos n) hm hj g c.1 c.2-expectDist (P.prod Q) g|) ≤ ε := by
  filter_upwards [iid_deviation (P.prod Q) g hε] with n hn
  intro m j hm hj
  let T := (flat hm).prod (flat hj)
  let M := (iidDist (iidDist P (n+1)) m).prod (iidDist (iidDist Q (n+1)) j)
  let F := fun z : Fin (n+1) → B × C =>
    expectDist (flat (Nat.succ_pos n)) (fun i => g (z i))-expectDist (P.prod Q) g
  let G := fun (c : (Fin m → Fin (n+1) → B) × (Fin j → Fin (n+1) → C)) p =>
    F (zip (c.1 (p : Fin m × Fin j).1) (c.2 p.2))
  have H : ∀ c : (Fin m → Fin (n+1) → B) × (Fin j → Fin (n+1) → C),score (Nat.succ_pos n) hm hj g c.1 c.2-expectDist (P.prod Q) g =
      expectDist T (G c) := by
    intro c;unfold G F;rw [exp_sub,exp_const];rfl
  simp_rw [H]
  refine (exp_le M (fun c => exp_abs T (G c))).trans ?_
  rw [exp_comm M T (fun c p => |G c p|)]
  apply exp_mono
  intro p
  have h := paired (iidDist P (n+1)) (iidDist Q (n+1)) m j p.1 p.2 (fun b c => |F (zip b c)|)
  exact h.le.trans ((iid_zip P Q (n+1) (fun z => |F z|)).le.trans hn)

def Slack (P : ProbDist A) (W : Channel A B) (S : ℝ) : Prop :=
  mutualInfo (jointOfChannel P W) < S ∨ mutualInfo (jointOfChannel P W) = 0

lemma zero_channel {P : ProbDist A} {W : Channel A B} (hP : ∀ a,0 < P.pmf a)
    (h : mutualInfo (jointOfChannel P W) = 0) :
    ∀ a,W a = outputMarginal P W := by
  have hf : (jointOfChannel P W).fst = P := by
    apply finite_ext; intro a
    change (∑ b,P.pmf a*(W a).pmf b)=P.pmf a
    rw [← Finset.mul_sum,ProbDist.sum_one,mul_one]
  have hh := (mutualInfo_eq_zero_iff_indep _).mp h
  rw [hf] at hh
  intro a;apply finite_ext;intro b
  exact mul_left_cancel₀ (hP a).ne' (congrArg (fun Q => Q.pmf (a,b)) hh)

lemma small_kl (P : ProbDist A) (W : Channel A B) (hP : ∀ a,0 < P.pmf a)
    (N : ℕ → ℕ) (hN : ∀ n,0 < N n) (hs : Slack P W R)
    (hR : Tendsto (fun n : ℕ => (1/((n+1 : ℕ) : ℝ))*log2 (N n : ℝ)) atTop (𝓝 R))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,expectDist (iidDist (iidDist P (n+1)) (N n))
      (fun c => klDivergence (codebookMixture (hN n) (iidChannel W (n+1)) c)
          (iidDist (outputMarginal P W) (n+1))) ≤ ε := by
  rcases hs with hs|hs
  · obtain ⟨b,hb,c,hc,h⟩ := kl_soft_covering_part2_exp_decay_asymp P W N hN hs hR
    have ht := (tendsto_mul_exp_neg hb).const_mul c
    rw [mul_zero] at ht
    filter_upwards [h,ht.eventually (gt_mem_nhds hε)] with n hn hn'
    refine hn.trans (le_trans ?_ hn'.le)
    apply mul_le_mul_of_nonneg_left _ hc.le
    exact le_mul_of_one_le_left (Real.exp_pos _).le (by simp)
  · filter_upwards with n
    apply exp_mono
    intro c
    have he : codebookMixture (hN n) (iidChannel W (n+1)) c =
        iidDist (outputMarginal P W) (n+1) := by
      rw [← out_flat]
      apply exp_ext;intro f
      rw [exp_out]
      have heq : ∀ i,iidChannel W (n+1) (c i) = iidDist (outputMarginal P W) (n+1) := by
        intro i;apply finite_ext;intro x
        simp only [iidChannel,iidDist,zero_channel hP hs]
      simp_rw [heq,exp_const]
    rw [he,(klDivergence_eq_zero_iff _ _ (fun _ h => h)).mpr rfl]
    exact hε.le

lemma small_tv (P : ProbDist A) (W : Channel A B) (hP : ∀ a,0 < P.pmf a)
    (N : ℕ → ℕ) (hN : ∀ n,0 < N n) (hs : Slack P W R)
    (hR : Tendsto (fun n : ℕ => (1/((n+1 : ℕ) : ℝ))*log2 (N n : ℝ)) atTop (𝓝 R))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,expectDist (iidDist (iidDist P (n+1)) (N n))
      (fun c => tvDistance (codebookMixture (hN n) (iidChannel W (n+1)) c)
          (iidDist (outputMarginal P W) (n+1))) ≤ ε := by
  have h2 := Real.log_pos (show (1:ℝ)<2 by norm_num)
  filter_upwards [small_kl P W hP N hN hs hR (show 0 < ε^2/Real.log 2 by positivity)] with n hn
  let M := iidDist (iidDist P (n+1)) (N n)
  let T := fun c => codebookMixture (hN n) (iidChannel W (n+1)) c
  let Q := iidDist (outputMarginal P W) (n+1)
  have ha : ∀ c,AbsCont (T c) Q := by
    intro c x hx
    have hp : ∀ i,0 < (iidDist P (n+1)).pmf (c i) := fun i => Finset.prod_pos (s := Finset.univ) fun t _ => hP (c i t)
    unfold Q at hx
    rw [← outputMarginal_iidChannel] at hx
    have hh := fun i => absCont_channel_outputMarginal (iidDist P (n+1)) (iidChannel W (n+1)) (hp i) x hx
    simp only [T,codebookMixture,hh,Finset.sum_const_zero,mul_zero]
  have H := exp_le M (fun c => pinsker_inequality (T c) Q (ha c))
  rw [exp_mul,exp_mul] at H
  have hh := mul_le_mul_of_nonneg_left hn h2.le
  rw [mul_div_cancel₀ _ h2.ne'] at hh
  have h := exp_sq M (fun c => tvDistance (T c) Q)
  change expectDist M (fun c => tvDistance (T c) Q) ≤ ε
  nlinarith only [h,H.trans hh,hε]

lemma small_gap (P : ProbDist A) (W : Channel A B) (hP : ∀ a,0 < P.pmf a)
    (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hs : Slack P W R)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,expectDist (iidDist (iidDist P (n+1))
        (floorPow2 (n+1) R*floorPow2 (n+1) Rc))
      (gap (floorPow2_pos _ hR) (floorPow2_pos _ hRc) W (outputMarginal P W)) ≤ ε := by
  have h2 := Real.log_pos (show (1:ℝ)<2 by norm_num)
  filter_upwards [small_kl P W hP _ (fun n => floorPow2_pos (n+1) hR) hs
    (tendsto_rate_floorPow2 hR) (show 0 < ε^2/Real.log 2 by positivity)] with n hn
  have h := expect_tv_likelihoodCode_le P W W (n+1) hR hRc
  dsimp only at h
  simp_rw [tvDistance_likelihoodCode_idealJoint] at h
  unfold gap
  simp only [avg]
  refine h.trans ((Real.sqrt_le_iff.mpr ⟨hε.le,?_⟩))
  refine le_trans (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ Real.log 2/2)) ?_
  field_simp
  nlinarith

lemma select (P : ProbDist A) (f : A → ℝ) : ∃ a,f a ≤ expectDist P f := by
  have hn : (Finset.univ : Finset A).Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    have hh := P.sum_one
    simp [he] at hh
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image _ f hn
  exact ⟨a,(exp_const P (f a)).symm.le.trans (exp_le P fun b => ha b (Finset.mem_univ b))⟩

lemma choose_books (P : ProbDist A) (Q : ProbDist B)
    (f g : A → ℝ) (h : B → ℝ) (u v : A × B → ℝ)
    (hf : ∀ a,0 ≤ f a) (hg : ∀ a,0 ≤ g a) (hh : ∀ b,0 ≤ h b)
    {ε : ℝ} (hf' : expectDist P f ≤ ε) (hg' : expectDist P g ≤ ε)
    (hh' : expectDist Q h ≤ ε) (hu : expectDist (P.prod Q) (fun p => |u p|) ≤ ε)
    (hv : expectDist (P.prod Q) (fun p => |v p|) ≤ ε) :
    ∃ a b,f a ≤ 5*ε ∧ g a+h b ≤ 5*ε ∧ u (a,b) ≤ 5*ε ∧ v (a,b) ≤ 5*ε := by
  let z := fun p : A × B => f p.1+g p.1+h p.2+|u p|+|v p|
  obtain ⟨⟨a,b⟩,hab⟩ := select (P.prod Q) z
  have H : expectDist (P.prod Q) z ≤ 5*ε := by
    unfold z
    rw [exp_add,exp_add,exp_add,exp_add]
    have h1 : expectDist (P.prod Q) (fun p => f p.1) = expectDist P f := by
      rw [exp_prod];simp_rw [exp_const]
    have h2 : expectDist (P.prod Q) (fun p => g p.1) = expectDist P g := by
      rw [exp_prod];simp_rw [exp_const]
    have h3 : expectDist (P.prod Q) (fun p => h p.2) = expectDist Q h := by
      rw [exp_prod];exact exp_const P (expectDist Q h)
    rw [h1,h2,h3]
    linarith only [hf',hg',hh',hu,hv]
  have h4 := hab.trans H
  dsimp only [z] at h4
  refine ⟨a,b,?_⟩
  have hu0 := abs_nonneg (u (a,b))
  have hv0 := abs_nonneg (v (a,b))
  have hu1 := le_abs_self (u (a,b))
  have hv1 := le_abs_self (v (a,b))
  have h1 := hf a
  have h2 := hg a
  have h3 := hh b
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

variable {P : ProbDist A} (L : Layers A B C D P)

noncomputable def Layers.dist (d : A → B × C → ℝ) :=
  expectDist (L.u.prod L.v) (charge (fun p => L.X p.1) d)

noncomputable def Layers.per (d : A → B × C → ℝ) :=
  expectDist (L.u.prod L.v) (charge L.Z d)

lemma Layers.eventual (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hRd : 0 ≤ Rd)
    (hu : ∀ b,0 < L.u.pmf b) (hv : ∀ c,0 < L.v.pmf c)
    (hx : Slack L.u L.X R) (hy : Slack L.u L.Y (R+Rc)) (hw : Slack L.v L.W Rd)
    (d : A → B × C → ℝ) (hd : ∀ a p,0 ≤ d a p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,∃ S : Supply P B C (n+1) (floorPow2_pos (n+1) hR)
      (floorPow2_pos (n+1) hRc) (floorPow2_pos (n+1) hRd),
      Supply.dist (Nat.succ_pos n) _ _ _ S d ≤ L.dist d + ε ∧
      Supply.per (Nat.succ_pos n) _ _ _ S d ≤ L.per d + ε := by
  let H := ∑ p : A × (B × C),d p.1 p.2
  have hH : 0 ≤ H := Finset.sum_nonneg fun _ _ => hd _ _
  have hb : ∀ a p,d a p ≤ H := fun a p =>
    Finset.single_le_sum (f := fun x : A × (B × C) => d x.1 x.2)
      (fun _ _ => hd _ _) (Finset.mem_univ (a,p))
  let δ := ε/(5*(H+1))
  have hδ : 0 < δ := by unfold δ;positivity
  have hbound : 5*δ+H*(5*δ)=ε := by
    unfold δ
    have : 0 < H+1 := by positivity
    field_simp
    ring
  have h₁ := small_gap L.u L.X hu hR hRc hx hδ
  rw [L.input] at h₁
  have h₂ := small_tv L.u L.Y hu _ (fun n => Nat.mul_pos (floorPow2_pos (n+1) hR)
      (floorPow2_pos (n+1) hRc)) hy (tendsto_rate_prod_floorPow2 hR hRc) hδ
  rw [show outputMarginal L.u L.Y = P from L.target] at h₂
  have h₃ := small_tv L.v L.W hv _ (fun n => floorPow2_pos (n+1) hRd) hw (tendsto_rate_floorPow2 hRd) hδ
  let g := charge (fun p : B × C => L.X p.1) d
  let f := charge L.Z d
  filter_upwards [h₁,h₂,h₃,score_deviation L.u L.v g hδ,score_deviation L.u L.v f hδ]
    with n h1 h2 h3 h4 h5
  have hm := floorPow2_pos (n+1) hR
  have hk := floorPow2_pos (n+1) hRc
  have hj := floorPow2_pos (n+1) hRd
  have hi := Nat.mul_pos hm hk
  obtain ⟨x,y,hx',hy',hd',hp'⟩ := choose_books _ _
    (gap hm hk L.X P)
    (fun c => tvDistance (codebookMixture hi (iidChannel L.Y (n+1)) c) (iidDist P (n+1)))
    (fun c => tvDistance (codebookMixture hj (iidChannel L.W (n+1)) c)
      (iidDist (outputMarginal L.v L.W) (n+1)))
    (fun c => score (Nat.succ_pos n) hi hj g c.1 c.2-L.dist d)
    (fun c => score (Nat.succ_pos n) hi hj f c.1 c.2-L.per d)
    (fun _ => exp_nn _ fun _ => tvDistance_nonneg _ _) (fun _ => tvDistance_nonneg _ _)
    (fun _ => tvDistance_nonneg _ _) h1 h2 h3 (h4 _ _ hi hj) (h5 _ _ hi hj)
  obtain ⟨S,hS,hT⟩ := L.fixed (Nat.succ_pos n) hm hk hj d x y hH hd hb
  refine ⟨S,hS.trans ?_,hT.trans ?_⟩
  · unfold g at hd'
    linarith only [hd',mul_le_mul_of_nonneg_left hx' hH,hbound]
  · unfold f at hp'
    linarith only [hp',mul_le_mul_of_nonneg_left hy' hH,hbound]

end InfoTheory.PaperProofs.RdpLimitedCommonRandomness.BalancedChannel
