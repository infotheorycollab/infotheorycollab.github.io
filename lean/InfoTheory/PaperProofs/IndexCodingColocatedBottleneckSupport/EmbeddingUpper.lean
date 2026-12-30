import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.FragmentRate
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.TightDistance
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.GroupGadgetAchieve
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open InfoTheory.Known.Certificates.IndexCodingSingleLetter
open Gadget Filter
namespace Route
variable {n m d a : ℕ} [NeZero n] {G : IndexCodingInstance m} {g : Space n}
variable {w : Label n → ℕ}

def Lift (G : IndexCodingInstance m) (w : Label n → ℕ) (a : ℕ) : Prop :=
  ∀ t M : ℕ, 0 < M → M ≤ 2^t → Code n w t M → M ^ a ≤ alpha G t

theorem rate_of_layout (L : Lift G w a) (hden : InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Density n)
    (hg : ∀ l, 1 ≤ weight g l) (hd : 0 < d) (hw : ∀ l, (w l:ℝ) = d * weight g l)
    {R : ℝ} (hR : 0 ≤ R) (hr : R < (1-coneDist g)/(1+2*coneDist g)) :
    (a:ℝ)*R ≤ m - indexCodingBroadcastRate G := by
  have he : 0 ≤ coneDist g := Metric.infDist_nonneg
  have hr1 : R ≤ 1 := hr.le.trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
  obtain ⟨u,hu,e⟩ := (almost_cone n).closed.exists_infDist_eq_dist
    ⟨0,(almost_cone n).zero⟩ g
  have hnear (A) : |u A - g A| ≤ coneDist g := by
    rw [coneDist,e,dist_comm,← Real.dist_eq]
    exact dist_le_pi_dist _ _ _
  apply packed_rate
  filter_upwards [Gadget.achieve hden hu hnear he hg hd hw hR hr] with t ht
  obtain ⟨C⟩ := ht
  refine L t _ (msg_pos t R) (max_le (Nat.one_le_pow _ _ (by decide)) ?_) C
  apply (Nat.cast_le (α:=ℝ)).mp
  refine (Nat.floor_le (by positivity)).trans ?_
  rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_of_le_one_right (Nat.cast_nonneg t) hr1)

theorem upper (L : Lift G w a) (hden : InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Density n)
    (hg : ∀ l, 1 ≤ weight g l) (hd : 0 < d) (hw : ∀ l, (w l:ℝ) = d * weight g l) :
    indexCodingBroadcastRate G - ((m:ℝ)-a) ≤ 3*a*coneDist g := by
  have he : 0 ≤ coneDist g := Metric.infDist_nonneg
  have h0 := nonneg_saving G
  by_contra! hk
  have ha : 0 < (a:ℝ) := by
    by_contra! h
    have : (a:ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    rw [this] at hk
    linarith
  have hl : ((m:ℝ)-indexCodingBroadcastRate G)/a < 1-3*coneDist g :=
    (div_lt_iff₀ ha).mpr (by linarith)
  obtain ⟨R,hr,hr'⟩ := exists_between hl
  have hR : 0 ≤ R := (div_nonneg h0 ha.le).trans hr.le
  have ht := rate_of_layout L hden hg hd hw hR (hr'.trans_le
    ((le_div_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg (coneDist g)])))
  linarith only [ht,(div_lt_iff₀ ha).mp hr]

end Route

open Lean in
run_cmd do
  for n in #[``Route.Lift, ``Route.rate_of_layout, ``Route.upper] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
