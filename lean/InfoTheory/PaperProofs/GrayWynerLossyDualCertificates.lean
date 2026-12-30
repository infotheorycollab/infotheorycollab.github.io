import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Bayes
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.BinaryLayers
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.BlockLower
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.BlockSource
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Body
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Boundary
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Broadcast
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Capable
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Cardinality
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.ChainCost
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.ChainTerm
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.CodeConverse
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.CommonHull
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Compression
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Conditioning
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Coupling
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Criterion
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Cuts
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.DecoderMaps
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Descent
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Deterministic
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.DiagonalExact
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.DiagonalLow
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.DiagonalWeights
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Dual
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Equivalence
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.ErasureConverse
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.ErasureRisk
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.FloorLoss
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.FullInformation
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.GapDerivative
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.GapPositive
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Grouping
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.IndexedSplit
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Information
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.InteriorSupport
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Layers
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Marginals
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Minimax
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.MomentHull
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Multipliers
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Nair
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Nested
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Operational
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.OperationalSandwich
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.PackedLoss
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Packing
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.PadCodes
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Placement
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Posterior
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.PrefixInformation
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Prices
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.PrivateBound
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.PrivateHull
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.PrivateInfo
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.ProductAverage
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.ProductEnvelope
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.ProductPrice
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Quadrant
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.RateLP
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.RateMinimum
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.RateMix
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.RawCost
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Realization
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Regimes
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Region
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.RegularLimit
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Regularization
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.ScaledDual
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.SignChange
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Signal
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.SignalInfo
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.SignalRegion
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.SingleDecoder
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.SinglePoint
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Slack
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.SliceDual
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.SliceEncoders
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Splitting
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Strong
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Superadditivity
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.SupportPrice
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.SymbolCost
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Tangency
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.TangentRoot
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Tensor
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.TensorEntropy
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.TensorRisk
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.TimeShare
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Transfer
import Lean.Util.CollectAxioms

/-! Analytic results for lossy Gray–Wyner coding with decoder side information.
The operational results take the cited coding theorems as explicit hypotheses.
The interval certificates for the binary examples are checked separately. -/

open InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Lean in
run_cmd do
  let env ← getEnv
  let root : Name := `InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport
  let mut count : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if root.isPrefixOf mod then
      for decl in data.constants do
        if decl.isTheorem then
          count := count + 1
          for ax in ← collectAxioms decl.name do
            unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
              throwError "{decl.name} depends on unexpected axiom {ax}"
  unless count > 0 do
    throwError "No Gray–Wyner support theorems imported"
  logInfo m!"Audited {count} support theorems"
  for n in #[``Signal.recouple, ``Signal.inner_eq, ``Signal.bounded_encoders, ``Signal.closed_convex,
      ``Signal.duality, ``Moments.weak_duality, ``Block.strong, ``Broadcast.certificate,
      ``Binary.placement, ``Binary.diagonal, ``Operational.regularization, ``Operational.equality,
      ``Raw.superadditive, ``Raw.product_eq] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on unexpected axiom {ax}"
