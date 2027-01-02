import Claim
import Kernel
import BridgeAlgebra
import Common
import GridSort
import BlockProj
import Basis
import RunWord
import PosOps
import SeriesBase
import LinearDef
import BridgeMap
import GridLabels
import BlockTouch
import BridgeNat
import BridgeLow
import BridgeLower
import Weights
import Euler
import BridgeJet
import BridgeCone
import BridgeProbe
import GridWeight
import BlockLayout
import Agreement
import InverseJet
import BridgeOperator
import BridgeTriangular
import GridTransform
import BlockDescent
import BlockCut
import GridJet
import BridgeLinear
import BridgeFinal
import Signed
import GridOp
import BlockCount
import BridgeAll
import Weighted
import Cells
import GridFinal
import BlockBinary
import BlockSub
import Orbit
import Representative
import InverseSeries
import BlockFinal
import Support
import RationalPart
import Link
import RegularCorrection
import Recovery
import Eliminate
import Components
import Absorption
import PositiveRhs
import Examples
import Theorem
import G21Geom
import Coordinates
import Four
import Identity
import G21Deriv
import Rows
import G21Match
import G21Weight
import G21Table
import G21Eval
import G21Lift
import G21Return
import G21KLead
import G21KRem
import G21HMain
import G21NBase
import G21TColumns
import G21KCoeff
import G21N
import G21TParts
import G21KEight
import G21TFactors
import G21KDelta
import G21T

import Lean
open SimpleTwoSided

-- Check the unbundled statements against the constants with every implicit
-- argument exposed. The only side condition allowed in the result is n >= 1.
example : ∀ n : ℕ, 1 ≤ n → ∃ g : ℕ → ℕ → ℕ, enumerator n = expansion n g :=
  @G21F.claim_from_rows
example : ∀ n : ℕ, 1 ≤ n →
    ∃ g : ℕ → ℕ → ℕ, enumerator n = expansion n g ∧
      ∀ h : ℕ → ℕ → ℕ, enumerator n = expansion n h →
        ∀ i j : ℕ, 2*i+j ≤ n-1 → h i j = g i j :=
  @G21H.main

#print G21H.main
#print G21F.claim_from_rows
#print G21F.signed_induction
#print Formal.G21L3.Earlier
#print Basis.unique
#print axioms G21H.main

open Lean in
set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let project : List Name := [`Claim, `Kernel, `BridgeAlgebra, `Common, `GridSort, `BlockProj, `Basis, `RunWord, `PosOps, `SeriesBase, `LinearDef, `BridgeMap, `GridLabels, `BlockTouch, `BridgeNat, `BridgeLow, `BridgeLower, `Weights, `Euler, `BridgeJet, `BridgeCone, `BridgeProbe, `GridWeight, `BlockLayout, `Agreement, `InverseJet, `BridgeOperator, `BridgeTriangular, `GridTransform, `BlockDescent, `BlockCut, `GridJet, `BridgeLinear, `BridgeFinal, `Signed, `GridOp, `BlockCount, `BridgeAll, `Weighted, `Cells, `GridFinal, `BlockBinary, `BlockSub, `Orbit, `Representative, `InverseSeries, `BlockFinal, `Support, `RationalPart, `Link, `RegularCorrection, `Recovery, `Eliminate, `Components, `Absorption, `PositiveRhs, `Examples, `Theorem, `G21Geom, `Coordinates, `Four, `Identity, `G21Deriv, `Rows, `G21Match, `G21Weight, `G21Table, `G21Eval, `G21Lift, `G21Return, `G21KLead, `G21KRem, `G21HMain, `G21NBase, `G21TColumns, `G21KCoeff, `G21N, `G21TParts, `G21KEight, `G21TFactors, `G21KDelta, `G21T]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    IO.println s!"PATH\t{mod}\t{← findOLean mod}"
    if !project.contains mod then continue
    for n in data.constNames, localInfo in data.constants do
      let some info := env.find? n | throwError "missing {n}"
      unless localInfo.name == n && localInfo.type == info.type &&
          localInfo.value? == info.value? do
        throwError "local declaration differs from imported declaration: {mod} {n}"
      let axs ← collectAxioms n
      for ax in axs do
        unless [`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "disallowed axiom {n}: {ax}"
      IO.println s!"CONST\t{mod}\t{n}\t{axs}"
      for dep in info.getUsedConstantsAsSet do
        let some idx := env.getModuleIdxFor? dep | continue
        if project.contains env.header.moduleNames[idx.toNat]! then
          IO.println s!"EDGE\t{n}\t{dep}"
  IO.println "G21H-COMPLETE"
