import TaxLaw.TimeValueCharacter

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open Markets (Offset Protection)
open California (Date)

inductive HedgeLink where
  | taxpayer | attributed267or707 (avoidancePurpose : Bool) | other
  deriving DecidableEq, Repr, ToJson, FromJson

structure DebtExemption where
  principalUnconditional : Bool
  interest860G : Bool
  convertsToRelatedEquity : Bool
  hedgeOfThisDebt : Bool
  deriving Repr, ToJson, FromJson

def qualifiesDebtExclusion (d : DebtExemption) :=
  d.principalUnconditional && d.interest860G && !d.convertsToRelatedEquity

/-- One selected appreciated lot. The base protection's other-risk
    field excludes the separately specified replacement. Subsequent
    actual dispositions must be booked using the resulting basis. -/
structure PositionedSale where
  position : Markets.Hedge
  basis : Nat
  actor : HedgeLink := .taxpayer
  qualifyingDebtDetails : Option DebtExemption := none
  activeTrust : Bool := false
  trustSubstantiallyExemptDebt : Bool := false
  replacement : Option Protection := none
  laterDisposed : Option Date := none
  selectedLotAndPostClosingFactsVerified : Bool
  deriving Repr, ToJson, FromJson

def replacementInWindow (x : PositionedSale) :=
  x.position.protection.closed.any (fun c => x.replacement.any
    (fun p => c.stamp ≤ p.opened.stamp && p.opened.stamp ≤ (California.Statute.plusDays 59 c).stamp))

def applySubstitute (x : PositionedSale) : Option Markets.Hedge := do
  let h := x.position
  let p := h.protection
  guard (x.selectedLotAndPostClosingFactsVerified && Markets.validProtection p &&
    Markets.possible h.acquired p.opened &&
    h.unmarketableSoleSaleContractSettled.all (fun d => Markets.possible p.opened d && h.offsetKind == .fixedDeliver) &&
    x.laterDisposed.all (fun d => d.valid && d.stamp ≥ p.continuousHoldingThrough.stamp) &&
    x.replacement.all (fun q => q.opened.valid && q.continuousHoldingThrough.valid &&
      q.opened.stamp ≥ p.opened.stamp && q.continuousHoldingThrough.stamp ≥ q.opened.stamp &&
      q.closed.all (fun d => d.valid && d.stamp≥q.opened.stamp) &&
      x.laterDisposed.all (fun d => d.stamp ≥ q.continuousHoldingThrough.stamp)))
  let risk := p.otherRiskReduction60Days || (replacementInWindow x && !x.replacement.any Markets.kept)
  let attributed := h.samePersonOrAttributed && (x.actor == .taxpayer || x.actor == .attributed267or707 true)
  let straight := (x.qualifyingDebtDetails.map qualifiesDebtExclusion).getD h.qualifiedStraightDebtOrHedge
  return {h with
    stockDebtOrPartnership := if x.activeTrust then !x.trustSubstantiallyExemptDebt else h.stockDebtOrPartnership,
    qualifiedStraightDebtOrHedge := straight,samePersonOrAttributed := attributed,
    protection := {p with otherRiskReduction60Days := risk}}

def substitutedSale (x : PositionedSale) :=
  (applySubstitute x).map (fun h => Markets.protectLot h x.basis)

def forwardSaleRows (x : PositionedSale) : TradeRows :=
  let assessed := applySubstitute x
  let h := assessed.getD x.position
  let p := h.protection
  let ok := assessed.isSome
  let d := Markets.protectLot h x.basis
  let triggered : Bool := ok && d.constructiveGain > 0
  let candidate : Bool := ok && h.stockDebtOrPartnership && h.spot>x.basis
  let usual := candidate && Markets.usuallySale h
  let debt := x.qualifyingDebtDetails.getD ⟨false,false,true,false⟩
  let offset := h.offsetKind
  let matched := fun k => usual && offset == k
  let close := p.closed.getD p.opened
  let last := California.Statute.plusDays 59 close
  let promptly : Bool := p.closed.isSome && close.stamp ≤ 20260130
  let substitute := x.replacement.getD p
  let entering := replacementInWindow x
  let replace := entering && promptly && Markets.kept substitute
  let recheck := triggered && x.laterDisposed.any (fun t => p.closed.all (fun z => z.stamp>t.stamp))
  [[impactIf ok d.income,checkIf (!ok) "Verify lot selection, contract, replacement and post-close holding facts"],
   [valueIf triggered d.constructiveGain,dateIf triggered p.opened],
   [traceIf triggered "Account for constructive disposition afterward"],[valueIf triggered d.newCost],
   [dateIf triggered d.beginPeriod],[traceIf ok "Test position and exceptions"],
   [valueIf candidate (h.spot-x.basis)],
   [traceIf (h.qualifiedStraightDebtOrHedge || h.markedToMarket) "Excluded position"],
   [traceIf (h.qualifiedStraightDebtOrHedge && !debt.hedgeOfThisDebt) "Qualified straight debt"],
   [traceIf debt.principalUnconditional "Specified principal"],[traceIf debt.interest860G "Qualified interest"],
   [traceIf (!debt.convertsToRelatedEquity) "Nonconvertible into issuer or related stock"],
   [traceIf (h.qualifiedStraightDebtOrHedge && debt.hedgeOfThisDebt) "Hedge of exempt debt"],
   [traceIf h.markedToMarket "Already marked"],[traceIf candidate "Direct or derivative financial position"],
   [traceIf candidate "Test offsetting transaction"],[dateIf usual p.opened],
   [traceIf (matched .shortIdentical) "Short substantially identical property"],
   [traceIf (matched .oppositeSwap) "Offsetting notional contract"],
   [traceIf (matched .fixedDeliver) "Fixed future or forward delivery"],
   [traceIf (matched .acquireAgainstShortOrOffset) "Acquire against appreciated short or offsetting position"],
   [traceIf (matched .prescribedEquivalent) "Prescribed equivalent"],
   [dateIf (usual && h.unmarketableSoleSaleContractSettled.any (ISO.within p.opened 12))
     (h.unmarketableSoleSaleContractSettled.getD p.opened)],
   [traceIf (usual && Markets.kept p) "Disregard closed offset"],
   [dateIf promptly close],[dateIf (promptly && p.continuousHoldingThrough.stamp≥last.stamp) last],
   [traceIf (promptly && !p.otherRiskReduction60Days) "No disqualifying diminished risk during holding window"],
   [traceIf entering "Test replacement hedge"],[dateIf promptly close],
   [dateIf entering substitute.opened],[traceIf entering "Otherwise diminishes original risk"],
   [dateIf (entering && substitute.closed.any (·.stamp ≤ 20260130)) (substitute.closed.getD close)],
   [traceIf replace "Own 60-day holding and risk tests satisfied"],[traceIf replace "Ignore replacement in original risk test"],
   [traceIf (x.actor == .attributed267or707 true) "Related person treated as actor"],
   [traceIf (x.actor != .taxpayer && x.actor != .other) "Section 267(b) or 707(b) relationship"],
   [traceIf (x.actor == .attributed267or707 true) "Transaction has avoidance purpose"],
   [traceIf usual "Use contract definitions"],
   [traceIf (matched .fixedDeliver) "Substantially fixed delivery quantity and price"],
   [traceIf (matched .oppositeSwap) "Both offsets present"],
   [traceIf (matched .oppositeSwap) "Pay substantially all yield and appreciation"],
   [traceIf (matched .oppositeSwap) "Receive reimbursement for substantially all decline"],
   [traceIf recheck "Position disposed of before offset closes"],[valueIf triggered d.constructiveGain],
   [dateIf (triggered && x.laterDisposed.isSome) (x.laterDisposed.getD close)],
   [traceIf recheck "Offset still outstanding"],[dateIf recheck (x.laterDisposed.getD close),
     traceIf recheck "Retest other appreciated lots immediately after this disposition"],
   [traceIf (x.activeTrust && !x.trustSubstantiallyExemptDebt) "Actively traded trust treated as stock"],
   [traceIf ok "Use actual sale lot-identification method"],
   [checkIf (!ok) "Review applicable constructive sale regulations"]]

def renewedShareLock (day : Nat) : PositionedSale :=
  let p := Markets.lockShares 4
  {position := p.stock,basis := p.prior.federal,
   replacement := some ⟨⟨2026,1,6⟩,some ⟨2026,1,day⟩,⟨2026,4,1⟩,false⟩,
   selectedLotAndPostClosingFactsVerified := true}

theorem second_hedge_uses_original_year_deadline :
    (substitutedSale (renewedShareLock 30)).map (·.constructiveGain) = some 0 ∧
    (substitutedSale (renewedShareLock 31)).map (·.constructiveGain) = some 190000 ∧
    (substitutedSale {renewedShareLock 31 with actor := .attributed267or707 false}).map
      (·.constructiveGain) = some 0 := by decide +kernel

end TaxLaw.BusinessCreditsLaw
