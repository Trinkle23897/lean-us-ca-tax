import TaxLaw.TransitionTaxPayments

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California (Date)
structure TransitionInversion where
  firstExpatriation : Date
  firstSurrogate : Date
  treatedDomestic : Bool
  bothStatusesConfirmed7874 : Bool
  deriving Repr, ToJson, FromJson
def inversionWindow (d : Date) := d.valid && 20171222 ≤ d.stamp && d.stamp < 20271222
def recaptureTransition (i : TransitionInversion) (year : Nat) :=
  i.firstExpatriation.year == year && i.bothStatusesConfirmed7874 && !i.treatedDomestic &&
    inversionWindow i.firstExpatriation && inversionWindow i.firstSurrogate
def reitEarlyInclusion : Overseas.EarlyDue → Bool
  | .none | .penaltyForMissed => false
  | _ => true
def reitPortion965 (p : Current965) : Nat :=
  let n := p.unextendedTaxPeriodReviewed-p.originalReturnYear
  let through := if reitEarlyInclusion p.event then 100 else Overseas.cumulative (n+1)
  through-Overseas.cumulative n
structure TaxOnPastProfits where
  historic : TransitionRate
  current : Current965
  assetBasisAndRegulatoryAntiAvoidanceVerified : Bool
  return6037SChannel : Bool := false
  inversion : Option TransitionInversion := none
  isREIT : Bool := false
  effectiveNOLElection : Bool := false
  deriving Repr, ToJson, FromJson
def linked965 (z : TaxOnPastProfits) :=
  let c := z.current
  let h := z.historic
  z.assetBasisAndRegulatoryAntiAvoidanceVerified && taxYearsVerified h && validCurrent965 c &&
    ((c.originalReturnYear == 2017 && h.daysFollowing == 0) ||
     (c.originalReturnYear == 2018 && h.daysFollowing > 0)) &&
    (!(c.account matches .deferredS _ | .triggeredEarlier _ _) || z.return6037SChannel) &&
    (!(c.account matches .reitSpread) || (z.isREIT && !c.timelyInstallmentElection))
def deferredAndRecaptured965 (z : TaxOnPastProfits) : List Finding :=
  let ok := linked965 z
  let r := historicTaxAmounts z.historic
  let x := z.current
  let recaptured := ok && z.inversion.any (fun i => recaptureTransition i x.unextendedTaxPeriodReviewed)
  let reit := ok && z.isREIT
  let m := reit && (x.account matches .reitSpread)
  let portion := (reitPortion965 x : Rat)/100
  let spread := fun (pct : Rat) => insuranceAmount m (r.gross*pct/100)
  let n := insuranceAmount (ok && z.effectiveNOLElection)
  let net := r.gross-r.deduction
  let protect := n (net+r.grossUp)
  let early := m && reitEarlyInclusion x.event
  [insuranceAmount (ok && z.return6037SChannel) r.gross ++ insuranceAmount (ok && z.return6037SChannel) r.deduction ++ instructionIf (ok && z.return6037SChannel) "S corporation files both amounts and supplies each owner’s pro rata share.",
   dateIf ok (ISO.afterMonths x.originalFiled 72) ++ instructionIf ok "Earliest expiration. Apply any longer limitation.",
   optionalDate (z.inversion.map (·.firstExpatriation)),
   insuranceAmount recaptured (35*r.deduction/100),
   amountIf recaptured 0,
   instructionIf (z.inversion.any (·.treatedDomestic)) "Section 7874(b) domestic status exempts this inversion.",
   optionalDate (z.inversion.map (·.firstSurrogate)),
   insuranceAmount reit r.gross,
   amountIf reit 0 ++ instructionIf reit "Ignore the increase in §856(c)(2) and (3) gross-income tests.",
   insuranceAmount m (r.gross*portion),
   spread 8,
   spread 15,
   spread 20,
   spread 25,
   countIf m x.originalReturnYear ++ instructionIf m "Prescribed election by original inclusion return deadline.",
   instructionIf m "REIT spreads income under §857(b).",
   transitionRatio m portion,
   insuranceAmount m r.other ++ insuranceAmount m r.liquid,
   insuranceAmount m (r.other*portion) ++ insuranceAmount m (r.liquid*portion),
   instructionIf m "Coordinate §965(m) text with Treas. Reg. §1.965-7(d)(4), which bars a concurrent §965(h) election.",
   insuranceAmount early (r.gross*portion) ++ instructionIf early "Include remaining income the day before the event. Tax due on event or day before bankruptcy petition.",
   protect,
   protect ++ instructionIf (ok && z.effectiveNOLElection) "Exclude from §172 loss computation.",
   protect ++ instructionIf (ok && z.effectiveNOLElection) "Exclude from taxable income subject to loss carryovers or carrybacks.",
   protect,
   n net,
   n r.grossUp,
   instructionIf (ok && z.effectiveNOLElection) "Original election due by extended return deadline.",
   reviewIf (!ok) "Review combined timing, classes, E&P adjustments, effective elections and regulations.",
   instructionIf ok "Apply §§1.965-2 and 1.965-5 and any effective basis election to stock, E&P and later distributions.",
   instructionIf ok "Disregard specified avoidance transactions and impermissible changes in entity classification or accounting methods."]
def inclusionAndCollectionRows (x : TaxOnPastProfits) :=
  unitIncome965 x.historic.pool ++ transitionCashRows x.historic ++ transitionTaxRows x.historic ++
    election965H x.current ++ election965I x.current ++ deferredAndRecaptured965 x
def transitionWithStateFiling : TaxOnPastProfits :=
  let c : Current965 :=
    ⟨2018,2025,⟨2019,10,15⟩,⟨115650,5000⟩,⟨105000,5000⟩,.original,true,798750,0,false,.none,true⟩
  {historic := estimatedTransition,current := c,assetBasisAndRegulatoryAntiAvoidanceVerified := true,
   inversion := some ⟨⟨2025,6,1⟩,⟨2025,6,1⟩,false,true⟩,effectiveNOLElection := true}
def annualTransition (cause : FirstSTrigger) : TaxOnPastProfits :=
  let p := {closingGroup965 with exampleUnit := closingForeignUnit 210000 210000,others := [],affiliates := []}
  {historic := {estimatedTransition with pool := p},current := triggeredShares965 cause,
   assetBasisAndRegulatoryAntiAvoidanceVerified := true,return6037SChannel := true}
def reitSchedule965 (cause : Overseas.EarlyDue) : TaxOnPastProfits :=
  let c := {transitionWithStateFiling.current with
    unextendedTaxPeriodReviewed := 2024,account := .reitSpread,
    timelyInstallmentElection := false,previouslyPaidCents := 0,event := cause}
  {historic := (annualTransition .stillDeferred).historic,current := c,
   assetBasisAndRegulatoryAntiAvoidanceVerified := true,isREIT := true}
theorem recapture_dates_and_reit_spread :
    inversionWindow ⟨2027,12,21⟩ = true ∧ inversionWindow ⟨2027,12,22⟩ = false ∧
    reitPortion965 (reitSchedule965 .none).current = 20 ∧
    reitPortion965 (reitSchedule965 (.saleSubstantiallyAll true)).current = 45 :=
  by decide +kernel
def additional965 (bad : Bool) :=
  let x := transitionWithStateFiling.current
  (transitionLiability {x with
    unextendedTaxPeriodReviewed := 2024,previouslyPaidCents := 585750,
    additionallyAssessed := 1000,negligenceDisregardOrFraud := bad}).map
     (fun a => (a.payableRegularCents,a.extraOnDemandCents,a.remainingCents))
theorem seventh_installment_and_deficiency :
    additional965 false = some (213000,75000,291250) ∧
    additional965 true = some (213000,100000,266250) ∧
    (transitionLiability transitionWithStateFiling.current).map (·.payableRegularCents) = some 266250 :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
