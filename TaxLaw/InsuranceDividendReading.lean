import TaxLaw.GroupPolicyStatements
import TaxLaw.CompanyBusinessTests

namespace TaxLaw.CorporateEarningsLaw
open BondLaw
open California (Date)

def insurerRatio (ok : Bool) (f : Rat) := ratioIf (ok && f.num ≥ 0) f.num.toNat f.den

def oldDividendRows (x : InsurerReceipt) : List Finding :=
  let timing := historicalInsurerYear x
  let window := oldCarrierYear timing
  let elected := window && priorElection x.historicalReturns
  let applicable := elected && (earlierYears timing).2.1
  let openYear := elected && x.assessmentOrRefundOpen
  let electedDRD := (amountsFromInsurer x).getD (0,1)
  [ratioIf applicable 4 5 ++
     insuranceAmount (applicable && (amountsFromInsurer x).isSome) (moneyOfFraction electedDRD),
   instructionIf elected "Election covers the controlled group by express return, reporting and payment in at least one eligible year.",
   countIf window 180,
   instructionIf elected "The taxpayer accepts the application and filing conditions.",
   ratioIf applicable 4 5 ++
     instructionIf applicable "Apply to open assessments or refunds and pending dividend or related expense disputes.",
   countIf (openYear && x.dueAfterAct ≤ 180) 180 ++
     instructionIf openYear "File or amend each open-year return and remit the amount due.",
   countIf (openYear && x.dueAfterAct > 180) x.dueAfterAct.toNat,
   instructionIf applicable "Exclude the elected dividend deduction from the §24425 calculation.",
   instructionIf elected "Election irrevocable. No additional insurance dividend deduction by refund, credit or offset."]

def premiumRatioRows (valid : Bool) (x : InsurerPayment) : List Finding :=
  let f := x.firm
  let t := target24410 f.startYear
  let p := averages f.all25105 true
  let i := averages f.all25105 false
  let middle := valid && 10*p > i && p < t*i
  [insuranceAmount (valid && entitledPayment x) (adjustedDividend x),
   ratioIf (valid && p ≥ t*i) 1 1,
   insurerRatio middle (dividendWeight f),insuranceAmount middle p,insuranceAmount middle (t*i),
   ratioIf (valid && 10*p ≤ i) 0 1,
   instructionIf valid "Use all §25105 insurers in the controlled group.",
   insuranceAmount valid p ++ insuranceAmount valid i ++
     instructionIf valid "Average the prior five periods, annualizing younger insurers before addition. Use the adopted filing or financial year and obtain written consent for changes.",
   insurerRatio valid t]

def coveredRiskRows (valid : Bool) (x : InsurerPayment) (current : InsurerYear) : List Finding :=
  let group := valid && current.groupRisks?.isSome
  let m := current.groupRisks?.getD casualtyGroup
  let casualty := match m.totalRisk with | .casualty _ => true | _ => false
  let premium : Rat := (m.totalWeightedPremium : Rat)/current.scale
  let member := relatedPart m
  let byReserves := premium * riskPart m
  [instructionIf group "Insurer covers a group member's risks.",
   insuranceAmount group (x.dividend * member),
   insurerRatio group (premiumPart m),
   insurerRatio (group && casualty) (riskPart m) ++
     instructionIf (group && casualty) "Use discounted loss and expense underwriting risk reserves per RBC instructions.",
   insurerRatio (group && !casualty) (riskPart m) ++
     instructionIf (group && !casualty) "Aggregate life, accident and health reserves, deposit liabilities and claims.",
   insuranceAmount group (premium * member),
   insuranceAmount group (premium * premiumPart m),
   insuranceAmount (group && casualty) byReserves,
   insuranceAmount (group && !casualty) byReserves,
   insuranceAmount group (current.investmentAfterAdjustments * externalRatio current),
   insuranceAmount group ((m.includesAffiliateAssumptionsOriginatingOutside : Rat)/current.scale)]

def statementRows (x : InsuranceLedger) (s : InsurerYear) (ok : Bool) : List Finding :=
  let current := x.current
  let p := current.portfolio
  let prem := current.premiums.map (·.premium)
  let line := fun z => insurerRatio ok ((multiplier z).getD 0)
  let allWeights := prem.flatMap (fun b => line b.classified)
  let other := prem.flatMap fun b =>
    match b.classified with | .otherPrescribed .. => line b.classified | _ => []
  let amount := fun (f : Reinsurance → Nat) => amountIf ok (prem.map f).sum
  let manualDate : Date := ⟨max x.first.year 2004,1,1⟩
  [instructionIf ok "Apply the statutory annual statement classifications.",
   insuranceAmount ok ((s.totalWeightedPremium : Rat)/s.scale) ++ allWeights,
   amount (·.directWritten),amount (·.assumed),amount (·.ceded),
   insuranceAmount ok (netToGroup s false),
   balanceIf ok ((investments p).getD 0) ++
     instructionIf ok "Start with statement interest, dividends, realized gains and losses and rent.",
   amountIf ok p.groupLossExceptReinsurance,
   amountIf ok (p.groupDividends-p.eliminatedGroupDividendsAlready),
   balanceIf ok p.includedInCombinedReportOtherwise,
   dateIf ok manualDate,
   instructionIf ok "Determine the commonly controlled group under §25105.",
   instructionIf ok "FTB may prescribe regulations on weighting factors and portfolio adjustments.",
   instructionIf ok "Use the prescribed comparable weight for a new line of insurance." ++ other,
   instructionIf (ok && current.regAgainstManipulation) "Apply the regulatory adjustment against manipulation for avoidance.",
   instructionIf (ok && current.regAgainstDistortion) "Apply the regulatory adjustment against significant distortion."]

def insuranceReceiptRows (x : InsurerReceipt) : List Finding :=
  let book := insurerBook x.books
  let s := (book.map Prod.snd).getD (InsurerYear.mk 0 0 none 1)
  let payment := statePaymentFromBooks x
  let f := payment.getD (insurerDividend 0)
  let eligibleYear := x.books.first.year ≥ 2004 || filedForOldYears x
  let ok := payment.isSome
  let new := ok && x.books.first.year ≥ 2004
  let eligible := new && entitledPayment f
  let drd := (amountsFromInsurer x).getD (0,1)
  [insuranceAmount new (moneyOfFraction drd) ++
     reviewIf (eligibleYear && !ok) "Verify ownership in each class at payment, insurer statements, regulatory weights, group histories, ratios and dates.",
   insuranceAmount eligible (adjustedDividend f),
   ratioIf (eligible && x.books.first.year < 2008) 4 5,
   ratioIf (eligible && x.books.first.year ≥ 2008) 17 20] ++
  oldDividendRows x ++ premiumRatioRows ok f ++ coveredRiskRows ok f s ++ statementRows x.books s book.isSome
end TaxLaw.CorporateEarningsLaw
