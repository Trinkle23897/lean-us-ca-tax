import TaxLaw.CreditReports
import TaxLaw.CaliforniaWorkCredit
import TaxLaw.IndexedPersonalUnits

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open FilingCredit (CreditCA)
open ParentLaw (WorkCA)

-- The historical table question is independent of the 2025 return.
-- For a later year after 2019 provide the previous year's recomputed
-- tail and the FTB phase percentage for a recalculation year.
structure TailTableYear where
  year : Nat
  firstWage15 : Nat
  previous : Option FilingCredit.Tail
  recalcPhaseBP : Option Nat
  juneAdjustmentBP : Int
  initialScaledCredit : Nat
  income : Nat
  historicalFactorBP : Nat
  deriving Repr, ToJson, FromJson

def alternateFor (x : TailTableYear) (k : Nat) : Option FilingCredit.Tail := do
  let (p,mode) ← FilingCredit.alternateBasis x.year x.firstWage15 k
  if mode == .asPrinted then return p
  let previous ← x.previous
  let rate ← if mode == .keepPriorRate then some previous.phaseBp else x.recalcPhaseBP
  return FilingCredit.newTail previous mode x.juneAdjustmentBP rate

def amountsAndRates (e : TailTableYear) (k marker : Nat) : List EstimateLine :=
  let time := if marker == 2019 then e.year ≥ 2019 else e.year == marker
  let cost := alternateFor e k
  let p := cost.getD (FilingCredit.tail19 k)
  let lower := time && cost.isSome && FilingCredit.changeAmounts p e.initialScaledCredit e.historicalFactorBP
  let percentages := lower && FilingCredit.changeRates p e.initialScaledCredit e.historicalFactorBP e.income
  [taxLine percentages "Substitute both percentages." ++
    missingEstimate (time && cost.isNone) "Supply the indexed amounts and any required FTB phase percentage.",
   [clause percentages False (.rate p.creditBp 10000),clause percentages False (.rate p.phaseBp 10000)],
   taxLine lower "Substitute both thresholds.",
   baseLine lower p.sharedPeak]

structure BenefitFilings where
  work : WorkCA
  budget : FilingCredit.AuditBudget
  stateTaxBeforeTheseCredits : Nat
  otherOutstanding : Nat
  historicalTable : TailTableYear
  program : FilingCredit.StateProgram
  comparison : FilingCredit.RefundFacts
  ftbInstrument : FilingCredit.Instrument
  emergencyFiled : Bool
  revisedOrRepealed : Bool
  requestedItinDocuments : Bool
  usesItin : Bool
  receivedSSN : Bool
  approvalToProvidePlacement : Bool
  placementDataNeeded : Bool
  obtainedData : Bool
  useDirectlyConnected : Bool
  familyIncomeForPoverty : Int
  povertyThreshold : Nat
  estimatedFederalCredit : Nat
  deriving Repr,ToJson,FromJson

def computedWork (q : BenefitFilings) : Option California.Refundables :=
  if !ParentLaw.knownCA q.work then none else
  FilingCredit.applyBudget q.budget (if ParentLaw.allowedCA q.work then ParentLaw.annualCA q.work else {})

theorem enacted_matches_form (q : BenefitFilings) (b : q.budget = FilingCredit.enacted2025)
    (h : ParentLaw.knownCA q.work) :
    computedWork q = some (ParentLaw.enteredCA q.work) := by
  simp [computedWork,h,b,ParentLaw.state_three_credits,FilingCredit.posted_factor_once]

-- Allocate net tax, then other debts, then the refundable excess.
-- For simultaneous claims use an explicit attribution order. The
-- aggregate refund is the same as a single posting of all credits.
def creditAmounts (c : CreditCA) (v : California.Refundables) : Nat × Nat :=
  match c with
  | .earned => (0,v.eitc.toNat)
  | .young => (v.eitc.toNat,v.young.toNat)
  | .foster => (v.eitc.toNat+v.young.toNat,v.foster.toNat)

def settlement (q : BenefitFilings) (c : CreditCA) : Option FilingCredit.CreditRefund := do
  let v ← computedWork q
  let (prior,amount) := creditAmounts c v
  let a := FilingCredit.distribute prior q.stateTaxBeforeTheseCredits q.otherOutstanding
  return ⟨c,amount,q.stateTaxBeforeTheseCredits-a.usedForNetTax,q.otherOutstanding-a.otherOffset,q.comparison,q.program⟩

def distributeOne (q : FilingCredit.CreditRefund) :=
  FilingCredit.distribute q.allowed q.taxDue q.otherDue

theorem joint_refund_once (a b due other : Nat) :
    let first := FilingCredit.distribute a due other
    let next := FilingCredit.distribute b (due-first.usedForNetTax) (other-first.otherOffset)
    let both := FilingCredit.distribute (a+b) due other
    first.usedForNetTax + next.usedForNetTax = both.usedForNetTax ∧
    first.otherOffset + next.otherOffset = both.otherOffset ∧
    first.refundFromTaxReliefAndRefundAccount + next.refundFromTaxReliefAndRefundAccount =
      both.refundFromTaxReliefAndRefundAccount := by
  simp only [FilingCredit.distribute]; omega

def creditAmount25 (b : BenefitFilings) (c : CreditCA) : EstimateLine :=
  let v := (settlement b c).map (·.allowed)
  baseLine v.isSome (v.getD 0) ++ missingEstimate v.isNone "Check 2025 data and budget factor."

def offset25 (b : BenefitFilings) (c : CreditCA) : EstimateLine :=
  let v := (settlement b c).map distributeOne
  let r := v.getD ⟨0,0,0⟩
  taxLine v.isSome "Applied to remaining net tax, other debts, then refundable excess in that order." ++
    baseLine v.isSome r.usedForNetTax ++ baseLine v.isSome r.otherOffset ++
    baseLine v.isSome r.refundFromTaxReliefAndRefundAccount

def welfare25 (b : BenefitFilings) (c : CreditCA) (div9 : Bool) : EstimateLine :=
  let input := settlement b c
  let disp := input.bind (fun v => (FilingCredit.disposition v).toOption)
  let p := disp.bind (·.protectionForActualCARefund)
  let covered := b.program.welfareDivision9 == div9
  taxLine (covered && p.any (·.excludeFromIncome)) "Exclude this refund from income." ++
  taxLine (covered && p.any (·.excludeFromResources)) "Exclude this refund from resources." ++
    missingEstimate (covered && input.isSome && disp.isNone) "Verify dates and the equivalent federal EIC rule."

def regulations25 (b : BenefitFilings) (c : CreditCA) : List EstimateLine :=
  let rule := FilingCredit.rulemaking c b.ftbInstrument true b.emergencyFiled b.revisedOrRepealed
  let regs := match b.ftbInstrument with | .regulation _ => true | _ => false
  [taxLine (!regs && rule.boardMayIssue) "FTB may issue implementing guidance." ++
     taxLine (c != .foster && !regs && rule.exemptFromChapter35) "Chapter 3.5 exemption.",
   taxLine (regs && rule.boardMayIssue) "FTB may issue appropriate regulations.",
   taxLine rule.mayAdoptAsDeemedEmergency "Deemed emergency rule without ordinary OAL review." ++
     taxLine rule.emergencyInEffectNow "Effective from filing until revision or repeal." ++
     taxLine (c == .foster && rule.exemptFromChapter35) "Chapter 3.5 exemption."]

def annualReport (c : CreditCA) (m : FilingCredit.Metric) : EstimateLine :=
  let name := match m with
    | .claimReturns => "Number of claims"
    | .personsRepresented => "Number of persons represented"
    | .qualifyingChildren => "Number of qualifying children"
    | .averageCredit => "Mean credit"
    | .distributionByDependentsAndBothIncomeRanges => "Distribution by dependents and phase-in and phaseout ranges"
    | .familiesLiftedByStateAndWithEstimatedFederalCredit => "Families lifted out of deep poverty by state alone and with federal credit"
  taxLine ((FilingCredit.metrics c).contains m) name
def reportTo (c : CreditCA) :=
  let senate := if (FilingCredit.recipients c).contains .senateGovernanceFinance then
    "Senate Governance and Finance." else "Senate Revenue and Taxation."
  taxLine true ("Annual report to both budget, appropriations and human services committees, Assembly Revenue and Taxation and " ++ senate)

def workingFamily (earned : Nat) : BenefitFilings :=
  let r := FilingCredit.excludedRefund 7 true
  let history : FilingCredit.PlacementProof :=
    ⟨.tribeOrganizationOrConsortium true true,.afdcFCIncludingTribal11402,13,false,true⟩
  ⟨⟨true,365,some 25,22,true,1,earned,earned,0,0,earned,10000,some history,some history⟩,
    FilingCredit.enacted2025,400,150,⟨2019,2022,none,none,300,505,9379,8500⟩,
    r.stateProgram,r.sameProgramForEquivalentFederalEIC,.regulation true,true,false,
    true,true,false,true,true,true,true,10000,25000,4300⟩

end TaxLaw.IncomeDeductionsLaw
