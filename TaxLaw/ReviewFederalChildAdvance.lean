import TaxLaw.ReviewFederalBasics
import TaxLaw.PossessionFamilyCredits

namespace TaxLaw.ReviewFederal
open Lean ReviewEvidence CodeConstructionLaw
open California (Date)

open BusinessCreditsLaw (CreditsPossession possessionBudget puertoReimbursement creditsInPossession mainlandSummer)
open TaxCode.Individual (Filing)

def islandRefunds : Rule :=
  follow "§7530 territory, year, funded costs, credit approval and reporting"
    (fun x => withFact "Date and credit payment account" (possessionBudget x) fun b =>
      [whenTrue (b.amountAfterReporting > 0)
         (.duty "Treat §7530 payment as a credit refund payable under 31 USC §1324(b)(2)"),
       give (.units "Reimbursement and outreach eligible under that appropriation, dollars" b.amountAfterReporting)])
    puertoReimbursement

theorem island_disbursement_requires_reporting :
    (creditsInPossession puertoReimbursement).amountAfterReporting = 721000000 ∧
    (creditsInPossession {puertoReimbursement with dataProvided := false}).amountAfterReporting = 0 :=
  by decide +kernel

/-- Days counted under §32, including deemed days. §7527A(f) excludes the
    alternative Puerto Rico residence test for a federal advance. -/
structure Abode where
  daysInTaxableYear : Nat
  taxpayerDays : Nat
  spouseDays : Nat
  deriving Repr, ToJson, FromJson

def residenceStatus (filing : Filing) (q : Abode) : Option Bool := do
  guard (0 < q.daysInTaxableYear && max q.taxpayerDays q.spouseDays ≤ q.daysInTaxableYear)
  return 2*q.taxpayerDays > q.daysInTaxableYear ||
    (filing == .mfj && 2*q.spouseDays > q.daysInTaxableYear)

structure ChildRecord where
  properlyClaimedInReferenceReturnOrUpdate : Bool
  identifyingNumberEligibleForChildCredit : Bool
  ageEnd2021 : Nat
  deathKnownAtStartOf2021 : Bool
  deriving Repr, ToJson, FromJson

structure AdvanceEstimate where
  month : Date
  filing : Filing
  originalReturnAbode : Option Abode
  otherSecretaryAbodeEvidence : Option Abode
  modifiedAGIDollars : Nat
  referencedChildren : List ChildRecord
  optedOut : Bool
  paidAdvanceToDateCents : Nat
  deriving Repr, ToJson, FromJson

def statusForAdvance (x : AdvanceEstimate) :=
  (x.originalReturnAbode.bind (residenceStatus x.filing)).orElse
    (fun _ => x.otherSecretaryAbodeEvidence.bind (residenceStatus x.filing))

def claimedChildren (x : AdvanceEstimate) :=
  x.referencedChildren.filter fun c =>
    c.properlyClaimedInReferenceReturnOrUpdate && c.identifyingNumberEligibleForChildCredit &&
      c.ageEnd2021 < 18 && !c.deathKnownAtStartOf2021

def threshold2021 : Filing → Nat
  | .mfj | .qss => 150000
  | .hoh => 112500
  | _ => 75000

def reduction2021 (agi threshold : Nat) := 50*((agi-threshold+999)/1000)

def childEstimate2021 (x : AdvanceEstimate) :=
  let cs := claimedChildren x
  let increase := 1000*cs.length + 600*(cs.filter (fun c => c.ageEnd2021 < 6)).length
  let low := threshold2021 x.filing
  let high := if x.filing == .mfj then 400000 else 200000
  let reduction := min increase (min ((high-low)/20) (reduction2021 x.modifiedAGIDollars low))
  2000*cs.length + increase - reduction - reduction2021 x.modifiedAGIDollars high

def advanceTerms (x : AdvanceEstimate) : Findings :=
  if !x.month.valid then [give (.missing "Valid payment month")]
  else if !Examination.advancePeriod x.month || x.optedOut then
    [give (.barred "Make payments outside July–December 2021 or after opt-out"),give (.cents 0)]
  else
    [whenTrue ((x.originalReturnAbode.bind (residenceStatus x.filing)).isNone)
       (.duty "Secretary determines §24(i)(1) status using other known information"),
     give (.units "Children counted after aging and known deaths" (claimedChildren x).length)] ++
    withFact "US abode in reference year under §32" (statusForAdvance x) fun resident =>
      let b := creditsInPossession {mainlandSummer with
        month := x.month, mainlandTest := resident, estimatedRefundableCents := 100*childEstimate2021 x,
        paidAdvanceToDate := x.paidAdvanceToDateCents}
      [test "More than half year in US" resident,
       give (.units "Annual §7527A advance in cents" b.aggregateAdvanceCents),
       give (.units "Remaining advance in cents" b.remainingCents)]

def advanceExample : AdvanceEstimate :=
  ⟨⟨2021,7,1⟩,.mfj,none,some ⟨366,100,184⟩,90000,
    [⟨true,true,5,false⟩,⟨true,true,16,true⟩],false,0⟩

def advanceEstimate : Rule := follow "Federal 2021 estimated advance and reference-year family facts"
  advanceTerms advanceExample

theorem either_spouse_strict_half_and_return_priority :
    statusForAdvance advanceExample = some true ∧
    statusForAdvance {advanceExample with originalReturnAbode := some ⟨366,183,183⟩} = some false ∧
    statusForAdvance {advanceExample with otherSecretaryAbodeEvidence := none} = none :=
  by decide +kernel

theorem death_age_and_magi :
    childEstimate2021 advanceExample = 3600 ∧
    childEstimate2021 {advanceExample with modifiedAGIDollars := 150001} = 3550 ∧
    childEstimate2021 {advanceExample with referencedChildren :=
      [⟨true,true,6,false⟩,⟨true,true,17,false⟩,⟨true,true,18,false⟩]} = 6000 :=
  by decide +kernel

inductive AccountEvidence where
  | authorizedTaxRefundOrFederalPayment (whenAuthorized : Date)
  | payeeTaxPayment (date : Date) (belongsToPayee : Bool)
  | treasurySponsored | other
  deriving Repr, ToJson, FromJson

def eligibleAccount (paid : Date) : AccountEvidence → Bool
  | .authorizedTaxRefundOrFederalPayment d => d.valid && 20190101 ≤ d.stamp && d.stamp ≤ paid.stamp
  | .payeeTaxPayment d owned => owned && d.valid && 20190101 ≤ d.stamp && d.stamp ≤ paid.stamp
  | .treasurySponsored => true
  | .other => false

structure AdvanceDelivery where
  paymentDay : Date
  account : AccountEvidence
  executiveDisbursingOfficial : Bool
  informationFrom3325a1BOfficial : Bool
  facilitatesAccurateEfficientDelivery : Bool
  fraudOrRecklessNeglect : Bool
  deriving Repr, ToJson, FromJson

def mayAmendDelivery (x : AdvanceDelivery) :=
  x.paymentDay.valid && Examination.advancePeriod x.paymentDay && x.executiveDisbursingOfficial &&
    x.informationFrom3325a1BOfficial && x.facilitatesAccurateEfficientDelivery

def deliveryTerms (x : AdvanceDelivery) : Findings :=
  [whenTrue (x.paymentDay.valid && Examination.advancePeriod x.paymentDay &&
      eligibleAccount x.paymentDay x.account) (.right "Certify and disburse electronic advance to this account"),
   whenTrue (mayAmendDelivery x) (.right "Modify payment information"),
   exceptWhen (mayAmendDelivery x) x.fraudOrRecklessNeglect
     (.barred "Impose liability under 31 USC §§3325,3527,3528,3529 for payment so made")]

def deliveryExample : AdvanceDelivery :=
  ⟨⟨2021,12,15⟩,.payeeTaxPayment ⟨2019,1,1⟩ true,true,true,true,false⟩

def advanceDelivery : Rule := follow "Account history and disbursing official's action"
  deliveryTerms deliveryExample

theorem payee_ownership_and_fraud :
    eligibleAccount deliveryExample.paymentDay deliveryExample.account ∧
    eligibleAccount deliveryExample.paymentDay (.payeeTaxPayment ⟨2019,1,1⟩ false) = false ∧
    ((deliveryTerms {deliveryExample with fraudOrRecklessNeglect := true}).map judge)[2]? = some .excepted :=
  by decide +kernel

structure AdvanceReconciliation where
  referenceStatus : Filing
  actualStatus2021 : Filing
  modifiedAGIDollars : Nat
  advanceAttributedToFilerCents : Nat
  advanceAttributedToCurrentSpouseCents : Nat
  estimatedChildCountAttributedToReturn : Nat
  qualifyingChildren2021 : Nat
  allowed24CreditBeforeAdvancesCents : Nat
  deriving Repr, ToJson, FromJson

def safeThreshold : Filing → Nat
  | .mfj | .qss => 60000
  | .hoh => 50000
  | _ => 40000

def totalAdvances (x : AdvanceReconciliation) :=
  x.advanceAttributedToFilerCents +
    if x.actualStatus2021 == .mfj then x.advanceAttributedToCurrentSpouseCents else 0

def excessAfterHarbor (x : AdvanceReconciliation) :=
  let threshold := safeThreshold x.actualStatus2021
  let excess := totalAdvances x - x.allowed24CreditBeforeAdvancesCents
  let full := 200000*(x.estimatedChildCountAttributedToReturn - x.qualifyingChildren2021)
  let scaled := full * (threshold - (x.modifiedAGIDollars - threshold))
  (excess * threshold - scaled, threshold)

def separatedExample : AdvanceReconciliation := ⟨.mfj,.mfs,60000,180000,180000,2,1,0⟩

def statusChange : Rule :=
  rule (fun input : Option AdvanceReconciliation =>
    [give (.duty "Secretary issues needed guidance including changes of filing status")] ++
    withFact "2021 filing facts and advances allocated to each filer on IRS records" input fun x =>
      let (additional,denominator) := excessAfterHarbor x
      [test "Status differs from advance estimate" (x.referenceStatus != x.actualStatus2021),
       give (.units "Aggregate advances assigned to this return, cents" (totalAdvances x)),
       give (.units "Credit after advances, cents" (x.allowed24CreditBeforeAdvancesCents-totalAdvances x : Nat)),
       give (.ratio additional denominator)])
    (some separatedExample)

theorem separate_filer_uses_own_advances_and_threshold :
    totalAdvances separatedExample = 180000 ∧
    excessAfterHarbor separatedExample = (80000*40000,40000) ∧
    excessAfterHarbor {separatedExample with modifiedAGIDollars := 80000} = (180000*40000,40000) ∧
    totalAdvances {separatedExample with actualStatus2021 := .mfj} = 360000 := by decide +kernel

end TaxLaw.ReviewFederal
