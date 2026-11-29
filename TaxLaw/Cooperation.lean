import TaxLaw.CreditAging
namespace TaxLaw.International
open Lean SourceReading Markets

-- §§999(b),(c),908. No list of countries is hard-coded. Group
-- scope, quarterly listings and the actual covered condition are facts.
inductive Restricted where
  | countryOrBusiness | domesticTradingPerson | managementOrOwnership
  | employees | shippingOrInsurance | other
  deriving DecidableEq, Repr, ToJson, FromJson
structure Boycott where
  operationsWithCountry : Bool
  listedOrKnowsOrShouldKnow : Bool
  askedForParticipation : Bool
  conditionAgreedAtGroupLevel : Restricted
  usSanctionedOrSpecificImportOrExportBan : Bool
  clearlySeparateAndUninvolvedOperation : Bool
  factorAfterIsolatingUnrelatedOperations : Fraction
  establishedSpecificAttribution : Option Nat
  willfullyFailedToReport : Bool
  deriving Repr, ToJson, FromJson
def participates (p : Boycott) :=
  p.conditionAgreedAtGroupLevel != .other && !p.usSanctionedOrSpecificImportOrExportBan
def reportOperations (x : Boycott) := x.operationsWithCountry && x.listedOrKnowsOrShouldKnow
def reportConduct (x : Boycott) := x.askedForParticipation || participates x
def annualReport (x : Boycott) :=
  (reportOperations x,reportConduct x,participates x,
    if x.willfullyFailedToReport && (reportOperations x || reportConduct x)
    then some (25000,1) else none)
def listAndReport : Article "US:999" := ⟨direct (fun _ => true) annualReport⟩
-- The separately identified dollar amount replaces the factor.
def affectedTax (x : Boycott) (available : Nat) :=
  if participates x && !x.clearlySeparateAndUninvolvedOperation then
    min available (x.establishedSpecificAttribution.getD
                   (weight available x.factorAfterIsolatingUnrelatedOperations)) else 0
def lossOfCredit : Article "US:908" :=
  ⟨direct (fun t : Boycott × Nat => participates t.1)
       (fun t => let lost := affectedTax t.1 t.2
         (t.2-lost,lost,["275(a)(4)","78"]))⟩
theorem request_alone (x : Boycott) (a : Nat) (h : x.conditionAgreedAtGroupLevel = .other)
    (r : x.askedForParticipation) : reportConduct x = true ∧ affectedTax x a = 0 := by
  simp [reportConduct,r,affectedTax,participates,h]

-- No absorption is claimed where current tax can still be redetermined.
def availableTaken (p : Potential901) (s : Option SplitTax) :=
  let pretax := if p.eligibleTaxpayerTakesCredit then otherwiseCreditable p else 0
  let waiting := min pretax ((s.map suspended).getD 0)
  (pretax-waiting,waiting)
structure UsedCredit where
  incomeTax : Potential901
  accrued : Accrual
  split : Option SplitTax
  category : CreditCategory
  foreignNet : Int
  globalTaxable : Nat
  preCreditTax : Nat
  ledger : HistoryFTC
  fileCompleteOneBasketNoTreatyOrOtherAdjustments : Bool
  deriving Repr, ToJson, FromJson
structure AllowedCredit where
  redetermine : Bool
  excludedToday : Nat
  suspendedToOtherYear : Nat
  year : CreditYear
  deriving DecidableEq, Repr, ToJson
def checkPayment (q : UsedCredit) : Except String AllowedCredit := do
  let i := q.incomeTax
  let h := q.accrued
  if !q.fileCompleteOneBasketNoTreatyOrOtherAdjustments ||
     !validFor q.ledger q.category ||
     !h.totalsCountriesAndDetailsProved || h.refunded > h.amountPaid ||
     q.split.any (fun s => !s.directOrIndirectUpOrDownShare.valid || s.amountRelated > i.amount) ||
     !i.eligibleTaxpayerTakesCredit || i.amount != takeTax h ||
     i.coveredAcquisitionDisqualified+i.concessionSubsidyOrOtherDisallowed > i.amount ||
     i.investmentHoldingTest.any (fun s => s.daysWithinWindow > (if s.preferredDividendOver366 then 91 else 31)) then
       throw "Provide matching current taxes after any required redetermination and currency conversion, nonoverlapping disallowances, and one complete separate limitation. Exclude simplified election, loss or rate adjustments not reflected and special credit reductions."
  let (now,wait) := availableTaken i q.split
  return ⟨recalculate h,i.amount-now-wait,wait,agedFTC
     ⟨q.category,now,q.foreignNet,q.globalTaxable,q.preCreditTax,q.ledger⟩⟩

def bankTax (days : Nat) (related := 0) : UsedCredit :=
  ⟨⟨true,.admissibleIncomeWarOrExcessProfits,false,10000,0,0,some ⟨days,false,0,false,false⟩⟩,
   ⟨true,false,false,0,10000,true,false,0,false⟩,
   some ⟨4000,true,⟨related,100⟩,false,false⟩,
   .passive,45000,180000,36000,⟨[1200,0,0,0,0,0,0,0,0,800],0⟩,true⟩
end TaxLaw.International
