import TaxLaw.CheckCorporateSalesDates
import TaxLaw.EnergyTransfer

namespace TaxLaw.CheckCorporate.InvestmentElections
open Lean StatutoryCheck
open California (Date)

namespace Recapture

inductive Event where
  | death | reorganization381 | spouse1041 | changeOnly | election1362Only | otherCessation | noCessation
  deriving Repr, DecidableEq, ToJson, FromJson

structure Facts where
  taxYearBegan : Date
  event : Event
  retainedInBusinessAsInvestmentCreditProperty : Bool
  substantialInterestRetained : Bool
  fullYearsSinceService : Nat
  priorCreditDecreaseOnZeroRecalculationDollars : Nat
  sCorporationNow : Bool
  propertyCreditFromNonSYears : Bool
  otherNonSRecapture49bOr50aCents : Nat
  geothermalProperty48a3Avii : Bool
  deriving Repr, ToJson, FromJson

def ceased (x : Facts) :=
  match x.event with
  | .otherCessation => true
  | .changeOnly | .election1362Only =>
    !(x.retainedInBusinessAsInvestmentCreditProperty && x.substantialInterestRetained)
  | _ => false

def Subject (x : Facts) :=
  x.event = .otherCessation ∨
  ((x.event = .changeOnly ∨ x.event = .election1362Only) ∧
    (¬x.retainedInBusinessAsInvestmentCreditProperty ∨ ¬x.substantialInterestRetained))

theorem cessation (x : Facts) : ceased x ↔ Subject x := by
  cases h : x.event <;> simp [ceased,Subject,h] <;> grind

def table (years : Nat) :=
  match years with | 0 => 100 | 1 => 80 | 2 => 60 | 3 => 40 | 4 => 20 | _ => 0

theorem percentage (n : Nat) : 100-20*n = table n := by
  match n with
  | 0 | 1 | 2 | 3 | 4 => rfl
  | k + 5 => simp [table]; omega

structure Result where
  mereFormParagraph : Nat
  recaptureCents : Nat
  adjust39ForThisCessation : Bool
  spouseStepsIntoRecapture : Bool
  sLiabilityFromNonSYearsCents : Nat
  ownershipIgnoresOtherUserFeasibility : Bool
  deriving Repr, DecidableEq, ToJson
def sample : Facts := ⟨⟨2025,8,1⟩,.election1362Only,true,true,2,1000,true,true,500,true⟩

def valid (x : Facts) : Bool :=
  salesYear x.taxYearBegan

def missing := "2025 taxable year start"

def result (x : Facts) : Result :=
  let later := x.taxYearBegan.stamp > 20250704
  let tax := if ceased x then (100-20*x.fullYearsSinceService)*x.priorCreditDecreaseOnZeroRecalculationDollars else 0
  ⟨if later then 6 else 5, tax,ceased x && x.fullYearsSinceService < 5,x.event == .spouse1041,
   if x.sCorporationNow then x.otherNonSRecapture49bOr50aCents + (if x.propertyCreditFromNonSYears then tax else 0) else 0,
   later && x.geothermalProperty48a3Avii⟩

def Terms (x : Facts) (z : Result) : Prop :=
  z.mereFormParagraph = (if x.taxYearBegan.stamp ≤ 20250704 then 5 else 6) ∧
  (Subject x → z.recaptureCents = x.priorCreditDecreaseOnZeroRecalculationDollars * table x.fullYearsSinceService) ∧
  (¬ Subject x → z.recaptureCents = 0) ∧
  (z.adjust39ForThisCessation ↔ Subject x ∧ x.fullYearsSinceService < 5) ∧
  (z.spouseStepsIntoRecapture ↔ x.event = .spouse1041) ∧
  z.sLiabilityFromNonSYearsCents = (if x.sCorporationNow then
    (if x.propertyCreditFromNonSYears then z.recaptureCents else 0) + x.otherNonSRecapture49bOr50aCents else 0) ∧
  (z.ownershipIgnoresOtherUserFeasibility ↔ x.geothermalProperty48a3Avii ∧ x.taxYearBegan.stamp ≥ 20250705)

theorem effect (x : Facts) (z : Result) : result x = z ↔ Terms x z := by
  cases z
  simp [Terms,result,←cessation,percentage]
  grind

def run (x : Facts) :=
  requireFacts (valid x) missing
    (assess true false (result x))

def Law (x : Facts) (y : Outcome Result) :=
  Supported (valid x) missing
    (Determination True False (Terms x) y) y

theorem agrees (x : Facts) (y : Outcome Result) : run x = y ↔ Law x y := by
  apply supported Iff.rfl
  exact determines (by simp) (by simp) (effect x) y

def regime : Rule := rule Law run agrees sample
theorem old_credits_survive_election :
    (result sample).sLiabilityFromNonSYearsCents = 500 ∧
    (result {sample with substantialInterestRetained := false}).sLiabilityFromNonSYearsCents = 60500 := by
  decide +kernel

theorem later_taxpayer (allowed48ETaxYearAsOfEvent : Date)
    (h : allowed48ETaxYearAsOfEvent.stamp ≤ 20261231) :
    ¬ allowed48ETaxYearAsOfEvent.stamp > 20270704 := by omega

end Recapture


namespace Transfer
open SpecialExcise (Energy Credit)
structure Facts where
  credit : Credit
  sellerTaxYearBegan : Date
  firstServiceOrFuelSaleUse : Date
  sellerIs6417d1AEntity : Bool
  electivePaymentThisCreditAndProperty : Bool
  returnAndTransferElectionTimely : Bool
  propertyRegistered : Bool
  relatedParty : Bool
  previouslyTransferredToSeller : Bool
  carryOrProgressCredit : Bool
  buyerSpecifiedForeign : Bool
  paidOnlyInCash : Bool
  determined : Nat
  transferred : Nat
  finalTotalAllowance : Option Nat
  reasonableCauseAccepted : Bool
  investmentPropertyCeasedBeforeRecapturePeriodEnd : Bool
  deriving Repr, ToJson, FromJson
structure Result where
  validElection : Bool
  shifted : Nat
  originalBalance : Nat
  excessAndPenaltyDollarsTimes100 : Option Nat
  notifyEachOther : Bool
  deriving Repr, DecidableEq, ToJson

def Facts.transaction (p : Facts) : Energy :=
  ⟨.transfer,p.credit,p.sellerTaxYearBegan,p.firstServiceOrFuelSaleUse,p.sellerIs6417d1AEntity,
   false,p.electivePaymentThisCreditAndProperty,p.returnAndTransferElectionTimely && p.propertyRegistered,
   p.relatedParty || p.previouslyTransferredToSeller || p.carryOrProgressCredit,
   p.buyerSpecifiedForeign,p.paidOnlyInCash,p.determined,p.transferred,p.finalTotalAllowance,
   p.reasonableCauseAccepted,true⟩

def Allowed (e : Energy) :=
  e.timelyFiledRegisteredPropertyAndTaxYear ∧ e.considerationCashOnly ∧
  ¬e.entity6417d1A ∧ ¬e.electingTaxpayerApprovedYears6417d ∧
  e.credit ≠ .commercial45Wd3 ∧ ¬e.relatedOrPriorTransferCarryOrProgressCredit ∧
  (e.credit = .smallAgriBiodiesel → e.firstInServiceOrBiofuelSaleUse.stamp > 20250630) ∧
  (e.starts.stamp > 20250704 → e.buyerSpecifiedForeign →
   e.credit ∉ [Credit.sequestration,.nuclear,.manufacturing,.cleanProduction,.cleanFuel,.cleanInvestment])

def accepted (e : Energy) := SpecialExcise.permitted {e with election := .transfer}

theorem elect (e : Energy) : accepted e ↔ Allowed e := by
  simp [accepted,SpecialExcise.permitted,SpecialExcise.foreignRestriction,Allowed,California.Date.stamp]
  grind

def notice (x : Facts) :=
  x.investmentPropertyCeasedBeforeRecapturePeriodEnd &&
    [Credit.energy,.advancedProject,.cleanInvestment].contains x.transaction.credit

def increase (e : Energy) :=
  e.agencyFinalAllowable.map fun amount => (SpecialExcise.correction e amount).determinationYearIncreaseCents

theorem amount (e : Energy) (a : Nat) :
    (SpecialExcise.correction e a).determinationYearIncreaseCents =
    (if e.agencyAcceptsReasonableCause then 100 else 120) * (e.paymentOrBuyerClaim-a) := by
  simp [SpecialExcise.correction]
  split <;> omega

def valid (x : Facts) : Bool :=
  let e := x.transaction
  salesYear e.starts && e.firstInServiceOrBiofuelSaleUse.valid &&
    e.firstInServiceOrBiofuelSaleUse.stamp < e.starts.stamp+10000 &&
    (e.credit != .smallAgriBiodiesel || e.firstInServiceOrBiofuelSaleUse.stamp ≥ e.starts.stamp) &&
    0 < e.paymentOrBuyerClaim && e.paymentOrBuyerClaim ≤ e.asDeterminedOriginally

def missing := "Transfer year, property or fuel date and proposed amount"

def result (x : Facts) : Result :=
  let e := x.transaction
  if accepted e then
    ⟨true,e.paymentOrBuyerClaim,e.asDeterminedOriginally-e.paymentOrBuyerClaim,increase e,notice x⟩
  else ⟨false,0,e.asDeterminedOriginally,none,false⟩

def Terms (x : Facts) (z : Result) : Prop :=
  let e := x.transaction
  (Allowed e ∧ z.validElection ∧ z.shifted = e.paymentOrBuyerClaim ∧
   z.originalBalance = e.asDeterminedOriginally - z.shifted ∧ z.excessAndPenaltyDollarsTimes100 = increase e ∧
   (z.notifyEachOther ↔ x.investmentPropertyCeasedBeforeRecapturePeriodEnd ∧
     e.credit ∈ [Credit.energy,.advancedProject,.cleanInvestment])) ∨
  (¬Allowed e ∧ z = ⟨false,0,e.asDeterminedOriginally,none,false⟩)

theorem effect (x : Facts) (z : Result) : result x = z ↔ Terms x z := by
  cases z
  simp [result,Terms,←elect,notice]
  grind

def run (x : Facts) :=
  requireFacts (valid x) missing
    (assess true false (result x))

def Law (x : Facts) (y : Outcome Result) :=
  Supported (valid x) missing
    (Determination True False (Terms x) y) y

theorem agrees (x : Facts) (y : Outcome Result) : run x = y ↔ Law x y := by
  apply supported Iff.rfl
  exact determines (by simp) (by simp) (effect x) y

def sample : Facts :=
  ⟨.cleanInvestment,⟨2025,1,1⟩,⟨2025,10,30⟩,false,false,true,true,false,false,false,
   true,true,100000,80000,some 75000,false,true⟩

def regime : Rule := rule Law run agrees sample
theorem foreign_eligibility_year :
    (result sample).notifyEachOther = true ∧
    (result {sample with propertyRegistered := false}).validElection = false ∧
    (result {sample with sellerTaxYearBegan := ⟨2025,8,1⟩}).shifted = 0 := by
  decide +kernel

end Transfer

end TaxLaw.CheckCorporate.InvestmentElections
