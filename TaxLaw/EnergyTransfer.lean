import TaxLaw.ReciprocalCredit
namespace TaxLaw.SpecialExcise
open SourceReading Procedure Merchants Lean
inductive Credit where
  | station30CBusiness | renewable | sequestration | nuclear | hydrogen | commercial45Wd3
  | manufacturing | cleanProduction | cleanFuel | energy | advancedProject | cleanInvestment | smallAgriBiodiesel
  deriving Repr,DecidableEq,ToJson,FromJson
inductive Election where
  | directPay | transfer
  deriving Repr,DecidableEq,ToJson,FromJson
structure Energy where
  election : Election
  credit : Credit
  starts : Date
  firstInServiceOrBiofuelSaleUse : Date
  entity6417d1A : Bool
  specifiedVehicleExemptOrganization : Bool
  electingTaxpayerApprovedYears6417d : Bool
  timelyFiledRegisteredPropertyAndTaxYear : Bool
  relatedOrPriorTransferCarryOrProgressCredit : Bool
  buyerSpecifiedForeign : Bool
  considerationCashOnly : Bool
  asDeterminedOriginally : Nat
  paymentOrBuyerClaim : Nat
  agencyFinalAllowable : Option Nat
  agencyAcceptsReasonableCause : Bool
  onePropertyOneElectionAndClaimantOtherConditionsEstablished : Bool
  deriving Repr,ToJson,FromJson
def directKind (x : Energy) :=
  match x.credit with
  | .renewable | .sequestration => decide (x.firstInServiceOrBiofuelSaleUse.year>2022)
  | .commercial45Wd3 => x.specifiedVehicleExemptOrganization
  | .hydrogen => decide (x.firstInServiceOrBiofuelSaleUse.year>2012)
  | .smallAgriBiodiesel => false
  | _ => true
def electiveEntity (x : Energy) :=
  x.entity6417d1A || (x.electingTaxpayerApprovedYears6417d &&
    [.hydrogen,.sequestration,.manufacturing].contains x.credit)
def foreignRestriction (x : Energy) :=
  x.starts.stamp > (⟨2025,7,4⟩:Date).stamp && x.buyerSpecifiedForeign &&
    [.sequestration,.nuclear,.manufacturing,.cleanProduction,.cleanFuel,.cleanInvestment].contains x.credit
def permitted (x : Energy) :=
  x.timelyFiledRegisteredPropertyAndTaxYear &&
  if x.election == .directPay then directKind x && electiveEntity x
  else !x.entity6417d1A && !x.electingTaxpayerApprovedYears6417d &&
    x.credit != .commercial45Wd3 &&
    (x.credit != .smallAgriBiodiesel || x.firstInServiceOrBiofuelSaleUse.stamp>(⟨2025,6,30⟩:Date).stamp) &&
    !x.relatedOrPriorTransferCarryOrProgressCredit && x.considerationCashOnly && !foreignRestriction x
structure Excess where
  taxableToClaimant : String
  retainedAfterReassessmentOfOriginalClaim : Nat
  excess : Nat
  extraCents : Nat
  determinationYearIncreaseCents : Nat
  deriving DecidableEq,Repr,ToJson
def correction (x : Energy) (allowed : Nat) : Excess :=
  let d := x.paymentOrBuyerClaim-allowed
  let extra := if x.agencyAcceptsReasonableCause then 0 else 20*d
  ⟨if x.election == .directPay then "payee" else "transferee",min x.asDeterminedOriginally allowed-x.paymentOrBuyerClaim,d,extra,100*d+extra⟩
structure CreditShare where
  allowedElectionHere : Bool
  retainedBeforeReassessment : Option Nat
  shiftedBeforeReassessment : Option Nat
  excludeCashFromIncomeAndNoBuyerDeduction : Bool
  review : Option Excess
  deriving DecidableEq,Repr,ToJson
def splitCredit (x : Energy) : CreditShare :=
  if permitted x then
    ⟨true,some (x.asDeterminedOriginally-x.paymentOrBuyerClaim),some x.paymentOrBuyerClaim,
        x.election==.transfer,x.agencyFinalAllowable.map (correction x)⟩
  else ⟨false,none,none,false,none⟩
theorem transfer_once (x : Energy) (h : permitted x) (n : x.paymentOrBuyerClaim≤x.asDeterminedOriginally) :
    ((splitCredit x).retainedBeforeReassessment.getD 0) +
      ((splitCredit x).shiftedBeforeReassessment.getD 0) = x.asDeterminedOriginally := by
  simp [splitCredit,h,Nat.sub_add_cancel n]
theorem excuse_applies_only_to_extra (x : Energy) (al : Nat) (h : x.agencyAcceptsReasonableCause) :
    (correction x al).determinationYearIncreaseCents=100*(x.paymentOrBuyerClaim-al) := by
  simp [correction,h]
def electiveGain : Article "US:6417" := ⟨direct (fun x => x.election==.directPay) splitCredit⟩
def assignCredit : Article "US:6418" := ⟨direct (fun x => x.election==.transfer) splitCredit⟩
def oneElection (x : Energy) : Except String CreditShare :=
  if !x.onePropertyOneElectionAndClaimantOtherConditionsEstablished ||
    !x.starts.valid2025 || !x.firstInServiceOrBiofuelSaleUse.valid ||
    x.paymentOrBuyerClaim==0 || x.asDeterminedOriginally<x.paymentOrBuyerClaim ||
    (x.election==.directPay && x.asDeterminedOriginally !=x.paymentOrBuyerClaim) then
    .error "Use one full direct payment or one transfer, after confirming underlying amounts, taxpayer, election, dates and versions."
  else .ok (splitCredit x)
def transfer (excused foreign later related : Bool) : Energy :=
  ⟨.transfer,.cleanInvestment,if later then ⟨2025,8,1⟩ else ⟨2025,1,1⟩,⟨2025,10,30⟩,
     false,false,false,true,related,foreign,true,100000,80000,some 75000,excused,true⟩
def project : Energy :=
  {transfer false false false false with election := .directPay, entity6417d1A := true, paymentOrBuyerClaim:=100000}
end TaxLaw.SpecialExcise
