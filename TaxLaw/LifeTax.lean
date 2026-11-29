import TaxLaw.VariableReserve
namespace TaxLaw.Insurers
open Lean SourceReading

structure Benefits where
  policyholderDistributionsPaidOrAccrued : Nat
  ofTheseAddedToSurrenderBenefitsOrUsedForPremium : Nat
  reinsurerReimbursementsDueToOtherInsurer : Nat
  deriving Repr, ToJson, FromJson

def deductibleBenefits (b : Benefits) :=
  b.policyholderDistributionsPaidOrAccrued+b.reinsurerReimbursementsDueToOtherInsurer
def returnedAsPremium (b : Benefits) := b.ofTheseAddedToSurrenderBenefitsOrUsedForPremium
def holderDistributions : Article "US:808" :=
  ⟨direct (fun b => returnedAsPremium b ≤ b.policyholderDistributionsPaidOrAccrued)
    (fun b => (b.policyholderDistributionsPaidOrAccrued, returnedAsPremium b))⟩

structure LifeBook where
  grossIncluding803bBeforeReinvested : Nat
  returnsOtherThanOrdinaryDividendsAndIndemnityCosts : Nat
  otherIncludibleIncome : Nat
  benefits : Benefits
  opening : List ReservePoint
  closing : List ReservePoint
  other807Opening : Nat
  other807Closing : Nat
  variableAppreciationNetReflected : Int
  taxableProrationBase : Nat
  fullyAllowedDRD : Nat
  otherwiseAllowedDRDSubjectToShare : Nat
  claimsAndAccruedLossesPlusTransfers : Nat
  accrualOrPermittedCombination : Bool
  useEachItemOnceUnder811 : Bool
  deriving Repr, ToJson, FromJson

def accounting (x : LifeBook) :=
  x.accrualOrPermittedCombination && x.useEachItemOnceUnder811 &&
    returnedAsPremium x.benefits ≤ x.benefits.policyholderDistributionsPaidOrAccrued
def allConsideration (x : LifeBook) :=
  x.grossIncluding803bBeforeReinvested + returnedAsPremium x.benefits
def balance (contracts : List ReservePoint) (other : Nat) :=
  (contracts.map taxReserve).sum + 100*other
def openCents (x : LifeBook) := balance x.opening x.other807Opening
def closeCents (x : LifeBook) := balance x.closing x.other807Closing
def change (x : LifeBook) :=
  movement (openCents x) (closeCents x) x.taxableProrationBase x.variableAppreciationNetReflected
def increase (x : LifeBook) := (change x).toNat
def release (x : LifeBook) := (-change x).toNat

def lifeGross (x : LifeBook) : Int :=
  100*((allConsideration x:Int) - x.returnsOtherThanOrdinaryDividendsAndIndemnityCosts +
     x.otherIncludibleIncome) + release x
def lifeCosts (x : LifeBook) (generalAfter848Cents : Nat) :=
  100*(deductibleBenefits x.benefits+x.claimsAndAccruedLossesPlusTransfers) + increase x +
    drdShare x.fullyAllowedDRD x.otherwiseAllowedDRDSubjectToShare + generalAfter848Cents
def generalLife := direct (fun p : LifeBook × Nat => accounting p.1) (fun p => lifeCosts p.1 p.2)

def methodRequired : Article "US:811" := ⟨direct (fun _ => true) accounting⟩
def lifeReceipts : Article "US:803" := ⟨direct accounting lifeGross⟩
def referLifeDeductions : Article "US:804" := ⟨generalLife⟩
def deductibleLifeCosts : Article "US:805" := ⟨generalLife⟩

theorem reserve_change_once (x : LifeBook) :
    (increase x = 0 ∨ release x = 0) ∧ (increase x:Int)-release x = change x := by
  unfold increase release; omega

structure LifeCase where
  classification : Company
  state : StateBook
  lifeBook : LifeBook
  acquisitionBeforeState : Acquisition
  stateTaxIncludedInGeneralSameYear : Bool
  qualifiedDomesticTaxableNoOtherBasisOrMinimumTax : Bool
  deriving Repr, ToJson, FromJson
structure LifeBill where
  reserveOpenedCents : Nat
  reserveClosedCents : Nat
  reserveDecreaseCents : Nat
  reserveIncreaseCents : Nat
  dividendPremiumDollars : Nat
  grossIncomeCents : Int
  stateToExpensesCents : Nat
  acquisition : Amortized
  deductionsCents : Nat
  taxableUSCents : Nat
  federalCents : Nat
  state : StateBill
  combinedCents : Nat
  deriving DecidableEq, Repr, ToJson

def lifeTax (x : LifeCase) : Except String LifeBill := do
  let b := x.lifeBook
  let a := x.acquisitionBeforeState
  if !x.qualifiedDomesticTaxableNoOtherBasisOrMinimumTax || !accounting b ||
      !carrierOK x.classification || category x.classification != .life ||
      x.state.admitted != .privateInsurer || x.state.titleBusiness.isSome ||
      (a.premiumClasses.map Sales.gross803).sum != allConsideration b ||
      (a.premiumClasses.map Sales.returnAndReinsurance848).sum != b.returnsOtherThanOrdinaryDividendsAndIndemnityCosts then
    throw "Reconcile gross consideration including reinvested policyholder dividends across §§803 and 848. Only ordinary life insurance companies with consistent premium, claim, reserve and expense classification are covered."
  let s ← calculateCA x.state
  let d := if x.stateTaxIncludedInGeneralSameYear then s.combinedCents else 0
  let h ← purchaseCosts {a with generalDeductionsCents := a.generalDeductionsCents+d}
  let g := lifeGross b
  let t := lifeCosts b h.totalDeductibleCents
  let u := (g-t).toNat
  let f := usCents u
  return ⟨openCents b,closeCents b,release b,increase b,returnedAsPremium b.benefits,g,d,h,t,u,f,s,f+s.combinedCents⟩
def lifeLevy : Article "US:801" :=
  ⟨direct (fun x => carrierOK x.classification && category x.classification == .life) lifeTax⟩

def lifeDemo (listed : Bool) (finalMethod := 1450000) (variableAccount := false) : LifeCase :=
  let s : ClassificationBook := ⟨1500000,110000,80000,40000,6000,0,0⟩
  let life : Company := ⟨9,10,true,false,s,s,true⟩
  let p : ReservePoint := ⟨1100000,1300000,1500000,if variableAccount then some 700000 else none,true⟩
  let b : LifeBook :=
    ⟨1900000,125000,280000,⟨45000,10000,0⟩,[p],[{p with methodReserve := finalMethod}],
     150000,150000,if variableAccount then 90000 else 0,17500,0,20000,1250000,true,true⟩
  let retirement := if listed then PensionContract.iraTrustOrIndividualRetirementAnnuity else .other
  let policies := [newPolicies .life 1310000 125000, newPolicies .annuity 300000 0,
                    {newPolicies .annuity 300000 0 with pension := retirement}]
  let costs : Acquisition := ⟨policies,0,[3000000],600000,0,0,46500000,true⟩
  ⟨life,annuityBook listed,b,costs,true,true⟩

abbrev QuarterStatus := List Bool
def determine (x : Company) : Except String FederalClass :=
  if carrierOK x then .ok (category x) else .error "Check business measure, mean reserve components and policy loans."
end TaxLaw.Insurers
