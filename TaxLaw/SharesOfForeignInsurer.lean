import TaxLaw.ForeignInsuranceInvestments

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Markets (Fraction)
open Overseas (Equity)
inductive Election953 where
  | unused | making | ongoing | firstWithout
  deriving Repr, ToJson, FromJson, DecidableEq
structure ForeignInsuranceOwner where
  shareholderGroup : Equity
  insuredGroupHigh : Equity
  actualShare : Fraction
  totalActualUS : Fraction
  regularCFCRun : Nat
  ordinaryHolderDirectOrIndirect : Bool
  everDisqualifiedAfter1986 : Bool
  eci : Election953
  domestic : Election953
  taxSecured : Bool
  treatyWaived : Bool
  consolidatedLoss : Nat
  pre1988Earnings : Nat
  fromPre1988Earnings : Nat
  reinvested1987 : Nat
  capitalAndSurplus1987 : Nat
  isMutual : Bool
  ordinaryInsuranceCompanyUnder957 : Bool
  deriving Repr, ToJson, FromJson
def disqualifiedInsurance (x : ForeignInsuranceOwner) :=
  x.regularCFCRun ≥ 30 && x.ordinaryHolderDirectOrIndirect
def electedRelatedECI (a : ForeignInsuranceOwner) :=
  (a.eci == .ongoing || (a.eci == .making && !disqualifiedInsurance a)) && a.taxSecured && a.treatyWaived &&
  !a.everDisqualifiedAfter1986
def validOwner953 (a : ForeignInsuranceOwner) :=
  Overseas.shareOK a.shareholderGroup && Overseas.shareOK a.insuredGroupHigh &&
  a.actualShare.valid && a.totalActualUS.valid &&
  a.actualShare.owned*a.totalActualUS.total ≤ a.totalActualUS.owned*a.actualShare.total &&
  a.totalActualUS.owned*a.shareholderGroup.value.total ≤ a.shareholderGroup.value.owned*a.totalActualUS.total &&
  a.regularCFCRun ≤ 366 && a.fromPre1988Earnings ≤ a.pre1988Earnings && a.reinvested1987 ≤ a.pre1988Earnings &&
  !((a.eci == .making || a.eci == .ongoing) && (a.domestic == .making || a.domestic == .ongoing))
structure CoveredPolicy where
  owner : ForeignInsuranceOwner
  reserve : ProtectedAssets
  issuingSubjectUnderL : Bool
  insuredShareholderOrRelated : Bool
  directorPartnerOrEmploymentLiability : Bool
  grossOrEarnedPremium : Nat
  reserveAtOpening : Nat
  otherIncome : Nat
  otherAllowableExpenses : Nat
  barredLifeNOL : Nat
  barredCapitalLoss : Nat
  otherNetOrdinaryInsurance : Nat
  otherGrossRelated : Nat
  otherGrossRPIITest : Nat
  otherNetRelated : Nat
  relatedExclusions954and952 : Nat
  companyEP : Nat
  -- Constant fully controlled period, no predecessor distributions;
  -- the other-policy aggregates are determined separately under §953(c).
  constantClassAdjustedGrossAndConditionalElectionsVerified : Bool
  deriving Repr, ToJson, FromJson
def insuranceGross (x : CoveredPolicy) :=
  x.grossOrEarnedPremium+(x.reserveAtOpening-reserve954 x.reserve)+x.otherIncome
def contractualCost (x : CoveredPolicy) :=
  (reserve954 x.reserve-x.reserveAtOpening)+x.otherAllowableExpenses
def insuranceNet953 (x : CoveredPolicy) := insuranceGross x-contractualCost x
def subchapterIncome (x : CoveredPolicy) (relatedTest : Bool) :=
  x.issuingSubjectUnderL && !policyExempt x.reserve.policy relatedTest
def connectedPolicy (x : CoveredPolicy) := x.insuredShareholderOrRelated || x.directorPartnerOrEmploymentLiability
def relatedSpecialContract (x : CoveredPolicy) := connectedPolicy x && subchapterIncome x true
def rpiiWeight (x : CoveredPolicy) : Fraction :=
  ⟨x.otherGrossRelated+(if relatedSpecialContract x then insuranceGross x else 0),
   x.otherGrossRPIITest+(if subchapterIncome x true then insuranceGross x else 0)⟩
def relatedGrossNet (x : CoveredPolicy) := x.otherNetRelated + if relatedSpecialContract x then insuranceNet953 x else 0
def insurerTests (x : CoveredPolicy) : Overseas.Issuer :=
  let a := x.owner
  ⟨a.shareholderGroup,a.insuredGroupHigh,rpiiWeight x,electedRelatedECI a,x.reserve.policy.subchapterL,
   a.taxSecured && a.treatyWaived && (a.domestic == .ongoing || a.domestic == .making),
   if x.issuingSubjectUnderL then insuranceNet953 x else 0,if policyExempt x.reserve.policy false then insuranceNet953 x else 0⟩
structure CurrentlyInsured where
  domestic : Bool
  domesticContinues : Bool
  firstYearAssessment : Nat
  connected : Bool
  eciContinues : Bool
  ordinaryBeforeRPIICoordination : Nat
  special : Bool
  relatedBase : Nat
  usOnlyShare : Nat
  allEarningsShare : Nat
  relatedInclusion : Nat
  specialSaleRule : Bool
  deriving Repr, DecidableEq, ToJson
def insuranceOwnerResult (x : CoveredPolicy) : Option CurrentlyInsured := do
  let a := x.owner
  let i := insurerTests x
  let owner := a.actualShare
  let u := a.totalActualUS
  guard (x.constantClassAdjustedGrossAndConditionalElectionsVerified && validOwner953 a &&
    investmentsValid x.reserve && x.otherGrossRelated ≤ x.otherGrossRPIITest && x.otherNetRelated ≤ x.otherGrossRelated &&
    x.relatedExclusions954and952 ≤ relatedGrossNet x && contractualCost x ≤ insuranceGross x)
  let domesticContinues := Overseas.domesticTreatment i
  let domestic := domesticContinues || a.domestic == .ongoing
  let first := if domestic && a.domestic == .making then min 1500000 (DRD.ratio 3 400 a.capitalAndSurplus1987) else 0
  let e := !domestic && electedRelatedECI a
  let ordinary := if !domestic && a.ordinaryInsuranceCompanyUnder957 then
    x.otherNetOrdinaryInsurance+(i.issuingIncomeSubjectIfDomestic-i.qualifiedExemptHomeRisks) else 0
  let special := !domestic && Overseas.relatedRule i
  let related := relatedGrossNet x-x.relatedExclusions954and952
  let restricted := if special then DRD.ratio (owner.owned*u.total) (owner.total*u.owned) related else 0
  let normal := International.weight x.companyEP owner
  let sale := Overseas.insuranceAny a.shareholderGroup && owner.owned > 0 && i.meetsDomesticSubchapterL &&
    (!domestic || a.pre1988Earnings > 0)
  return ⟨domestic,domesticContinues,first,e,e && !disqualifiedInsurance a,ordinary,special,
    related,restricted,normal,min restricted normal,sale⟩
def insuranceShareExample (k : Election953) : CoveredPolicy :=
  let a : ForeignInsuranceOwner := ⟨Overseas.percentOwned 25,Overseas.percentOwned 20,⟨2,100⟩,⟨25,100⟩,
    0,false,false,.unused,k,true,true,0,5000000,0,340000,220000000,false,false⟩
  ⟨a,{investedReserves 41800 with policy := locallyInsured false},true,true,false,
   20000,38000,0,2000,0,0,0,0,80000,0,0,60000,true⟩
def withInsuranceECI (k : Election953) (days : Nat) :=
  let x := insuranceShareExample .unused
  let a := {x.owner with
    shareholderGroup := Overseas.percentOwned 60,regularCFCRun := days,
    ordinaryHolderDirectOrIndirect := true,eci := k}
  insuranceOwnerResult {x with owner := a}
theorem small_insured_owner :
    (insuranceOwnerResult (insuranceShareExample .unused)).map (fun r => (r.usOnlyShare,r.allEarningsShare,r.relatedInclusion)) =
      some (1440,1200,1200) ∧
    (insuranceOwnerResult (insuranceShareExample .making)).map (fun r => (r.domestic,r.firstYearAssessment,r.relatedInclusion)) =
      some (true,1500000,0) := by constructor <;> decide +kernel
theorem existing_coverage_lasts_through_failure :
    (withInsuranceECI .making 30).map (·.connected) = some false ∧
    (withInsuranceECI .ongoing 30).map (fun v => (v.connected,v.eciContinues)) = some (true,false) ∧
    (withInsuranceECI .making 29).map (·.eciContinues) = some true :=
  by refine ⟨?_,?_,?_⟩ <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
