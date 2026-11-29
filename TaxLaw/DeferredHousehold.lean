import TaxLaw.HomeTransfer
namespace TaxLaw.CountyDeferral
open SourceReading Procedure Merchants Lean
structure Household where
 agiDisallowingNetLossesDepreciationNoncash : Int
 retirementContributions : Nat
 lottery : Nat
 exemptInterest : Nat
 outsideGiftsInheritancesIncludingKind : Nat
 lifeProceeds : Nat
 lastIllnessAndFuneral : Nat
 nontaxablePensions : Nat
 excludedHomeGain : Nat
 exemptMilitaryAndScholarships : Nat
 assistanceAndRailBenefits : Nat
 sickTemporaryWCAndUnemployment : Nat
 socialSecurityExMedicareAndVeterans : Nat
 excessAMTIIfRequired : Nat
 deriving Repr,FromJson,ToJson
/-- Dollars assigned to the preceding calendar year, only while a household member. -/
def householdIncome (x : Household) : Int :=
 x.agiDisallowingNetLossesDepreciationNoncash +
 (x.retirementContributions + (x.lottery-600) + x.exemptInterest +
  (x.outsideGiftsInheritancesIncludingKind-300) + (x.lifeProceeds-x.lastIllnessAndFuneral) +
  x.nontaxablePensions + x.excludedHomeGain + x.exemptMilitaryAndScholarships +
  x.assistanceAndRailBenefits + x.sickTemporaryWCAndUnemployment +
  x.socialSecurityExMedicareAndVeterans + x.excessAMTIIfRequired : Nat)
theorem residence_gain_counted (h : Household) (n : Nat) :
 householdIncome {h with excludedHomeGain:=h.excludedHomeGain+n}=householdIncome h+n := by
 simp only [householdIncome];omega
def sufficientEquity (fair obligations : Nat) := fair>0 && 5*(fair-obligations)≥fair
theorem debt_ceiling (fair debt : Nat) :
 sufficientEquity fair debt = true ↔ fair>0 ∧ 5*debt≤4*fair := by simp [sufficientEquity];omega
def filingPeriod (fy : Nat) (d : Date) (goodCauseReasonableGrant : Option Date) :=
 let extended := goodCauseReasonableGrant.any (fun (g : Date) => g.valid && d.stamp≤g.stamp &&
   g.stamp≤(fy+1)*10000+630)
 d.valid && d.stamp≥fy*10000+1001 && (d.stamp≤fy*10000+1210 || extended)
structure Request where
 yearStart : Nat
 lawfullyParticipatingCounty : Bool
 ownerAndDwellingQualify : Bool
 appliedThisYear : Date
 extension : Option Date
 fullRetirementAgeAtDeadline : Bool
 blindOrDisabled12050 : Bool
 retroDueBy20110220AgeAtLeast62 : Bool
 onlyClaimant : Bool
 allInformationAndForms : Bool
 refusalOrFraud : Bool
 previousYear : Household
 market : Nat
 liensAndOtherObligations : Nat
 eligibleTaxes : Nat
 availableProgramFunds : Nat
 countyGrants : Bool
 deriving Repr,FromJson,ToJson
structure Result where
 householdDollars : Int
 timely : Bool
 equityOK : Bool
 eligible : Bool
 mayGrant : Bool
 voidIfClaimed : Bool
 deferredDollars : Nat
 deriving Repr,DecidableEq,ToJson
def request (x : Request) : Result :=
 let i := householdIncome x.previousYear
 let timely := filingPeriod x.yearStart x.appliedThisYear x.extension
 let equity := sufficientEquity x.market x.liensAndOtherObligations
 let eligible := i≤35500 && timely && equity && x.lawfullyParticipatingCounty &&
  (x.fullRetirementAgeAtDeadline || x.blindOrDisabled12050 || x.retroDueBy20110220AgeAtLeast62) &&
  x.ownerAndDwellingQualify && x.onlyClaimant && x.allInformationAndForms && !x.refusalOrFraud
 let may := eligible && x.availableProgramFunds≥x.eligibleTaxes
 ⟨i,timely,equity,eligible,may,x.refusalOrFraud,if may && x.countyGrants then x.eligibleTaxes else 0⟩
theorem no_deferral_without_election (x : Request) (h : x.lawfullyParticipatingCounty = false) :
 (request x).deferredDollars = 0 := by simp [request,h]
theorem not_automatic (x : Request) (h : x.countyGrants = false) :
 (request x).deferredDollars = 0 := by simp [request,h]
structure Effects where
 subventionAndApportionment : Nat
 judgmentLienEntireParcel : Nat
 noPenaltiesOrCollectionOnDeferred : Bool
 fiscalYearConfirmation : Option Nat
 indexEachOwnerAndCounty : Bool
def securedEffect (x : Request) (priorBalanceAndInterest : Nat) : Effects :=
 let n := (request x).deferredDollars
 ⟨n,n+priorBalanceAndInterest,n>0,if n>0 then some x.yearStart else none,n>0⟩
def sample (gain : Nat) (grantTax : Bool) : Request :=
 ⟨2025,true,true,⟨2025,10,3⟩,none,true,false,false,true,true,false,
  ⟨30000,0,0,0,0,0,0,0,gain,0,0,0,0,0⟩,500000,400000,4000,6500,grantTax⟩
def title_20800 : Article "CA:20800" :=
  ⟨CivicProperty.institution "County Deferred Property Tax Program for Senior Citizens and Disabled Citizens"⟩
def context_20801 : Article "CA:20801" :=
  ⟨onFacts (fun contextRequiresOtherwise : Bool => !contextRequiresOtherwise)⟩
def claimant_20802 : Article "CA:20802" :=
  ⟨onFacts request⟩
def income_20803 : Article "CA:20803" :=
  ⟨onFacts householdIncome⟩
def interest_20804 : Article "CA:20804" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Bool × Bool =>
    let (dulyRecorded,vendeeInPossession,lifeEstateRecorded,cotenantOrCommunity,trustInterest,registeredPermanentLocalMobile,otherwiseEligible) := q
    dulyRecorded && (vendeeInPossession || lifeEstateRecorded || cotenantOrCommunity || trustInterest || registeredPermanentLocalMobile || otherwiseEligible))⟩
def participation_20805 : Article "CA:20805" :=
  ⟨onFacts (fun elected20810 : Bool => elected20810)⟩
def scope_20806 : Article "CA:20806" :=
  ⟨title_20800.rule⟩
def propertyTaxes_20807 : Article "CA:20807" :=
  ⟨onFacts (fun q : Bool × Nat × Nat =>
    let (imposedOnResidenceRequestedYear,adValorem,specialAssessment) := q
    if imposedOnResidenceRequestedYear then adValorem+specialAssessment else 0)⟩
def dwelling_20808 : Article "CA:20808" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool =>
    let (coveredOwnedPrincipal,allowableCoOwners,equity,securedBill,lifeOrContract,writtenConsent,possessoryOther,floating) := q
    coveredOwnedPrincipal && allowableCoOwners && equity && securedBill && (!lifeOrContract || writtenConsent) && !possessoryOther && !floating)⟩
def resolution_20810 : Article "CA:20810" :=
  ⟨onFacts (fun q : Bool × Bool × Date =>
    let (resolution,retro,due) := q
    resolution && (!retro || due.stamp≤20110220))⟩
def approval_20811 : Article "CA:20811" :=
  ⟨onFacts (fun q : Request × Nat => securedEffect q.1 q.2)⟩
def period_20812 : Article "CA:20812" :=
  ⟨onFacts (fun q : Nat × Date × Option Date × Bool × Bool =>
    let (year,day,extensionGranted,declaration,interestStated) := q
    (filingPeriod year day extensionGranted,declaration && interestStated))⟩
end TaxLaw.CountyDeferral
