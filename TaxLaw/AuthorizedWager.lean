import TaxLaw.PassageTax
namespace TaxLaw.SpecialExcise
open SourceReading Procedure Merchants Lean
inductive Event where
  | businessSportsOrContest | sportsPoolForProfit | profitLottery | other
  deriving Repr,DecidableEq,ToJson,FromJson
structure Gaming where
  event : Event
  excludedLottery : Bool
  parimutuelLicenseSpecifiedCoinOrQualifyingState : Bool
  acceptedUS : Bool
  placedFromUSWithUSCitizenOrResident : Bool
  legalWhereAccepted : Bool
  chargesIncludingIncidentalCents : Nat
  establishedSeparateTaxCents : Nat
  deriving Repr,ToJson,FromJson
def wagerType (x : Gaming) :=
   x.event != .other && !(x.event==.profitLottery && x.excludedLottery)
def withinUS (x : Gaming) := x.acceptedUS || x.placedFromUSWithUSCitizenOrResident
def wagerTax (x : Gaming) :=
   wagerType x && withinUS x && !x.parimutuelLicenseSpecifiedCoinOrQualifyingState
def wager400 (x : Gaming) :=
  if wagerTax x then
     (x.chargesIncludingIncidentalCents-x.establishedSeparateTaxCents)*(if x.legalWhereAccepted then 1 else 8)
  else 0
def gambling : Article "US:4401" := ⟨onFacts wager400⟩
def lotteries : Article "US:4402" := ⟨onFacts Gaming.parimutuelLicenseSpecifiedCoinOrQualifyingState⟩
def gamblingDays : Article "US:4403" :=
  ⟨direct wagerTax (fun _ => "Liable payor must keep daily records of gross wagers.")⟩
def territorial : Article "US:4404" := ⟨onFacts withinUS⟩
def processWager : Article "US:4405" := ⟨Remedy.references ["4421-4423","Subtitle F"]⟩
def wagesNotPrizes : Article "US:4421" := ⟨onFacts wagerType⟩
def continuingProhibitions : Article "US:4422" :=
  ⟨direct (fun taxPaid : Bool => taxPaid)
     (fun _ => "No exemption from US or state penalty or displacement of state activity taxes.")⟩
def additionalChecks : Article "US:4423" :=
  ⟨direct (fun inspectionNeedful : Bool => inspectionNeedful) (fun _ => "Additional examination authorized.")⟩
def confidentialReturn : Article "US:4424" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
     let (protectedTreasuryInformation,taxAdministrationOrEnforcement,exception6103f) := q
     protectedTreasuryInformation && !taxAdministrationOrEnforcement && !exception6103f)⟩
def monthCount (m : Nat) := if m≤6 then 7-m else 19-m
def rateYear (liableOrAgent allAuthorized : Bool) :=
  if liableOrAgent then (if allAuthorized then 50 else 500) else 0
def annualGambling : Article "US:4411" :=
  ⟨onFacts (fun p : Bool × Bool => rateYear p.1 p.2)⟩
def registerWager : Article "US:4412" :=
  ⟨direct (fun liable4411 : Bool => liable4411) (fun _ => "District registration with prescribed details.")⟩
def occupationalRules : Article "US:4413" :=
  ⟨Remedy.references ["4901","4902","4904","4905","4906"]⟩
def occupationalPenalties : Article "US:4414" := ⟨processWager.rule⟩
def residues : Article "US:4901" :=
  ⟨direct (fun q : Nat × Nat => 1≤q.1 && q.1≤12)
     (fun (commencedIn,annualDollars) => (annualDollars*monthCount commencedIn,12,"Pay before carrying on §4411 activity."))⟩
def partnership : Article "US:4902" :=
  ⟨direct (fun partnersOperatingAtOnePlace : Nat => partnersOperatingAtOnePlace>0)
     (fun _ => "One special tax.")⟩
def secondLocation : Article "US:4903" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
     let (differentPlace,special4411,storageOrOtherException) := q
     differentPlace && !special4411 && !storageOrOtherException)⟩
def pursuits : Article "US:4904" :=
  ⟨onFacts (fun assessedDistinctConcurrentActivitiesWithoutExceptions : List Nat =>
     assessedDistinctConcurrentActivitiesWithoutExceptions.sum)⟩
def predecessor : Article "US:4905" :=
  ⟨direct (fun spouseChildOrLegalRepresentativeSamePremisesAndBusinessOnDeath : Bool =>
     spouseChildOrLegalRepresentativeSamePremisesAndBusinessOnDeath)
     (fun _ => "May continue for remaining term subject to registration requirements.")⟩
def statePenalty : Article "US:4906" :=
  ⟨direct (fun specialTaxPaid : Bool => specialTaxPaid)
      (fun _ => "State penalties and activity taxes unaffected.")⟩
def federalService : Article "US:4907" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (federalAgency,section4411,statutoryExemption) := q
    federalAgency && !section4411 && !statutoryExemption)⟩
theorem part_year (m : Nat) (lower : 1≤m) (upper : m≤12) : 1≤monthCount m ∧ monthCount m≤12 := by
   unfold monthCount; split <;> omega
theorem license_different_from_rate (x : Gaming)
    (exempt : x.parimutuelLicenseSpecifiedCoinOrQualifyingState=true) : wager400 x=0 := by
   simp [wager400,wagerTax,exempt]
end TaxLaw.SpecialExcise
