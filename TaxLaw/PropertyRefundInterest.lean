import TaxLaw.PropertyRefundLimit
namespace TaxLaw.ParcelRefund
open SourceReading Procedure Merchants Lean
inductive Start where
 | timelyValuationAppeal | baseYearCorrection | roll4831or4876
 | eminentDomain (deed : Date)
 | other (filed : Date)
 deriving Repr,ToJson,FromJson
def beginDay (payment : Date) : Start → Date
 | .eminentDomain d => d
 | .other claim => OwnerRedemption.laterDate claim payment
 | _ => payment
structure InterestFacts where
 principalCents : Nat
 paid : Date
 start : Start
 computationEnd : Date
 mailedOrDelivered : Date
 missedAfter2635ThirtyDays : Bool
 annualCountyPoolPPM : Nat
 actualDaysOver365CountyRuleAndModernNoImpoundmentConfirmed : Bool
 deriving Repr,ToJson,FromJson
def annual (county : Nat) := max 30000 county
def qualifying (late : Bool) (exactCents : Nat) :=
 if late || exactCents<1000 then 0 else exactCents
theorem threshold_inclusive : qualifying false 1000=1000 := rfl
theorem never_interest_if_late (x : Nat) : qualifying true x=0 := rfl
structure InterestResult where
 interestFrom : Date
 days : Nat
 ratePPM : Nat
 interestCents : Nat
 totalCents : Nat
 deriving Repr,ToJson,DecidableEq
def interest (x : InterestFacts) : Except String InterestResult := do
 let day := beginDay x.paid x.start
 if !x.actualDaysOver365CountyRuleAndModernNoImpoundmentConfirmed || !day.valid || !x.paid.valid ||
    !x.computationEnd.valid || !x.mailedOrDelivered.valid || x.mailedOrDelivered.year != 2025 ||
     x.paid.stamp>x.computationEnd.stamp || day.stamp>x.computationEnd.stamp ||
     !DefaultSale.noticeWindow 0 30 x.computationEnd x.mailedOrDelivered then
   throw "Review calculation period, historical or impounded tax, and applicable county convention."
 let n := civilDay x.computationEnd - civilDay day
 let r := annual x.annualCountyPoolPPM
 let raw := x.principalCents*r*n
 if !x.missedAfter2635ThirtyDays && raw≥365000000000 && raw%365000000 != 0 then
   throw "Confirm rounding of fractional interest."
 let amount := qualifying x.missedAfter2635ThirtyDays (raw/365000000)
 return ⟨day,n,r,amount,amount+x.principalCents⟩
def airCredit (year : Nat) (requiredPartiesSettled : Bool) (county : String) : Option Nat := do
 if !requiredPartiesSettled || year<1998 || year>2002 then none else
 let amounts : List (String × Nat) := [
  ("Alameda",4455110),("Contra Costa",1000),("El Dorado",1000),("Fresno",264630),
  ("Humboldt",500),("Kern",33540),("Los Angeles",18335720),("Monterey",148560),
  ("Orange",2916995),("Riverside",435780),("Sacramento",1070185),("San Bernardino",1991405),
  ("San Diego",4262610),("San Joaquin",1000),("San Mateo",13544005),("Santa Barbara",167880),
  ("Santa Clara",2369080),("Solano",1000)]
 let row ← amounts.find? (fun p => p.1==county)
 return row.2/5
theorem historical_only (county : String) (paid : Bool) : airCredit 2025 paid county=none := by
 simp [airCredit]
def annexation : Article "CA:5096.1" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Date =>
    let (mistakenNotDetached,originalResolution,annexingFireCaseResolution,stillDue56492,completed) := q
    if mistakenNotDetached && (originalResolution || annexingFireCaseResolution) && !stillDue56492 then some completed else none)⟩
def oldSettlements : Article "CA:5096.3" :=
  ⟨onFacts (fun q : Nat × Bool × String =>
    let (year,partiesSettled,county) := q
    airCredit year partiesSettled county)⟩
def retroactivity : Article "CA:5096.5" :=
  ⟨onFacts (fun q : Bool × Date × Date =>
    let (constitutionalRetro,enacted,thisSection) := q
    if constitutionalRetro then some (months (OwnerRedemption.laterDate enacted thisSection) 48) else none)⟩
def publicBuy : Article "CA:5096.7" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (negotiated5081AfterStart,uncollectible5086,unreimbursedAllocated) := q
    if negotiated5081AfterStart && uncollectible5086 then unreimbursedAllocated else 0)⟩
def supplement : Article "CA:5096.8" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat × Nat =>
    let (localElection,reductionToNextOwner,certifiedSale,refund,attributablePostSale) := q
    if localElection && reductionToNextOwner && certifiedSale then some (min refund attributablePostSale,refund-attributablePostSale) else none)⟩
def mayInclude : Article "CA:5099" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (county,otherCityDistrictCountyCollected) := q
    county+otherCityDistrictCountyCollected)⟩
def stateMoney : Article "CA:5100" :=
  ⟨onFacts (fun paidToState : Nat => ("initially pay from county general fund and report",paidToState))⟩
def fundSource : Article "CA:5101" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (district,charterCity) := q
    if district then "no county funds" else if charterCity then "city charter or ordinance" else "appropriate fund and auditor warrant")⟩
def moveToCounty : Article "CA:5102" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (allowedTimeExpired,withoutFiling,boardOrder) := q
    allowedTimeExpired && withoutFiling && boardOrder)⟩
def creditInstead : Article "CA:5103" :=
  ⟨onFacts (fun q : Bool × Nat × Nat × Nat × Nat =>
    let (authorizedWrittenSettlement,tax,accrued,additionalInterestAgreed,applied) := q
    if authorizedWrittenSettlement then some (tax+accrued+additionalInterestAgreed-applied) else none)⟩
def chargesBase : Article "CA:5106" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (paidAfterDelinquency,taxReturned) := q
    if paidAfterDelinquency then some taxReturned else none)⟩
def includeCharges : Article "CA:5107" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Nat =>
    let (tax,penalty,interestDue,levyCosts) := q
    tax+penalty+interestDue+levyCosts)⟩
def courtInterest : Article "CA:5150.5" :=
  ⟨onFacts (fun q : Bool × Date × Date × Date =>
    let (covered830cRecovery,filed,penaltyPaid,judgment) := q
    if covered830cRecovery then some (OwnerRedemption.laterDate filed penaltyPaid,judgment) else none)⟩
def poolRate : Article "CA:5151" :=
  ⟨onFacts interest⟩
def ancillaryFees : Article "CA:5152" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat =>
    let (courtRecovery,specificViolation,assessorShouldUse538,reasonable) := q
    if courtRecovery && specificViolation && assessorShouldUse538 then some reasonable else none)⟩
def impoundedInterest : Article "CA:5153" :=
  ⟨onFacts (fun q : Bool × List Nat =>
    let (impound269061aUsedToRefund,actualRateAccruals) := q
    if impound269061aUsedToRefund then some actualRateAccruals.sum else none)⟩
end TaxLaw.ParcelRefund
