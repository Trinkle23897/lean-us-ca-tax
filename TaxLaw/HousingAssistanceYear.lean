import TaxLaw.HomeAssistanceFacts

namespace TaxLaw.IncomeDeductionsLaw
open Lean Postponement CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
open California (Date)

structure AidDates where
  fiscalStart : Nat
  filed : Date
  disablingIllnessEnded : Option Date
  perfectedDefect : Bool
  boardAcceptedLate : Bool
  deriving Repr, ToJson, FromJson

def aidFiled (x : AidDates) := fileAssistance x.fiscalStart x.filed x.disablingIllnessEnded
def acceptedClaimDate (x : AidDates) :=
  let s := aidFiled x
  s == .onTime || s == .disability || (s == .discretion && x.boardAcceptedLate)

def assistDateRows (x : AidDates) : List EstimateLine :=
  let s := aidFiled x
  let ok := acceptedClaimDate x
  let w := ordinaryPaymentWindow x.filed x.perfectedDefect
  let (l,h) := w.getD (x.filed,x.filed)
  [taxLine (s == .onTime) "Timely." ++ taxLine (s == .discretion) "FTB may accept through the following June 30.",
   quarterDate (w.isSome && ok) l ++ quarterDate (w.isSome && ok) h ++
     taxLine (w.isNone && ok) "Assist as promptly as practicable after perfection.",
   taxLine (s == .disability) "Medical incapacity extension applies."]

def annualIndexRows (x : Assistance) (limit : Nat) : List EstimateLine :=
  let r := x.factorsFromJuneChanges
  let valid := scaleApplies x && x.baseYear ≥ 2002
  let (a,b) := r.getLast?.getD (0,1)
  [baseLine valid (grow r.dropLast limit) ++
     missingEstimate (!scaleApplies x) "Verify each year's certified California June CPI ratio.",
   quarterDate valid ⟨x.baseYear,2,1⟩,
   taxLine valid ("June CPI multiplier " ++ toString a ++ "/" ++ toString b),
   baseLine valid (grow r limit)]

def assistCapRows (x : Assistance) : List EstimateLine :=
  [taxLine (scaleApplies x && !grossOK x) "No property tax assistance above this adjusted gross limit." ++
    baseLine (scaleApplies x) (grow x.factorsFromJuneChanges 35251)] ++ annualIndexRows x 35251

def matchedTier (x : Assistance) :=
  ((brackets.find? (fun row => x.householdIncome.toNat ≤ 100 * grow x.factorsFromJuneChanges row.1)).map Prod.fst).getD 35251
def assistOwnerRows (x : Assistance) : List EstimateLine :=
  let ok := scaleApplies x && x.fullValue > 0
  [installmentLine ok (allowableBase false x),
   installmentLine ok (schedule false x),numbers ok (percent x)] ++ annualIndexRows x (matchedTier x)
def assistTenantRows (x : Assistance) : List EstimateLine :=
  let ok := scaleApplies x
  [installmentLine ok (allowableBase true x),installmentLine ok (schedule true x),
   baseLine ok (grow x.factorsFromJuneChanges (matchedTier x)),numbers ok (percent x)] ++
  annualIndexRows x (matchedTier x)

structure AidChoice where
  person : Person
  qualifyingLicensedMobilehome : Bool
  applyAsRenter : Option Bool
  deriving Repr, ToJson, FromJson

def selectedAid (x : AidChoice) :=
  if x.applyAsRenter.isSome && !x.qualifyingLicensedMobilehome then none else
    claimType x.person x.applyAsRenter
def assistChoiceRows (x : AidChoice) : List EstimateLine :=
  let p := selectedAid x
  [taxLine (p == some false) "Owner claim under §20543." ++
    taxLine (p == some true) "Renter claim under §20544.",
   taxLine (x.qualifyingLicensedMobilehome && p.isSome) "May elect the owner or renter schedule."]

def payeeReady (p : Recipient) :=
  p == .claimant || p == .survivingSpouse || p == .chosenQualified || p == .chosenHousehold

def recipientRows (x : HouseholdEntitlement) : List EstimateLine :=
  let p := recipient x
  let status := match p with
    | .claimant => "Claimant."
    | .survivingSpouse => "Surviving spouse."
    | .chosenQualified => "Qualified member of household."
    | .chosenHousehold => "Other household member."
    | .decisionByFTB => "Refer dispute to FTB for final decision."
    | .none => "No recipient qualifies."
    | .review => "Verify entitlement."
  [installmentLine (payeeReady p) x.grossClaim ++ taxLine (x.grossClaim ≤ 500) "Claim at or below $5.",
   taxLine true status,
   taxLine x.ownerClaim status,
   taxLine (!x.ownerClaim && oncePerHouse x) "Each qualified renter may file.",
   taxUnless (!x.ownerClaim && x.anotherSpouseSameRentalPremises) x.rebutsOneRenter "Treat spouses as one renter.",
   taxLine x.died status,
   taxLine (x.died && !x.timelyFiledWhileLiving && p == .survivingSpouse) "Spouse may file.",
   taxLine x.postponementByAnotherThisYear "Only the individual who postponed may file."]

structure PaidOrWaived where
  paid : Bool
  cause : Bool
  declaresPaymentUnderPerjury : Bool
  approved : Bool
  deriving Repr, ToJson, FromJson
def waiverRows (x : PaidOrWaived) : List EstimateLine :=
  [taxLine (!x.paid && mayWaive x.cause x.declaresPaymentUnderPerjury) "FTB may waive prior payment."]
def lienOffsetRows (x : AssistanceMoney × Bool) : List EstimateLine :=
  let take := (distribute x.1).toLien
  [installmentLine (x.1.qualifyingLienThisFiscalYear > 0) take,
   taxLine (take > 0 && x.2) "FTB must notify the Controller to adjust the reduced lien."]

def boardOffsetRows (x : AssistanceMoney) : List EstimateLine :=
  let s := distribute x
  let ok := x.completePerjuryClaimFTBForm
  [taxLine ok "Prescribed form filed under penalty of perjury.",
   installmentLine ok s.toFTB ++ installmentLine ok (s.toLien+s.remaining) ++
     missingEstimate (ok && x.appropriatedAvailable != some true) "Confirm funding before disbursement.",
   taxLine true "FTB sets required information by regulation."]

/-- The scale, claimant, funding and competing claims have separate inputs.
    Rent and property qualifications and the applicable year's certified ratios
    are evidence supplied to this computation. Derived amounts are set here. -/
structure HomeAid where
  timing : AidDates
  people : HomePeople
  mobileElection : Option Bool
  eligibleLicensedMobilehome : Bool
  dwellingAndTenureVerified : Bool
  grossNetCashExpenses : Nat
  annualRatios : List (Nat × Nat)
  calendarYearOfScale : Nat
  homeValueCents : Nat
  attributableEligibleTaxCents : Nat
  months : Nat
  rentFraction : Option (Nat × Nat)
  priorPayment : PaidOrWaived
  competitors : HouseholdEntitlement
  funds : AssistanceMoney
  deriving Repr, ToJson, FromJson

structure HomeAidResult where
  incomeYear : Nat
  asTenant : Bool
  annualCents : Nat
  claimCents : Nat
  entitled : Recipient
  disbursement : Option SplitAssistance
  deriving Repr, DecidableEq, ToJson

def homeAid (x : HomeAid) : Option HomeAidResult := do
  let t := x.timing
  guard (x.people.program == .assistance && t.fiscalStart == x.people.fiscalYearStart &&
    x.calendarYearOfScale == t.fiscalStart+1 &&
    x.dwellingAndTenureVerified && acceptedClaimDate t)
  let tenant ← selectedAid ⟨withAbsence x.people,x.eligibleLicensedMobilehome,x.mobileElection⟩
  let paid := x.priorPayment
  guard (tenant || (x.homeValueCents > 0 &&
    (paid.paid || (paid.approved && mayWaive paid.cause paid.declaresPaymentUnderPerjury))))
  let amount := income .assistance tenant x.people.household
  let a : Assistance := ⟨x.calendarYearOfScale,amount,x.grossNetCashExpenses,x.annualRatios,
                         x.homeValueCents,x.attributableEligibleTaxCents⟩
  guard (scaleApplies a)
  let annual := schedule tenant a
  let gross ← if tenant then annualRentHelp ⟨true,0,0,x.months,x.rentFraction,annual⟩ else some annual
  let ent := recipient {x.competitors with grossClaim := gross, ownerClaim := !tenant}
  let payment := if payeeReady ent then payIfFunded {x.funds with legallyAllowable := gross} else none
  return ⟨t.fiscalStart,tenant,annual,gross,ent,payment⟩

def householdAidRule (k : String) (x : HomeAid) : Option (Resolution HomeAidResult) := do
  guard (["20514","20541","20542","20543","20544","20561","20562","20563","20564"].contains k)
  let r ← homeAid x
  return .onlyWhen true r r
theorem householdAid_cases (k : String) (x : HomeAid) (v : HomeAidResult) :
    resolve (householdAidRule k) x = some v ↔ permits (householdAidRule k) x v :=
  prescribed_effect _ _ _

def aid2001 : Assistance := ⟨2001,881200,881200,[],6800000,68000⟩
def aidHeirs : HouseholdEntitlement :=
  ⟨47260,true,false,true,false,false,false,true,true,false,true,false,true,true,false⟩
def aidOffset : AssistanceMoney := ⟨true,47260,10000,false,7000,17000,30000,some true⟩

/-- Demonstrate the printed 2001 scale. The appropriation and other
    entitlement facts are hypothetical. -/
def aidTrial (funded : Option Bool) : HomeAid :=
  let people := {housePeople with
    program := .assistance, fiscalYearStart := 2000
    household := ⟨{adjusted17072 := 881200},none,[]⟩}
  ⟨⟨2000,⟨2001,10,15⟩,none,false,false⟩, people, none, false, true,881200,[],2001,
   6800000,68000,12,none,⟨true,false,false,false⟩,aidHeirs,
   {aidOffset with appropriatedAvailable := funded}⟩

theorem unconfirmed_funding_stops_disbursement :
    homeAid (aidTrial none) = some ⟨2000,false,47260,47260,.survivingSpouse,none⟩ ∧
    homeAid (aidTrial (some true)) =
      some ⟨2000,false,47260,47260,.survivingSpouse,some ⟨10000,30000,7260⟩⟩ ∧
    (homeAid {aidTrial (some true) with grossNetCashExpenses := 3525101}).map (·.claimCents) = some 0 ∧
    homeAid {aidTrial none with calendarYearOfScale := 2025} = none := by
  decide +kernel

end TaxLaw.IncomeDeductionsLaw
