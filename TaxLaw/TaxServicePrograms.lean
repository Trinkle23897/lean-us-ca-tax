import TaxLaw.MarketEntries
import TaxLaw.TaxAdministration

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

inductive ProgramHost where
  | school | nonprofit | county | tribe | localAgency | coalition | state | agriculturalExtension | other
  deriving Repr, DecidableEq, ToJson, FromJson

inductive FeeKindIRS where
  | planRuling | exemptRuling | planDetermination | exemptDetermination | chiefCounsel | other | cpeo
  deriving Repr, DecidableEq, ToJson, FromJson

inductive ServiceSpending where
  | operations | coordinator | training | equipment | ruralTravel | outreach | financial | other | indirect
  deriving Repr, DecidableEq, ToJson, FromJson

structure GrantRequest where
  kind : ProgramHost
  validApplication : Bool
  clients : List (Nat × Nat) -- income, applicable poverty level
  matching : List (ServiceSpending × Nat)
  years : Nat
  requestedAnnual : Nat
  atMostNominal : Bool := false
  esl : Bool := false
  qualifiedRepresentationWithinLimit : Bool := false
  otherwiseEligibleClinic : Bool := false
  appropriatedProgramCap : Option Nat := none
  specialAnnualClinicCap : Option Nat := none
  allocatedThisYear : Nat := 0
  grantedHere : Nat := 0
  noOtherAgencyAvailable : Bool := false
  filingAndPaymentCompliant : Bool := true
  eligibleForContracts : Bool := true
  preparedToDocument : Bool := true
  preparesFederalFilings : Bool := true
  allVolunteersTrained : Bool := true
  allReturnsReviewed : Bool := true
  priorGrant : Bool := false
  failsStandards : Bool := false
  failsPurpose : Bool := false
  correctionDocumented : Bool := false
  underserved : Bool := false
  education : Bool := false
  targetedOutreach : Bool := false
  deriving Repr, ToJson, FromJson
def volunteersHost (x : GrantRequest) :=
  match x.kind with
  | .state | .agriculturalExtension => x.noOtherAgencyAvailable
  | .other => false
  | _ => true
def volunteerEntity (x : GrantRequest) :=
  volunteersHost x && x.filingAndPaymentCompliant && x.eligibleForContracts && x.preparedToDocument
def futureGrantBlocked (x : GrantRequest) :=
  x.priorGrant && (x.failsStandards || x.failsPurpose) && !x.correctionDocumented
def targetClient (volunteers : Bool) (p : Nat × Nat) : Bool :=
  if volunteers then p.1 ≤ 68675 else 2*p.1 ≤ 5*p.2
def matchingSpend (x : GrantRequest) (k : ServiceSpending) :=
  ((x.matching.filter (fun p => p.1 == k)).map Prod.snd).sum
structure GrantCeiling where
  targetCount : Nat
  entityEligible : Bool
  qualifyingProgram : Bool
  admissibleMatch : Nat
  annualAppropriationLeft : Nat
  annualAwardLimit : Nat
  priority : Bool
  deriving Repr, DecidableEq, ToJson
def grantCeiling (vita : Bool) (x : GrantRequest) : GrantCeiling :=
  let count := (x.clients.filter (targetClient vita)).length
  let total := x.clients.length
  let entity := if vita then volunteerEntity x else
    x.kind == .school || x.kind == .nonprofit || x.otherwiseEligibleClinic
  let qualified := entity && if vita then
    total > 0 && 10*count ≥ 9*total && x.preparesFederalFilings && x.allVolunteersTrained &&
      x.allReturnsReviewed && !futureGrantBlocked x
    else Examination.clinic x.atMostNominal x.esl x.qualifiedRepresentationWithinLimit count total
  let money := ((x.matching.filter (fun p => p.1 != .indirect && (!vita || p.1 != .other))).map Prod.snd).sum
  let totalLeft := x.appropriatedProgramCap.getD (if vita then 30000000 else 6000000)-x.allocatedThisYear
  let annual := if vita then totalLeft else min totalLeft (x.specialAnnualClinicCap.getD 100000-x.grantedHere)
  let limit := if qualified && x.validApplication && 0 < x.years && x.years ≤ 3 then
    min annual (min x.requestedAnnual money) else 0
  ⟨count,entity,qualified,money,totalLeft,limit,vita && qualified && x.underserved && x.education && x.targetedOutreach⟩
structure FederalBudgetPie where
  currentAvailableYear : Nat
  defense : Nat
  veterans : Nat
  foreignAffairs : Nat
  retirement : Nat
  development : Nat
  medicalFoodAssistance : Nat
  healthUnemploymentHousing : Nat
  government : Nat
  interest : Nat
  payroll : Nat
  individuals : Nat
  corporate : Nat
  deficit : Nat
  otherTaxes : Nat
  deriving Repr, ToJson, FromJson
def spendingSlices (x : FederalBudgetPie) :=
  [x.defense+x.veterans+x.foreignAffairs,x.retirement,x.development,
    x.medicalFoodAssistance+x.healthUnemploymentHousing,x.government,x.interest]
def receiptsSlices (x : FederalBudgetPie) := [x.payroll,x.individuals,x.corporate,x.deficit,x.otherTaxes]
def percentShares (vs : List Nat) (total : Nat) :=
  if total == 0 then [] else vs.map (fun a => (100*a,total))
structure UserCharge where
  kind : FeeKindIRS
  scheduled : Nat
  permittedReduction : Nat
  annualPaid : Nat
  planYear : Nat
  filedWithinEligibleAmendmentPeriod : Bool
  prototypeSponsor : Bool
  allEmployersEligibleWithNonHCE : Bool
  deriving Repr, ToJson, FromJson
def exemptLetter (x : UserCharge) :=
  x.kind == .planDetermination && !x.prototypeSponsor && x.allEmployersEligibleWithNonHCE &&
    (x.planYear ≤ 5 || x.filedWithinEligibleAmendmentPeriod)
def classFloor : FeeKindIRS → Nat
  | .planRuling => 250 | .exemptRuling => 350
  | .planDetermination => 300 | .exemptDetermination => 275
  | .chiefCounsel => 200 | _ => 0
def charge7528 (x : UserCharge) :=
  let amount := x.scheduled-x.permittedReduction
  if exemptLetter x then 0 else if x.kind == .cpeo then min amount (1000-x.annualPaid) else amount
structure IdentityAlert where
  suspicionDetermination : Bool
  unsafeNow : Bool
  employment : Bool
  payeeFormSentBySSA : Bool
  mismatch : Bool
  investigation : Option Bool
  substantiated : Option Bool
  action : Option Bool
  referral : Option Bool
  deriving Repr, ToJson, FromJson
inductive ServiceGrantResult where
  | charts (year : Nat) (outlays revenues footnotes : List (Nat × Nat))
  | grant (award : GrantCeiling)
  | charge (excludedFromAverage : Bool) (classMinimumAverage payableInAdvance : Nat)
  | identity (reviewWages noticeDuty transmitNow : Bool) (statusAvailable : List (Option Bool))
  deriving Repr, DecidableEq, ToJson
def freeAgency : GrantRequest :=
  {kind := .nonprofit,validApplication := true,
   clients := (List.replicate 9 (40000,16000))++[(97000,16000)],
   matching := [(.equipment,99000),(.indirect,30000),(.coordinator,40000)],years := 3,requestedAnnual := 200000,
   atMostNominal := true,qualifiedRepresentationWithinLimit := true,specialAnnualClinicCap := some 200000}

def federalBudgetGraphsValue (x : FederalBudgetPie) : ServiceGrantResult :=
  let a := spendingSlices x
  let b := receiptsSlices x
  .charts x.currentAvailableYear (percentShares a a.sum) (percentShares b b.sum)
    (percentShares [x.defense,x.veterans,x.foreignAffairs,x.medicalFoodAssistance,x.healthUnemploymentHousing] a.sum)

def clinicGrantsValue (x : GrantRequest) : ServiceGrantResult :=
  .grant (grantCeiling false x)

def serviceFeesValue (x : UserCharge) : ServiceGrantResult :=
  .charge (exemptLetter x) (classFloor x.kind) (charge7528 x)

def identityNoticesValue (x : IdentityAlert) : ServiceGrantResult :=
  .identity (x.payeeFormSentBySSA && x.mismatch) x.suspicionDetermination
    (x.suspicionDetermination && !x.unsafeNow)
    (if x.suspicionDetermination && !x.unsafeNow then [x.investigation,x.substantiated,x.action,x.referral] else [])

def volunteerGrantsValue (x : GrantRequest) : ServiceGrantResult :=
  .grant (grantCeiling true x)


theorem clinic_match_excludes_overhead :
    (grantCeiling false freeAgency).annualAwardLimit = 139000 ∧
    (grantCeiling false {freeAgency with specialAnnualClinicCap := none}).annualAwardLimit = 100000 ∧
    (grantCeiling true {freeAgency with allReturnsReviewed := false}).annualAwardLimit = 0 :=
  by decide +kernel

def federalBudgetGraphsRows (x : FederalBudgetPie) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let a := spendingSlices x
  let b := receiptsSlices x

  [[traceIf true "Form 1040 instruction booklet"],
   [val true a.sum],
   [val true b.sum],
   [countIf true a.length],
   [countIf true a.length],
   [val true (a[0]?.getD 0)],
   [val true (a[1]?.getD 0)],
   [val true (a[2]?.getD 0)],
   [val true (a[3]?.getD 0)],
   [val true (a[4]?.getD 0)],
   [val true (a[5]?.getD 0)],
   [countIf true b.length],
   [val true (b[0]?.getD 0)],
   [val true (b[1]?.getD 0)],
   [val true (b[2]?.getD 0)],
   [val true (b[3]?.getD 0)],
   [val true (b[4]?.getD 0)],
   [ok (a.sum > 0)],
   [val true x.defense, val true x.veterans, val true x.foreignAffairs],
   [traceIf true "Agriculture, resources, environment, transportation, education, training, development, space, energy and science"],
   [val true x.medicalFoodAssistance, val true x.healthUnemploymentHousing],
   [countIf true x.currentAvailableYear]]

def clinicGrantsRows (x : GrantRequest) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let spend (k : ServiceSpending) := val true (matchingSpend x k)
  let z := grantCeiling false x

  List.flatten
    [[[val true z.annualAwardLimit],
      [ok z.qualifyingProgram],
      [ok z.qualifyingProgram],
      [ok x.atMostNominal],
      [ok x.qualifiedRepresentationWithinLimit],
      [ok x.esl],
      [ok (z.qualifyingProgram && !x.esl)],
      [countIf true z.targetCount],
      [val x.qualifiedRepresentationWithinLimit 50000],
      [ok z.entityEligible],
      [ok (x.kind == .school)],
      [ok (x.kind == .nonprofit)],
      [ok x.qualifiedRepresentationWithinLimit],
      [val true z.annualAppropriationLeft],
      [val true (x.specialAnnualClinicCap.getD 100000)],
      [countIf (x.years ≤ 3) x.years],
      [ok x.validApplication],
      [countIf true x.clients.length]],
     List.replicate 3 [checkIf x.validApplication "Local coverage, quality and alternative funding"],
     [[val true z.admissibleMatch],
      [spend .coordinator],
      [spend .equipment],
      [spend .indirect]],
     List.replicate 3 [traceIf z.qualifyingProgram "May provide clinic eligibility, location and contact information"]]

def serviceFeesRows (x : UserCharge) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n

  List.flatten
    [[[val true (charge7528 x)],
      [val true (charge7528 x)],
      [ok (x.kind == .other)]],
     List.replicate 3 [val true x.scheduled],
     [[val true (charge7528 x)],
      [val true x.permittedReduction],
      [ok (exemptLetter x)],
      [ok (x.planYear > 5 && !x.filedWithinEligibleAmendmentPeriod)],
      [countIf true x.planYear],
      [ok x.filedWithinEligibleAmendmentPeriod],
      [ok x.prototypeSponsor],
      [ok (x.kind == .planDetermination)],
      [ok (x.kind == .planDetermination)],
      [ok x.allEmployersEligibleWithNonHCE],
      [ok (exemptLetter x)],
      [val true (classFloor x.kind)],
      [val (x.kind == .cpeo) (charge7528 x)]]]

def identityNoticesRows (x : IdentityAlert) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let now := x.suspicionDetermination && !x.unsafeNow

  [[ok x.suspicionDetermination],
   [traceIf now "Notify without jeopardizing investigation"],
   [traceIf now "Notify without jeopardizing investigation"],
   [traceIf now "Law enforcement reporting guidance"],
   [traceIf now "Steps to permit investigation"],
   [traceIf now "Protective actions"],
   [traceIf now "Offer identity protection"],
   [traceIf now "Update individual or designee when available"],
   [ok (now && x.investigation.isSome)],
   [ok (now && x.substantiated.isSome)],
   [ok now],
   [ok (now && x.action.isSome)],
   [ok (now && x.referral.isSome)],
   [ok x.employment],
   [ok (x.payeeFormSentBySSA && x.mismatch)],
   [ok x.payeeFormSentBySSA],
   [ok x.payeeFormSentBySSA],
   [ok x.mismatch]]

def volunteerGrantsRows (x : GrantRequest) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let spend (k : ServiceSpending) := val true (matchingSpend x k)
  let z := grantCeiling true x
  let host (k : ProgramHost) := ok (x.kind == k && volunteersHost x)

  List.flatten
    [[[val true z.annualAwardLimit],
      [val true z.admissibleMatch],
      [spend .operations],
      [spend .coordinator],
      [spend .training],
      [spend .equipment],
      [spend .ruralTravel],
      [spend .outreach],
      [spend .financial],
      [val true z.admissibleMatch],
      [spend .coordinator],
      [spend .equipment],
      [spend .operations],
      [spend .indirect],
      [ok x.validApplication],
      [ok z.priority],
      [ok x.targetedOutreach],
      [ok x.education],
      [ok x.underserved],
      [val true z.admissibleMatch],
      [ok x.priorGrant],
      [ok x.failsPurpose],
      [ok x.failsStandards],
      [ok x.priorGrant],
      [ok x.priorGrant],
      [ok (x.failsStandards || x.failsPurpose)],
      [ok x.failsStandards],
      [ok x.failsPurpose],
      [ok (futureGrantBlocked x)],
      [ok z.qualifyingProgram],
      [ok z.qualifyingProgram],
      [countIf true z.targetCount],
      [ok z.entityEligible],
      [ok x.allVolunteersTrained],
      [ok x.allReturnsReviewed],
      [ok z.entityEligible],
      [ok (volunteersHost x)],
      [ok x.filingAndPaymentCompliant],
      [ok x.eligibleForContracts],
      [ok x.preparedToDocument],
      [ok (volunteersHost x)],
      [host .school],
      [host .nonprofit],
      [ok ([ProgramHost.localAgency,.county,.tribe].contains x.kind)],
      [host .county],
      [host .tribe],
      [host .coalition],
      [ok x.noOtherAgencyAvailable],
      [host .state],
      [host .agriculturalExtension],
      [val true 68675],
      [ok x.underserved],
      [countIf (x.years ≤ 3) x.years],
      [val true z.annualAppropriationLeft],
      [traceIf z.qualifyingProgram "Promote qualified programs and provide information"],
      [traceIf z.qualifyingProgram "Promote qualified programs and provide information"]],
     List.replicate 3 [traceIf x.priorGrant "Encourage LITC eligibility and contact referrals"]]

inductive TaxServiceGrantsQuestion where
  | federalBudgetGraphs (facts : FederalBudgetPie)
  | clinicGrants (facts : GrantRequest)
  | serviceFees (facts : UserCharge)
  | identityNotices (facts : IdentityAlert)
  | volunteerGrants (facts : GrantRequest)
  deriving Repr, ToJson, FromJson

def taxServiceGrantsPlan : TaxServiceGrantsQuestion → Plan TradeEffect
  | .federalBudgetGraphs x => ⟨"US:7523",federalBudgetGraphsRows x⟩
  | .clinicGrants x => ⟨"US:7526",clinicGrantsRows x⟩
  | .serviceFees x => ⟨"US:7528",serviceFeesRows x⟩
  | .identityNotices x => ⟨"US:7529",identityNoticesRows x⟩
  | .volunteerGrants x => ⟨"US:7526A",volunteerGrantsRows x⟩

abbrev taxServiceGrantsRule := readPlan taxServiceGrantsPlan
theorem taxServiceGrants_cases (k : String) (x : TaxServiceGrantsQuestion) (v : Judgments TradeEffect) :
    resolve (taxServiceGrantsRule k) x = some v ↔ permits (taxServiceGrantsRule k) x v :=
  prescribed_effect _ _ _

def taxServiceGrantsAnswer (x : TaxServiceGrantsQuestion) :=
  some (match x with
    | .federalBudgetGraphs q => federalBudgetGraphsValue q
    | .clinicGrants q => clinicGrantsValue q
    | .serviceFees q => serviceFeesValue q
    | .identityNotices q => identityNoticesValue q
    | .volunteerGrants q => volunteerGrantsValue q)

def taxServiceGrantsCalcRule (k : String) (x : TaxServiceGrantsQuestion) : Option (Resolution ServiceGrantResult) := do
  let ok : Bool := match x with
    | .federalBudgetGraphs _ => k == "US:7523"
    | .clinicGrants _ => k == "US:7526"
    | .serviceFees _ => k == "US:7528"
    | .identityNotices _ => k == "US:7529"
    | .volunteerGrants _ => k == "US:7526A"
  guard ok
  let r ← taxServiceGrantsAnswer x
  return .onlyWhen true r r

theorem taxServiceGrantsCalc_exact (k : String) (x : TaxServiceGrantsQuestion) (r : ServiceGrantResult) :
    resolve (taxServiceGrantsCalcRule k) x = some r ↔ permits (taxServiceGrantsCalcRule k) x r :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
