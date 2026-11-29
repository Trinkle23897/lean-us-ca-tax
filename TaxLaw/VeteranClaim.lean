import TaxLaw.DwellingRelief

namespace TaxLaw.Relief
open Lean California SourceReading

/-- §205(a)–(z) in statutory order. Unit of service must identify
    the named conflict. Year/month-only bounds use that precision. -/
private def periods : List (Nat × Nat) :=
  [(17750419,17840114),(18120618,18150217),(18320406,18320802),(18460424,18480530),
   (18610418,18660820),(18980421,18990411),(18990411,19020704),(19000620,19010515),
   (18550101,18561231),(18650101,18681231),(18670101,18691231),(18720101,18731231),
   (18730101,18731231),(18740101,18751231),(18760101,18771231),(18770101,18771231),
   (18780101,18781231),(18780101,18791231),(18790901,18801130),(18850101,18861231),
   (18901101,18910131),(19170406,19181111),(18950101,18961231),(19411207,19470101),
   (19500627,19550131),(19640805,19750508)]

inductive MilitaryService where
  | conflict (zeroBasedLetter : Nat) (served : Date)
  | firstNicaragua | secondNicaragua | yangtze | otherCampaign (congressionalMedal : Bool)
def designated : MilitaryService → Bool
  | .conflict war day => day.valid && periods[war]?.any (fun (a,b) => a ≤ day.stamp && day.stamp ≤ b)
  | .otherCampaign m => m
  | _ => true
def wartime : Article "CA:205" := ⟨direct (fun _ => true) designated⟩
def rerated : Article "CA:205.1" :=
  ⟨direct (fun _ : Bool × Nat => true)
          (fun x => if x.1 then (4000,x.2,4) else (1000,x.2,1))⟩

structure Disabled where
  blindEach5of200OrFieldAtMost5 : Bool
  limbsLostUnderStatutoryDefinition : Nat
  disabilityPercent : Nat
  compensationAt100ForUnemployability : Bool
  totalFromServiceInjuryOrDisease : Bool
  deriving Repr, ToJson, FromJson

def disabled (x : Disabled) :=
  x.blindEach5of200OrFieldAtMost5 || x.limbsLostUnderStatutoryDefinition ≥ 2 ||
   ((x.disabilityPercent == 100 || x.compensationAt100ForUnemployability) && x.totalFromServiceInjuryOrDisease)

inductive Claimant where
  | veteran (armedServiceNotDishonorable warMedalOrReleasedForDisability vaBenefits : Bool) (rating : Disabled)
  | survivor (unmarried qualifiedVeteranLifetimeOr1977 activeDutyConnectedDeath
              disabledVeteranDiedConnectedDisease otherConnectedDeath : Bool)
  deriving Repr, ToJson, FromJson
def meets : Claimant → Option Bool
  | .veteran service period va rating =>
    if rating.disabilityPercent > 100 then none else some (service && period && va && disabled rating)
  | .survivor u qualified active disease other =>
    if u && other && !(qualified || active || disease) then none
    else some (u && (qualified || active || disease))

def veteranPresent (p : Claimant) (s : Realty.Occupation) : Option Bool :=
  match s with
  | .principal => some true
  | .careFacility _ would _ other => some (would && !other)
  | .destroyed .. =>
    match p with
    | .veteran .. => some (Realty.occupied s)
    | _ => none
  | .damaged .. => none
  | _ => some false

structure ClaimantCase where
  claimant : Claimant
  occupation : Realty.Occupation
  eligibleOwnershipCents : Nat
  assessedCents : Nat
  annualHouseholdIncome : Nat
  annualLowIncomeClaim : Bool
  timelyBasicClaimAndEvidence : Bool
  applicableTextConfirmed : Bool
  deriving Repr, ToJson, FromJson

structure EligibleShare where
  allowed : Bool
  exemptCents : Nat
  otherwiseTaxableCents : Nat
  anotherHomeownerExemptionBarred : Bool
  deriving Repr, ToJson, DecidableEq

def assessedShare (x : ClaimantCase) : Except String EligibleShare := do
  if !x.applicableTextConfirmed || !x.timelyBasicClaimAndEvidence ||
      x.eligibleOwnershipCents > x.assessedCents then throw "Review the applicable 2025 text, filing and ownership"
  let some disability := meets x.claimant | throw "Review VA evidence and survivor/service-connected death rules"
  let some present := veteranPresent x.claimant x.occupation | throw "Resolve disaster occupancy separately"
  let ok := disability && present && x.eligibleOwnershipCents > 0
  let exemption := if ok then Property.exemptCents
    (.disabledVeteran x.annualHouseholdIncome x.annualLowIncomeClaim) x.eligibleOwnershipCents else 0
  return ⟨ok,exemption,x.assessedCents-exemption,ok⟩

def disabledHome : Article "CA:205.5" :=
  ⟨direct (fun _ => true) (fun x => (assessedShare x).toOption)⟩

/-- Future values are separately indexed. No 2025 calculation uses
    them. This arithmetic assumes eligibility under the distinct
    §205.5.1 test, including subsection (b)'s survivor conditions. -/
structure Future where
  year : Nat
  eligibleOnSpecialTerms : Bool
  value : Nat
  valueLimit : Nat
  income : Nat
  incomeLimit : Nat
  switchAt : Nat
  oldAmount : Nat

def laterYears (year : Nat) := year ≥ 2027 && year < 2032
def futureMoney (p : Future) :=
  if p.income ≤ p.incomeLimit then 100*min p.value p.valueLimit
  else if p.value ≤ p.switchAt then 100*min p.value p.oldAmount
  else 50*min p.value p.valueLimit
def laterVet : Article "CA:205.5.1" :=
  ⟨direct (fun p => laterYears p.year && p.eligibleOnSpecialTerms) futureMoney⟩

theorem cannot_backdate (p : Future) (old : p.year = 2025) :
    (laterYears p.year && p.eligibleOnSpecialTerms) = false := by simp [old,laterYears]

def veteran (income ownsDollars : Nat) : ClaimantCase :=
  ⟨.veteran true true true ⟨false,0,80,true,true⟩,.principal,100*ownsDollars,
   70000000,income,true,true,true⟩

theorem partial_claim :
    (assessedShare (veteran 78718 200000)).toOption.map EligibleShare.exemptCents = some 20000000 ∧
    (assessedShare (veteran 78719 200000)).toOption.map EligibleShare.exemptCents = some 17529800 ∧
    (assessedShare (veteran 78718 700000)).toOption.map EligibleShare.exemptCents = some 26295000 :=
  by decide +kernel
end TaxLaw.Relief
