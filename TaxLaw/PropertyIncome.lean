import TaxLaw.HousingStock
import TaxLaw.ReturnDates

namespace TaxLaw.Postponement
open SourceReading Lean
open California (Date)

/-! California RTC Part 10.5, chapters 1 through 4. Currency is
    integer cents unless named dollars. Each fiscal year starts in
    July of the named year. No names, parcel numbers or other
    identifying information are required. -/
inductive Program where
  | assistance | ordinary | cooperative | manufactured | possessory
  deriving DecidableEq, Repr, FromJson, ToJson

def deferred (p : Program) := p != .assistance

def applyAll {α β} (u : α → β) := direct (fun _ => true) u

def either {α β} (condition change : α → Bool) (normal other : α → β) :=
  checked condition change normal other (fun x => if change x then other x else normal x)
    (fun _ _ => rfl)

def name (p : Program) := match p with
  | .assistance => "Gonsalves-Deukmejian-Petris Senior Citizens Property Tax Assistance Law"
  | .ordinary => "Senior Citizens and Disabled Citizens Property Tax Postponement Law"
  | .cooperative => "Senior Citizens Tenant-Stockholder Property Tax Postponement Law"
  | .manufactured => "Senior Citizens Manufactured Home Property Tax Postponement Law"
  | .possessory => "Senior Citizens Possessory Interest Holder Property Tax Postponement Law"

def title (p : Program) := direct (fun q => q == p) name

def helpTitle : Article "CA:20501" := ⟨title .assistance⟩
def deferTitle : Article "CA:20581" := ⟨title .ordinary⟩
def stockTitle : Article "CA:20625" := ⟨title .cooperative⟩
def mobileTitle : Article "CA:20639" := ⟨title .manufactured⟩
def possessionTitle : Article "CA:20640" := ⟨title .possessory⟩

def citedParts (p : Program) : List String := match p with
  | .assistance => ["RTC 20501"]
  | .ordinary => ["RTC 20501","RTC 20581 article 1"]
  | .cooperative => ["RTC 20501","RTC 20581"]
  | .manufactured => ["RTC 20501","RTC 20581","RTC 101","RTC 155","CIV 2931c","COM 9101",
                      "GOV 14735","GOV 16180","HSC 17000"]
  | .possessory => ["RTC 20501","RTC 20581","RTC chs. 1,2","CIV 2924b","CIV 2931c",
                    "GOV 14735","GOV 16180"]

/-- For a particular question, other context or a local override
    displaces the defaults. Printed citations are kept as written. -/
def reference (p : Program) :=
  either (fun q : Program × Bool => p == .assistance || q.1 == p) Prod.snd
    (fun _ => citedParts p) (fun _ => [])

def helpDefs : Article "CA:20502" := ⟨reference .assistance⟩
def deferDefs : Article "CA:20582" := ⟨reference .ordinary⟩
def stockDefs : Article "CA:20626" := ⟨reference .cooperative⟩
def mobileDefs : Article "CA:20639.1" := ⟨reference .manufactured⟩
def possessionDefs : Article "CA:20640.1" := ⟨reference .possessory⟩

def incomeYear (p : Program) (start : Nat) := if deferred p then start-1 else start

inductive OtherCash where
  | publicAssistance | nontaxablePension | socialWithoutMedicare | railroad | unemployment
  | veterans | exemptInterest | deferredCompensation | temporaryWorkersComp | sickLeave
  | excludedMilitary112 | excludedGrant117 | excludedGain121
  deriving DecidableEq, Repr, ToJson, FromJson

/-- Only amounts not already included in CA AGI. Itemized loss
    addbacks undo losses AND disallowed noncash expenses without
    reversing the same deduction twice. -/
structure Income where
  adjusted17072 : Int
  lossesAndNonexpenses : Nat := 0
  additions : List (OtherCash × Nat) := []
  giftsAndLegaciesFromOutsideHousehold : Nat := 0
  lifeInsurance : Nat := 0
  lastIllnessToFiling : Nat := 0
  funeral : Nat := 0
  amtOwed : Bool := false
  alternative : Nat := 0
  regular : Nat := 0
  stateLottery : Nat := 0
  deriving Repr, ToJson, FromJson

def count (p : Program) (x : Income) : Int :=
  let amount := (x.additions.map Prod.snd).sum + (x.giftsAndLegaciesFromOutsideHousehold-30000) +
    (x.lifeInsurance-x.lastIllnessToFiling-min 500000 x.funeral) +
    (if x.amtOwed then x.alternative-x.regular else 0) + (x.stateLottery-60000)
  x.adjusted17072 + amount + (if deferred p then (x.lossesAndNonexpenses:Int) else 0)

theorem different_year (x : Income) (p : Program) (defers : deferred p = true) :
    count p x = count .assistance x + x.lossesAndNonexpenses ∧
    incomeYear p 2025 = 2024 ∧ incomeYear .assistance 2025 = 2025 := by
  unfold count incomeYear; rw [defers]; simp [deferred]

def countedIncome : Article "CA:20503" :=
  ⟨direct (fun z : Program × Nat × Income => z.2.1 > 0)
    (fun z => (incomeYear z.1 z.2.1,count z.1 z.2.2))⟩

structure Resident where
  livesHere : Bool
  principalHere : Bool
  claimantSpouse : Bool
  bonaFideRenter : Bool
  classifiedRenter : Bool
  minor : Bool
  student : Bool
  ownerOfSameResidence : Bool
  incomeWhileIncluded : Income
  deriving Repr, ToJson, FromJson

def householdMember (renter : Bool) (x : Resident) :=
  if renter then x.claimantSpouse || (x.livesHere && !x.classifiedRenter &&
    !x.minor && !x.student && !x.ownerOfSameResidence)
  else x.principalHere && !x.bonaFideRenter && !x.minor && !x.student

structure Household where
  claimant : Income
  nonresidentClaimantOutsideIntervalAllSources : Option Income
  others : List Resident
  deriving Repr, ToJson, FromJson

def income (p : Program) (renter : Bool) (x : Household) :=
  count p x.claimant + (x.nonresidentClaimantOutsideIntervalAllSources.map (count p)).getD 0 +
    ((x.others.filter (householdMember renter)).map (fun r => count p r.incomeWhileIncluded)).sum

def countedHousehold : Article "CA:20504" :=
  ⟨applyAll (fun a : Program × Bool × Household => income a.1 a.2.1 a.2.2)⟩
def people : Article "CA:20506" :=
  ⟨applyAll (fun a : Bool × Resident => householdMember a.1 a.2)⟩

def hospital (medicalTemporaryQualifyingFacility beforePrincipal : Bool) :=
  medicalTemporaryQualifyingFacility && beforePrincipal

def confined : Article "CA:20507" := ⟨direct
  (fun z : Bool × Bool => hospital z.1 z.2) (fun _ => "Occupancy protected during confinement")⟩

structure Person where
  ageDec31 : Nat
  blindOrDisabledAtRelevantEnd : Bool
  blindOrDisabledAtApplication : Bool
  blindOrDisabledFeb10 : Bool
  residentAtTest : Bool
  protectedMedicalAbsenceAtTest : Bool
  ownerOrEquivalentAtTest : Bool
  priorRenterQualifies : Bool
  deriving Repr, ToJson, FromJson

def personal (p : Program) (z : Person) :=
  62 ≤ z.ageDec31 || (if deferred p then z.blindOrDisabledAtApplication || z.blindOrDisabledFeb10
    else z.blindOrDisabledAtRelevantEnd)

def occupant (x : Person) := x.residentAtTest || x.protectedMedicalAbsenceAtTest
def owner (p : Program) (x : Person) := personal p x && occupant x && x.ownerOrEquivalentAtTest
def renterAllowed (x : Person) :=
  !owner .assistance x && x.priorRenterQualifies && personal .assistance x

def applicants : Article "CA:20505" :=
  ⟨applyAll (fun a : Program × Person => (owner a.1 a.2,!deferred a.1 && renterAllowed a.2))⟩

theorem claimant_once (p : Person) :
    owner .assistance p = true → renterAllowed p = false := by simp [renterAllowed]; grind

def ratio (amount portion whole : Nat) :=
  if whole == 0 then 0 else min amount ((amount*portion+whole/2)/whole)

end TaxLaw.Postponement
