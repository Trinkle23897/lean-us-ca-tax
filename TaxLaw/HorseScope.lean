import TaxLaw.AircraftRoll
namespace TaxLaw.SpecialAssets
open SourceReading Procedure Merchants Lean
inductive Base where
 | here (county : String) | outOfState
 deriving ToJson,FromJson,Repr,DecidableEq
structure History where
 livingEligibleRegisteredOrRegistrable : Bool
 ageJanuary : Nat
 arabian : Bool
 enteredLastYear : Bool
 enteredYearBefore : Bool
 registeredMareBredToRegisteredMale : Bool
 registeredMaleDifferentMares : Nat
 bornToRacehorseMare : Bool
 petExempt : Bool
 januaryQuarters : Option Base
 ownerResidence : Base
 deriving ToJson,FromJson,Repr
def domicile (h : History) := h.januaryQuarters.getD h.ownerResidence
def recent (h : History) :=
 h.enteredLastYear || h.enteredYearBefore || h.registeredMareBredToRegisteredMale ||
   h.registeredMaleDifferentMares>=3
/-- "Neither" per 18 CCR 1046, with the one-year extension for Arabians. -/
def racehorse (h : History) :=
 h.livingEligibleRegisteredOrRegistrable && (h.ageJanuary ≤ (if h.arabian then 4 else 3) || recent h)
def foal (h : History) := h.ageJanuary==0 && h.bornToRacehorseMare
inductive TaxSystem where
 | inLieu | exemptBoth | otherExemptionsOrAdValorem | notDomiciled
 deriving ToJson,DecidableEq,Repr
def system (h : History) : TaxSystem :=
 if foal h || h.petExempt then .exemptBoth
 else if !racehorse h then .otherExemptionsOrAdValorem
 else if domicile h == .outOfState then .notDomiciled else .inLieu
theorem recent_suffices (h : History)
 (ok : h.livingEligibleRegisteredOrRegistrable=true) (act : recent h=true) :
 racehorse h=true := by simp [racehorse,ok,act]
theorem old_idle_excluded (h : History) (old : h.ageJanuary>4) (idle : recent h=false) :
 racehorse h=false := by unfold racehorse; split <;> grind
theorem fourth_year (h : History) (ok : h.livingEligibleRegisteredOrRegistrable=true)
 (idle : recent h=false) (four : h.ageJanuary=4) :
 racehorse h=h.arabian := by
 cases e : h.arabian <;> simp [racehorse,ok,idle,four,e]
def producing (mare : Bool) (days : Nat) := mare && days≥3
def winning (purseContribution recognizedInvitation : Bool) :=
 purseContribution || recognizedInvitation
def youngStakes (age : Nat) (damQualifies : Bool) := age≥1 && age≤3 && damQualifies
def peak (fees : List Nat) := fees.foldl max 0
def uniformHorse : Article "CA:5701" :=
  ⟨onFacts (fun arabian : Bool => if arabian then 4 else 3)⟩
def entry : Article "CA:5703" :=
  ⟨onFacts racehorse⟩
def person : Article "CA:5704" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (ownerAgent,claimsPossessesControls,requested) := q
    (ownerAgent,!ownerAgent && claimsPossessesControls && requested))⟩
def ownerYear : Article "CA:5705" :=
  ⟨onFacts (fun h : History => system h == TaxSystem.inLieu)⟩
def yearDays : Article "CA:5706" :=
  ⟨onFacts (fun year : Nat => (California.Date.mk year 1 1,California.Date.mk year 12 31))⟩
def priorYear : Article "CA:5707" :=
  ⟨onFacts (fun y : Nat => y-1)⟩
def male : Article "CA:5710" :=
  ⟨onFacts (fun distinctMaresTwoYears : Nat => decide (distinctMaresTwoYears≥3))⟩
def brood : Article "CA:5711" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (mare,priorDays) := q
    producing mare priorDays)⟩
def noFoal : Article "CA:5712" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (mare,days) := q
    mare && !producing mare days)⟩
def stakesWinner : Article "CA:5713" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (broodWon,ownersPaid,recognizedInvitation) := q
    broodWon && winning ownersPaid recognizedInvitation)⟩
def stakesProducer : Article "CA:5714" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (offspringWon,ownersPaid,recognizedInvitation) := q
    offspringWon && winning ownersPaid recognizedInvitation)⟩
def stakesYoung : Article "CA:5715" :=
  ⟨onFacts (fun q : Nat × Bool × Bool =>
    let (age,winner,producer) := q
    youngStakes age (winner || producer))⟩
def youngYear : Article "CA:5716" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (born,year) := q
    born+1==year)⟩
def currentFoal : Article "CA:5716.5" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (born,year) := q
    born==year)⟩
def active : Article "CA:5717" :=
  ⟨onFacts (fun h : History => racehorse h && h.enteredLastYear)⟩
def inactive : Article "CA:5718" :=
  ⟨onFacts (fun h : History => racehorse h && h.ageJanuary>3 && !h.enteredLastYear)⟩
def threeDays : Article "CA:5719" :=
  ⟨onFacts (fun days : Nat => decide (days≥3))⟩
def fee : Article "CA:5720" :=
  ⟨onFacts (fun chargeForService : Nat => chargeForService)⟩
def highest : Article "CA:5720.5" :=
  ⟨onFacts peak⟩
def base : Article "CA:5720.6" :=
  ⟨onFacts domicile⟩
def instead : Article "CA:5721" :=
  ⟨onFacts (fun q : Nat × History =>
    let (year,h) := q
    if year≥1973 then some (system h) else none)⟩
def thisYear : Article "CA:5741" :=
  ⟨onFacts foal⟩
end TaxLaw.SpecialAssets
