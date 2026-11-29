import TaxLaw.ZoneFacility
import TaxLaw.ResearchCosts
namespace TaxLaw.Elections
open SourceReading Lean

structure FarmAssets where
  unadjusted : Nat
  fairMarket : Nat
  leased : Nat
  deriving Repr, ToJson, FromJson
def largeFarm (x : FarmAssets) := decide (max x.unadjusted x.fairMarket+x.leased > 500000)
structure Worker where
  residesWorksSameActiveZone : Bool
  excluded51RelatedOrOwnerOrFacility : Bool
  employedDaysIncludingSuccessor : Nat
  terminatedDisabledBefore90 : Bool
  recoveredBefore90NotOffered : Bool
  stateFoundTerminatedForMisconduct : Bool
  farmingBusiness : Option FarmAssets
  zoneWagesIncluding51 : Nat
  section51InZone : Nat
  section51All : Nat
  unrelated127Education : Nat
  under19EmployerLocalProgram : Nat
  deriving Repr, ToJson, FromJson
def exception90 (x : Worker) :=
  x.stateFoundTerminatedForMisconduct || (x.terminatedDisabledBefore90 && !x.recoveredBefore90NotOffered)
def zonePay (x : Worker) :=
  x.zoneWagesIncluding51+x.unrelated127Education+x.under19EmployerLocalProgram
def wages2025 (x : Worker) :=
  if x.residesWorksSameActiveZone && !x.excluded51RelatedOrOwnerOrFacility &&
    !x.farmingBusiness.any largeFarm && (x.employedDaysIncludingSuccessor ≥ 90 || exception90 x)
  then min (zonePay x-x.section51InZone) (15000-x.section51All) else 0
def credit8844 (xs : List Worker) := ((xs.map wages2025).sum+2)/5
def adoptWages : Article "US:1397" :=
  ⟨direct (fun _ : Worker => true) zonePay⟩
def employmentZone : Article "US:1396" :=
  ⟨direct (fun p : Bool × List Worker => p.1) (fun p => credit8844 p.2)⟩
theorem coordinated_wages (q : Worker) :
    wages2025 q + min 15000 q.section51All ≤ 15000 := by
  unfold wages2025; split <;> omega
theorem short_employment (q : Worker) (n : q.employedDaysIncludingSuccessor < 90)
    (p : wages2025 q > 0) : exception90 q := by
  unfold wages2025 at p; split at p <;> grind

structure EmployerEZ where
  corporationAfterOtherCreditsWageAddbacks : Corp.Corporation2025
  workers : List Worker
  otherBusinessCreditAllowedFirst : Nat
  uniqueEmployeesAllPayBeforeDesigEnded : Bool
  standaloneBefore280cZoneOnlyAndStateAdjustmentsVerified : Bool
  deriving Repr, ToJson, FromJson
structure EmploymentTax where
  byEmployee : List Nat
  computedCreditAndDeniedDeduction : Nat
  beforeCredits : Corp.Both
  usableZone : Nat
  unusedZone : Nat
  finalFederal : Nat
  combined : Int
  deriving Repr, ToJson
def applyEmployment (p : EmployerEZ) : Except String EmploymentTax := do
  let c := p.corporationAfterOtherCreditsWageAddbacks
  if !p.uniqueEmployeesAllPayBeforeDesigEnded || !p.standaloneBefore280cZoneOnlyAndStateAdjustmentsVerified ||
     p.workers.any (fun w => w.section51InZone > min w.zoneWagesIncluding51 w.section51All) ||
     Corp.applicable c.us.group || Corp.largeReceipts c.us.group ||
     c.us.regularFTC != 0 || c.us.retained.isSome then
    throw "Use individual annual worker totals with full deductible compensation. Exclude large corporations, CAMT, specified credits, allocations and common employers. Verify §51 allocation, actual earlier credit and independent state treatment."
  let earned := credit8844 p.workers
  let t ← Corp.calculate {c with federalAdjustment := c.federalAdjustment+earned}
  let tax := t.federal.netTax
  let prior := p.otherBusinessCreditAllowedFirst
  if prior > Research.corpRoom tax then throw "Earlier allowed credits exceed computed §38 capacity."
  let allowed := min earned (Research.corpRoom tax-prior)
  let u := tax-prior-allowed
  return ⟨p.workers.map wages2025,earned,t,allowed,earned-allowed,u,(u:Int)+t.california.tax⟩
def tempJob (days : Nat) (disabled := false) (paid51 := 0) : EmployerEZ :=
  let w : Worker := ⟨true,false,days,disabled,false,false,none,16000,paid51,paid51,0,0⟩
  let first := (40*paid51)/100
  ⟨{Cases.company with federalAdjustment := first},[w],first,true,true⟩
theorem wage_limits :
    credit8844 (tempJob 89).workers = 0 ∧ credit8844 (tempJob 89 true).workers = 3000 ∧
    credit8844 (tempJob 90 false 6000).workers = 1800 := by decide +kernel
end TaxLaw.Elections
