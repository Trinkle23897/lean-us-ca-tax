import TaxLaw.DistributionOfResearchCredits
import TaxLaw.BusinessJointBooks

namespace TaxLaw.BusinessCreditsLaw
open Lean
open ReturnsAndCollectionLaw (resolve permits prescribed_effect Resolution)

/-- Standalone, calendar C corporation with all business income sourced
    here. US and CA cost pools and elections are determined separately.
    CA takes current research expenses including foreign costs. No CA
    credit competition, §59(e), retroactive deduction of the same lots,
    CAMT, §383 limitations or changes of accounting method outstanding.
    Profit and adjustments precede all deductions computed here. -/
structure LaboratoryReturn where
  firm : Corp.Corporation2025
  currentUS : StudyYear
  currentCA : StudyYear
  domestic : ResearchOutlay
  foreignSpending : Nat
  domesticBasis2022to2024 : Nat
  remainingElection : Research.Recovery
  privatelyHeld : Bool
  threeYearAverageFor38 : Nat
  electionsAndStateExpensesVerified : Bool
  otherFederal : CreditSchedule := ⟨[],[],[],true⟩
  payroll : Option ResearchPayrollChoice := none
  deriving Repr, ToJson, FromJson

def researchCompanyReady (q : LaboratoryReturn) :=
  let f := q.firm
  let c := f.state
  let here := match c.apportionment with | .allHere => true | _ => false
  q.electionsAndStateExpensesVerified && here && q.domestic.spendingYear == 2025 &&
    q.domestic.deductionYear == 2025 && q.domestic.location != .foreign &&
    q.currentUS.groupAllocation.isNone && q.currentCA.groupAllocation.isNone &&
    q.currentUS.basic.firm == .regularCorporation && q.currentCA.basic.firm == .regularCorporation &&
    !c.bankOrFinancial && c.solicitation.isNone && c.priorMinimumCredit == 0 &&
    c.businessAboveTMT == 0 && c.businessBelowTMT == 0 && c.lowIncomeHousingCredit == 0 &&
    c.unusedSpecialCreditAgainstAMT == 0 && f.us.retained.isNone && !Corp.applicable f.us.group &&
    f.us.erosion.benefits == 0 &&
    q.otherFederal.otherClaims.all (fun k => k.origin ≤ 2025 && !(k.origin == 2025 && k.component == .c41))

def claimForLab (q : LaboratoryReturn) (earned : Nat) :=
  let c := {currentLot .c41 earned with
    researchEntity := if q.privatelyHeld then .privateCorporation else .other
    averageGross := q.threeYearAverageFor38}
  {q.otherFederal with otherClaims := c::q.otherFederal.otherClaims}

structure ResearchFiling where
  usCredit : StudyAssessment
  caCredit : StudyAssessment
  researchDeductedUS : Nat
  researchDeductedCA : Nat
  remainingDomesticBasis : Nat
  remainingForeignBasis : Nat
  payrollCredit : Nat
  otherUnusedCA : Nat
  result : JointCreditResult
  deriving Repr, DecidableEq, ToJson

/-- Form 6765 line 35 recomputes Form 3800 without the payroll
    election. No post-2025 vintage is included in the worksheet.
    Apply carrybacks only after the payroll amount is set. -/
def laboratoryPayroll (q : LaboratoryReturn) (afterCosts : Corp.Corporation2025)
    (amount : Nat) : Option Nat := do
  if q.payroll.isNone then return 0
  let schedule := {claimForLab q amount with pastRooms := []}
  let (_,ledger) ← corporationWithGBC afterCosts .standard schedule
  let remaining := basketTotal ledger.claimed - basketTotal ledger.used
  useForWages .corporation q.currentUS q.payroll amount remaining

def fileLaboratory (q : LaboratoryReturn) : Option ResearchFiling := do
  guard (researchCompanyReady q)
  if let .existing n := q.remainingElection then guard (n ≤ q.domesticBasis2022to2024)
  let u ← annualLabCredit false q.currentUS
  let s ← annualLabCredit true q.currentCA
  let domestic := q.domestic.amount
  guard (u.expense41 + u.basicExcess + u.energy ≤ domestic && s.expense41 + s.basicExcess ≤ domestic)
  let home ← researchRecovery {q.domestic with amount := domestic-u.afterCoordination.reducesExpense}
  let abroad := Research.recognized q.foreignSpending 180 6
  let old := Research.recovery q.domesticBasis2022to2024 q.remainingElection
  let us := home.thisYear + abroad + old
  let ca := domestic - s.afterCoordination.reducesExpense + q.foreignSpending
  let x := q.firm
  let c := {x.state with businessBelowTMT := s.afterCoordination.earned}
  let income := Interest.deductCompany {x with state := c} us ca
  let earned := u.afterCoordination.earned
  let paid ← laboratoryPayroll q income earned
  let (r,b) ← corporationWithGBC income .standard (claimForLab q (earned-paid))
  let value := companyAccounts r b
  return ⟨u,s,us,ca,home.remaining+(q.domesticBasis2022to2024-old),q.foreignSpending-abroad,
    paid,s.afterCoordination.earned-r.california.credits.toNat,value⟩

def laboratoryRule (k : String) (q : LaboratoryReturn) : Option (Resolution ResearchFiling) := do
  guard (["US:174","US:174A","US:41","US:280C"].contains k)
  let a ← fileLaboratory q
  return .onlyWhen true a a

theorem laboratory_exact (k : String) (q : LaboratoryReturn) (v : ResearchFiling) :
    resolve (laboratoryRule k) q = some v ↔ permits (laboratoryRule k) q v :=
  prescribed_effect _ _ _

def researchLabReturn (reduced : Bool) : LaboratoryReturn :=
  let old := Research.lab false reduced
  let year := {researchAccount false reduced with items := [softwareStudy .california 60000]}
  let ca := {old.company.state with activities := {Cases.regularCA with payroll := ⟨90000,90000⟩}}
  {firm := {old.company with state := ca},currentUS := year,currentCA := year,
   domestic := {softwareOutlay .california with amount := old.domesticResearch},
   foreignSpending := old.foreignResearch,domesticBasis2022to2024 := old.priorDomesticFederalBasis,
   remainingElection := old.priorElection,privatelyHeld := true,threeYearAverageFor38 := 280000,
   electionsAndStateExpensesVerified := true}

def payrollLabReturn (requested : Nat) : LaboratoryReturn :=
  let q := researchLabReturn false
  let company := {q.firm with
    operatingProfit := 90000,
    us := {q.firm.us with group := ⟨2021,List.replicate 4 ⟨12,100000,100000,280000⟩,false,none⟩}}
  {q with
    firm := company,payroll := some {startupPayroll requested with aggregated448Receipts := 280000},
    otherFederal := ⟨[],[],[⟨2024,⟨100,100,100⟩⟩],true⟩}

def priorLabResult (cut : Bool) :=
  let x := Research.lab false cut
  (Research.calculate {x with company := (researchLabReturn cut).firm}).toOption.map (fun v =>
    (v.federal.deductedNow,v.california.deductedNow,v.company.netTax))

def currentLabResult (cut : Bool) :=
  (fileLaboratory (researchLabReturn cut)).map (fun v =>
    (v.researchDeductedUS,v.researchDeductedCA,v.result.combinedNetTax))

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000

theorem laboratory_matches_initial_return (cut : Bool) :
    (currentLabResult cut).isSome ∧ currentLabResult cut = priorLabResult cut := by
  cases cut <;> decide +kernel

def labCarryAfterPayroll (requested : Nat) : Option (Nat × Nat × Nat × List (Nat × Option Nat)) :=
  (fileLaboratory (payrollLabReturn requested)).map (fun v =>
    (v.payrollCredit,v.researchDeductedUS,basketTotal v.result.business.used,
      v.result.business.accounts.map (fun t => (totalAbsorbed t.usedInPast,t.forward2026))))

theorem recalculate_after_payroll :
    labCarryAfterPayroll 6000 = some (5908,84000,1092,[(0,some 0)]) ∧
    labCarryAfterPayroll 5000 = some (5000,84000,1092,[(100,some 808)]) := by
  constructor <;> decide +kernel

end TaxLaw.BusinessCreditsLaw
