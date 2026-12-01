import TaxLaw.ReviewProcedureCommon
import TaxLaw.LapseOfStateTaxDebt

namespace TaxLaw.ReviewProcedure
open Lean CodeConstructionLaw StateProcedureLaw
open California (Date)

inductive WarrantKind where
  | franchise | sales | motorFuel | fee | energy | emergency | threeYears
  deriving DecidableEq

def warrantLaw : WarrantKind → WarrantTerms
  | .franchise => ⟨.franchiseBoard,0,0,none,true,true⟩
  | .sales => ⟨.board,3,10,some "6738",true,true⟩
  | .motorFuel => ⟨.controller,3,10,none,true,false⟩
  | .fee => ⟨.department,3,10,none,true,true⟩
  | .energy => ⟨.board,5,0,none,false,false⟩
  | .emergency => ⟨.department,5,0,none,false,false⟩
  | .threeYears => ⟨.board,3,3,none,true,false⟩

structure WarrantEvidence where
  warrant : TaxWarrant
  -- Same liability and issue date, for FTB's own income tax claims.
  ftbAccount : Option IncomeCollectionStatus
  deriving Repr, ToJson, FromJson

def warrantPeriod (k : WarrantKind) (x : WarrantEvidence) : Option Bool := do
  if k != .franchise then return warrantClock (warrantLaw k) x.warrant
  let account ← x.ftbAccount
  guard (account.today == x.warrant.issueDate && ownTaxLiability account.target)
  let expiry ← ordinaryDebtExpiry account
  guard (expiry != .awaitsInformation)
  return !collectionLimitLapsed account && !personalStayToday account

def lawfulExecution (k : WarrantKind) (x : WarrantEvidence) :=
  let t := warrantLaw k
  x.warrant.issued && canIssueWarrant t x.warrant && allowedOfficer t.mayDirectToPatrol x.warrant.directedTo &&
    warrantPeriod k x == some true

def execution (k : WarrantKind) (x : WarrantEvidence) : Findings :=
  let w := x.warrant
  let t := warrantLaw k
  let authorized := w.principalAgency == t.authority && w.personallyOrThroughAuthorizedRepresentative
  let period := warrantPeriod k x
  let proceed := lawfulExecution k x
  let five := proceed && k == .sales
  let last := levyByDay w
  [showIf true (.finding ("Issued by " ++ agencyName t.authority ++ " or authorized representative") authorized),
   showIf true (.finding "Authorized officer" (allowedOfficer t.mayDirectToPatrol w.directedTo)),
   showIf (k != .franchise) (.units "years from delinquency" t.yearsFromDefault),
   showIf (t.yearsFromLastRecord > 0) (.units "years from last qualifying record" t.yearsFromLastRecord),
   showIf (k == .franchise) (.reference "RTC §§19231 and 19255"),
   showIf (k == .motorFuel) (.reference "RTC §7881"),
   showIf (authorized && period.isNone) (.missing "FTB's own liability on the issue date, related assessments, stays and judgments under §19255."),
   showIf period.isSome (.finding "Collection period open" (period == some true)),
   showIf (w.issued && (!canIssueWarrant t w || !allowedOfficer t.mayDirectToPatrol w.directedTo || period == some false))
     (.barred "Execution under this warrant provision"),
   showIf proceed (.duty "Use the levy and sale procedures for a writ of execution."),
   showIf (five && last.isNone) (.missing "Receipt date on or after issue, with the applicable holiday calendar."),
   showIf (five && last.isSome) (.date (last.getD w.issueDate)),
   showIf (five && last.isSome && w.levied.isNone) (.duty "Levy by the fifth working day following receipt."),
   showIf (five && last.isSome && w.levied.isSome) (.finding "Levy timely" (executedTimely w))]

def supportedWarrant (k : WarrantKind) : WarrantEvidence :=
  let w := {archivedWarrant with
    principalAgency := (warrantLaw k).authority
    defaultBegan := some ⟨2025,4,16⟩, lastLienNotice7171 := none,
    delivered := some ⟨2025,7,1⟩, levied := some ⟨2025,7,9⟩, holidays := [⟨2025,7,4⟩] }
  let debt := {stayedProperty with stay362 := false, unpaidAtAttachment := ⟨400000,0,0⟩,
                                   additionalFTBCents := 0, costsCents := 0 }
  let account : IncomeCollectionStatus := ⟨w.issueDate,⟨.own,debt,some 2024,false⟩,[],false,[],[],0,0⟩
  ⟨w,if k == .franchise then some account else none⟩

def warrantRule (k : WarrantKind) := ReviewEvidence.rule (execution k) (supportedWarrant k)

set_option maxRecDepth 15000 in
theorem agency_and_collection_clock (k : WarrantKind) :
    lawfulExecution k ⟨archivedWarrant,none⟩ = (k == .sales) ∧
    lawfulExecution k (supportedWarrant k) = true := by cases k <;> decide +kernel

set_option maxRecDepth 15000 in
theorem fifth_working_day :
    let w := (supportedWarrant .sales).warrant
    levyByDay archivedWarrant = none ∧ levyByDay w = some ⟨2025,7,9⟩ ∧
    executedTimely w = true ∧ executedTimely {w with levied := some ⟨2025,7,10⟩} = false :=
  by decide +kernel
end TaxLaw.ReviewProcedure
