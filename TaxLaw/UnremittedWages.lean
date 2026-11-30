import TaxLaw.FranchiseRightsAdministration
import TaxLaw.TrustRestraint
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
open California.Statute (plusDays)

-- One determination for one employer under a specific withholding order.
-- Separate a revised assessment into its own account.
structure WageLevy where
  taken : Date
  withheldCents : Nat
  remittances : List (Date × Nat)
  deriving Repr, ToJson, FromJson
def unremittedWagesAt (q : WageLevy) (today : Date) :=
  if q.taken.stamp > today.stamp then 0 else
    q.withheldCents - ((q.remittances.filter (fun p => p.1.stamp ≤ today.stamp)).map Prod.snd).sum
structure WageDetermination where
  asOf : Date
  personLiableUnderPart : Bool
  orderSection : String
  personFurnishedPayrollOrOtherEvidence : Bool
  withholdings : List WageLevy
  determined : Date
  mailedToLastKnownEmployerAddress : Bool
  noticeDated : Option Date
  assessed : Option Date
  finalDuePayable : Option Date
  creditAppliedToPerson : Option Date
  revisedOrWithdrawn : Option Date
  personNotifiedOfChange : Option Date
  deriving Repr, ToJson, FromJson
def validWageEvents (x : WageDetermination) :=
  x.asOf.valid && x.determined.valid && x.determined.stamp ≤ x.asOf.stamp &&
  x.withholdings.all (fun q => q.taken.valid && q.taken.stamp ≤ x.determined.stamp &&
    (q.remittances.map Prod.snd).sum ≤ q.withheldCents &&
    q.remittances.all (fun r => r.1.valid && q.taken.stamp ≤ r.1.stamp)) &&
  [x.noticeDated,x.assessed,x.finalDuePayable,x.creditAppliedToPerson,x.revisedOrWithdrawn,
   x.personNotifiedOfChange].all (fun d => d.all (fun day => day.valid && x.determined.stamp ≤ day.stamp))
def wageBalance (x : WageDetermination) (date : Date) :=
  (x.withholdings.map (unremittedWagesAt · date)).sum
def employerDocket (order : String) (x : WageDetermination) :=
  x.personLiableUnderPart && x.orderSection == order && x.personFurnishedPayrollOrOtherEvidence &&
    x.determined.year ≥ 2001 && validWageEvents x && wageBalance x x.determined > 0
def remittanceDeadline (x : WageDetermination) : Option Date :=
  if x.mailedToLastKnownEmployerAddress then x.noticeDated.map (plusDays 15) else none
def dateReached (today : Date) (atDay : Option Date) :=
  atDay.any (fun d => d.valid && d.stamp ≤ today.stamp)
def failedWageCure (x : WageDetermination) :=
  (remittanceDeadline x).any (fun due => due.stamp < x.asOf.stamp && wageBalance x due > 0)
def wageLiabilityDate (x : WageDetermination) :=
  (x.assessed.filter (fun d => d.stamp ≤ x.asOf.stamp)).getD x.asOf
def originalWageDate (x : WageDetermination) :=
  let day := wageLiabilityDate x
  let active := x.withholdings.filter (fun q => unremittedWagesAt q day > 0)
  active.foldl (fun first q => if q.taken.stamp < first.stamp then q.taken else first) day
def wageLimit (x : WageDetermination) := Procedure.months (originalWageDate x) 84
def timelyWageAssessment (x : WageDetermination) :=
  let date := wageLiabilityDate x
  (remittanceDeadline x).any (fun due => due.stamp < date.stamp) &&
    wageBalance x date > 0 && date.stamp < (wageLimit x).stamp &&
    !dateReached date x.revisedOrWithdrawn
def employerFinal (x : WageDetermination) :=
  timelyWageAssessment x && dateReached x.asOf x.assessed &&
    dateReached x.asOf x.finalDuePayable &&
    x.finalDuePayable.any (fun d => (wageLiabilityDate x).stamp ≤ d.stamp &&
      !dateReached d x.revisedOrWithdrawn)
def creditedWageDate (x : WageDetermination) : Option Date := do
  guard (employerFinal x)
  let d ← x.creditAppliedToPerson
  guard (d.stamp ≤ x.asOf.stamp && dateReached d x.finalDuePayable && !dateReached d x.revisedOrWithdrawn)
  return d
def notifiedWageChange (x : WageDetermination) :=
  x.personNotifiedOfChange.filter (fun d => d.stamp ≤ x.asOf.stamp && dateReached d x.revisedOrWithdrawn)
def employeeStayEnds (x : WageDetermination) : Option Date :=
  let changed := notifiedWageChange x
  match creditedWageDate x with
  | none => changed
  | some d => some (Procedure.earlier d changed)
def employeeCollectionStay (order : String) (x : WageDetermination) :=
  if employerDocket order x && (employeeStayEnds x).isNone then wageBalance x x.determined else 0
def missedRemittanceRows (src order : String) (x : WageDetermination) : Plan Effect :=
  let live := employerDocket order x
  let changed := dateReached x.asOf x.revisedOrWithdrawn
  let credit := live && (creditedWageDate x).isSome
  let final := live && employerFinal x && (!changed || credit)
  let failed := live && failedWageCure x
  let eligible := failed && !changed && timelyWageAssessment x
  let basis := wageBalance x (wageLiabilityDate x)
  let response := remittanceDeadline x
  let stop := employeeStayEnds x
  let held := employeeCollectionStay order x
  ⟨src,[
    [clause (!validWageEvents x) False (.review "Verify dated evidence, withholdings and all payments for this determination."),
     clause live False (.instruction "Employer responsibility supersedes the ordinary civil withholding rules. Use payroll or other substantiating evidence furnished by the liable person."),
     clause live False (.cents (wageBalance x x.determined))],
    [clause live False (.instruction "Mail notice of liability upon failure to remit to the employer's last known address."),
     clause (live && response.isSome) False (.deadline (response.getD x.asOf))],
    [clause eligible False (.instruction "Assess, collect and pay as a deficiency. Accrue interest from the first withholding of the aggregate unremitted amount."),
     clause eligible False (.cents basis),
     clause (failed && basis > 0) False (.instruction "Assessment must precede the seven-year anniversary shown here."),
     clause (failed && basis > 0) False (.deadline (wageLimit x)),
     clause eligible False (.deadline (originalWageDate x)),
     clause (live && dateReached x.asOf x.assessed && !timelyWageAssessment x) False
       (.review "Check the assessment against notice, remittances and the exclusive seven-year boundary.")],
    [clause final False (.instruction "Immediately credit the person's account for the final amount, effective on the first withholding date."),
     clause final False (.cents basis),clause final False (.deadline (originalWageDate x))],
    directRow (held > 0) "Stay collection against the person.",
    [clause (held > 0) False (.cents held)],
    [clause (live && stop.isSome) False (.deadline (stop.getD x.asOf)),
     clause (live && changed && (notifiedWageChange x).isNone && !credit) False
       (.instruction "Notify the person of withdrawal or revision to end this stay.")],
    directRow credit "This credited, final and payable amount is recoverable from the employer only by this remedy.",
    directRow live "Apply to determinations made on or after January 1, 2001."]⟩
def wageDefaultExample (order : String) : WageDetermination :=
  ⟨⟨2025,4,8⟩,true,order,true,
    [⟨⟨2025,1,6⟩,40000,[]⟩,⟨⟨2025,1,20⟩,20000,[(⟨2025,2,13⟩,10000)]⟩],
    ⟨2025,2,1⟩,true,some ⟨2025,2,3⟩,some ⟨2025,2,21⟩,some ⟨2025,3,24⟩,none,none,none⟩
theorem collection_stay_until_posting_or_notice :
    let x := wageDefaultExample "6703"
    employerFinal x ∧ wageBalance x (wageLiabilityDate x) = 50000 ∧
    employeeCollectionStay "6703" x = 60000 ∧
    employeeCollectionStay "6703" {x with creditAppliedToPerson := some ⟨2025,3,24⟩} = 0 ∧
    employeeCollectionStay "6703" {x with revisedOrWithdrawn := some ⟨2025,3,22⟩} = 60000 ∧
    employeeCollectionStay "6703" {x with
      revisedOrWithdrawn := some ⟨2025,3,22⟩, personNotifiedOfChange := some ⟨2025,3,23⟩} = 0 :=
  by decide +kernel
theorem employer_seven_years_exclusive :
    let x := wageDefaultExample "50136"
    !failedWageCure {x with asOf := ⟨2025,2,18⟩} ∧
    failedWageCure {x with asOf := ⟨2025,2,19⟩} ∧
    !timelyWageAssessment {x with assessed := none, asOf := ⟨2032,1,6⟩} ∧
    timelyWageAssessment {x with assessed := none, asOf := ⟨2032,1,5⟩} := by decide +kernel
end TaxLaw.StateProcedureLaw
