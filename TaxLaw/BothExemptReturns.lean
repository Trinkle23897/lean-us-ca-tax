import TaxLaw.CaliforniaOrganizationFiling

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
open California (Date)

structure FilingPair where
  usDuty : AnnualDuty
  caDuty : AnnualDuty
  usStanding : Option AnnualStatus
  caStanding : Option AnnualStatus
  usProxyTax : ProxyAssessment
  caAnnualPenalty : Option FilingCharge
  caOriginalDue : Option Date
  deriving Repr, DecidableEq, ToJson

def reportPair (q : ExemptReports) : Option FilingPair := do
  guard (q.compatibleStatusAndReceiptTestsConfirmed && [2025,2026].contains q.year.start.year &&
    q.year.start.valid && q.year.finish.valid && q.year.start.stamp≤q.year.finish.stamp &&
    q.year.finish.year ≤ q.year.start.year+1 && q.dues.notifiedDollars ≤ q.dues.duesDollars &&
    (!q.dues.electedToPayProxy || q.dues.notifiedDollars == 0))
  let x := q.entity
  let due ← annualDue q.year 5
  return ⟨federalDuty x, stateDuty x, federalStanding q, stateStanding q, duesTax x q.dues,
          lateNonprofit q, if mustReport (stateDuty x) then some due else none⟩

def organizationFilingRule (k : String) (q : ExemptReports) : Option (Resolution FilingPair) := do
  guard (k == "US:6033" || k == "23772")
  let pair ← reportPair q
  return .onlyWhen true pair pair

theorem organizationFiling_cases (k : String) (q : ExemptReports) (v : FilingPair) :
    resolve (organizationFilingRule k) q = some v ↔ permits (organizationFilingRule k) q v :=
  prescribed_effect _ _ _

def businessLeague : ExemptEntity :=
  ⟨.exempt501 6,.other23701,false,false,false,false,false,false,.other,.none,false,false,.none,false,false,
    .later 80000 90000 70000,none⟩
def affiliateForReligion (raised : Nat) : ExemptEntity :=
  {businessLeague with
    kind := .exempt501 3
    caKind := .code23701d
    supporting509a3 := true
    supportsReligiousC3 := true
    smallClass := .supervisedByReligiousC3
    receipts := .later 5000 5000 raised}
def filingHistory : ThreeFilings :=
  ⟨.filed,.requiredAndMissed,.requiredAndMissed,⟨2026,5,15⟩,false,false,false⟩

/-- The dues and lobbying figures are Organization B in the IRS
    2025 Schedule C instructions. All other facts are synthetic. -/
def associationExample : ExemptReports :=
  ⟨businessLeague,⟨false,false,0,false,false,false,false,false,false,false,0,false,0,0,[],false,false⟩,
    ⟨⟨2025,1,1⟩,⟨2025,12,31⟩,[]⟩,filingHistory,{filingHistory with twoYearsAgo := .requiredAndMissed},
    ⟨400,600,0,0,0,0,false,false,100,false⟩,⟨some ⟨2026,11,16⟩,⟨2026,11,30⟩,false,none,false,0⟩,true⟩
def supportingExample (raised : Nat) : ExemptReports :=
  {associationExample with
    entity := affiliateForReligion raised
    activities := {associationExample.activities with supportingOrganizationsNamed := 1}
    federalHistory := {filingHistory with current := .filed}
    stateHistory := {filingHistory with current := .filed}
    dues := ⟨0,0,0,0,0,0,false,false,0,false⟩}
def foundationExample : ExemptReports :=
  let foundation := {businessLeague with
    kind := .exempt501 3
    caKind := .code23701d
    foundation509 := true
    foundation23709 := true
    receipts := .later 3000 4000 5000}
  {associationExample with
    entity := foundation
    activities := {associationExample.activities with grantsToOneNeedyPerson := [400,600]}
    caCure := ⟨none,⟨2027,1,20⟩,false,some ⟨2026,7,31⟩,false,2⟩}
def stateRemedyExample : StateExemptRemedies :=
  ⟨affiliateForReligion 5001,associationExample.year,⟨2027,1,1⟩,true,16500,true,true,.domestic,
    true,true,false,true,true,false,true,true,true,true,true,true,some .impermissibleActivity,true,true,false⟩

theorem supporting_thresholds :
    (reportPair (supportingExample 5000)).map (fun x => (x.usDuty,x.caDuty)) =
       some (.postcardOrAnnual,.postcardOrAnnual) ∧
    (reportPair (supportingExample 5001)).map (fun x => (x.usDuty,x.caDuty)) =
       some (.returnRequired,.postcardOrAnnual) := by decide +kernel
theorem organization_b_and_fixed_penalties :
    (reportPair associationExample).map (·.usProxyTax) = some ⟨600,400,200,300,0,6300⟩ ∧
    (reportPair foundationExample).bind (·.caAnnualPenalty) = some ⟨40,25,true⟩ ∧
    (federalStanding associationExample).any (·.secondYearWarning) = true ∧
    (stateStanding associationExample).bind (·.automaticRevocationFrom) = some ⟨2026,5,15⟩ :=
  by decide +kernel

end TaxLaw.IncomeDeductionsLaw
