import TaxLaw.ForgivenGrants
namespace TaxLaw.ExclusionLaw
open Lean
-- State responsibility beyond the exclusion. A report is for
-- program evaluation. Its absence does not make a grant taxable.
inductive Measure
 | communityCollegeCOVIDRelief | postsecondaryPandemicRelief | cleanEnergyCAInvestmentAndConstruction
 deriving Repr,ToJson,DecidableEq
structure ReportFacts where
 qualifies32527a5ChancellorsReport : Bool
 laOfficeToLegislature9795 : Bool
 estimatesExcludedFilersAndDollarsToExtentAvailable : Bool
 ftbToLegislature9795 : Bool
 dataOnCaliforniaUsersOf6417And6418 : Bool
 filed : California.Date
 deriving Repr,ToJson,FromJson
def reportOK (m : Measure) (x : ReportFacts) : Option Bool :=
 if !x.filed.valid then none else some (match m with
 | .communityCollegeCOVIDRelief => x.qualifies32527a5ChancellorsReport
 | .postsecondaryPandemicRelief => x.laOfficeToLegislature9795 &&
    x.estimatesExcludedFilersAndDollarsToExtentAvailable && x.filed.stamp≤20281101
 | .cleanEnergyCAInvestmentAndConstruction => x.ftbToLegislature9795 &&
    x.dataOnCaliforniaUsersOf6417And6418 && x.filed.stamp≤20291101)
def Due (m : Measure) (f : ReportFacts) : Prop := match m with
 | .communityCollegeCOVIDRelief => f.qualifies32527a5ChancellorsReport
 | .postsecondaryPandemicRelief => f.filed.stamp≤20281101 ∧ f.laOfficeToLegislature9795 ∧
     f.estimatesExcludedFilersAndDollarsToExtentAvailable
 | .cleanEnergyCAInvestmentAndConstruction => f.filed.stamp≤20291101 ∧ f.ftbToLegislature9795 ∧
     f.dataOnCaliforniaUsersOf6417And6418
theorem statutory_reports (m : Measure) (f : ReportFacts) (v : Bool) :
 reportOK m f = some v ↔ f.filed.valid ∧ (v=true ↔ Due m f) := by
 cases m <;> simp [reportOK,Due] <;> grind
-- §17131.21(b)(2) monitors the number of students with a
-- discharge and total value. Count each eligible student once.
def indicators (students : List Nat) := (students.length,students.sum)
theorem monitor_both (students : List Nat) (v : Nat × Nat) :
 some (indicators students) = some v ↔ students.length=v.1 ∧ students.sum=v.2 := by
 cases v;simp [indicators]
-- Positive authority or exemption conferred by this section only.
inductive ReliefLaw
 | business | micro | ppp | restaurant
 deriving DecidableEq
structure Procedure where
  listedGrant : Bool
  necessaryAndAppropriate : Bool
  ftbGuidanceUnderProvision : Bool
  deriving Repr,ToJson,FromJson
structure Procedures where
 excludes41 : Bool
 mayAudit : Bool
 mayRegulate : Bool
 guidanceExemptAPA : Bool
 deriving Repr,DecidableEq,ToJson
def official (r : ReliefLaw) (x : Procedure) : Procedures :=
 ⟨(r==.business || r==.micro) && x.listedGrant,r==.business && x.listedGrant,
   r==.business && x.necessaryAndAppropriate,r != .micro && x.ftbGuidanceUnderProvision⟩
theorem permitted_audit (r : ReliefLaw) (x : Procedure) (v : Procedures) :
 some (official r x) = some v ↔
 (v.excludes41=true ↔ x.listedGrant ∧ (r=.business ∨ r=.micro)) ∧
 (v.mayAudit=true ↔ r=.business ∧ x.listedGrant) ∧
 (v.mayRegulate=true ↔ r=.business ∧ x.necessaryAndAppropriate) ∧
 (v.guidanceExemptAPA=true ↔ x.ftbGuidanceUnderProvision ∧ (r=.business ∨ r=.ppp ∨ r=.restaurant)) := by
 cases r <;> cases v <;> simp [official] <;> grind
def reportFiled (year day : Nat) : ReportFacts := ⟨true,true,true,true,true,⟨year,11,day⟩⟩
end TaxLaw.ExclusionLaw
