import TaxLaw.CompanyBusinessTests
import TaxLaw.EmployerPlanConformity
import TaxLaw.CaliforniaOptionLimit

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
def compensationRows (q : CompanyGroupLaw.CompensationPart) : List Finding :=
  let v := CompanyGroupLaw.compensationVersion q
  [instructionIf v.isSome (v.getD "") ++
     instructionIf q.displacedBySpecificRule "Apply the specific state departure.",
   instructionIf (v.isSome && q.partOfSubchapterD != 2) "Parts I and III track the applicable federal year."]

def companyESOPRows (x : CompanyGroupLaw.EmployeeStock) : List Finding :=
  let r := CompanyGroupLaw.stateEmployeeStock x
  [instructionIf (r.any (·.1)) "§404(k) applies from 1995." ++
     reviewIf r.isNone "Verify mutually exclusive C and S classifications.",
   optionalAmount (r.map (·.2.1)) ++
     instructionIf (x.sCorporation && x.year ≥ 1998) "Disallow the §404(a)(9) contribution.",
   optionalAmount (r.map (·.2.2)) ++
     instructionIf (x.year ≥ 1998) "Allow qualifying §404(k)(1) dividends only to C corporations."]

/-- One homogeneous tranche. Earlier options exercised this year span all classes.
    Derive qualifying totals from the tranche to retain the strict limit in cents. -/
structure StateOptionTranche where
  terms : Remuneration.StateOption
  shares : FinancingLaw.EmployeeLot
  inGrantOrder : Bool
  deriving Repr, ToJson, FromJson

def optionSharesHere (x : StateOptionTranche) : Option Nat :=
  let l := x.shares
  let n := FinancingLaw.grantOrder l
  let t := {x.terms with
    cumulativeShares := l.precedingShares + n,
    grantValues := (l.totalGrantValueInCentsSoFar + n*l.nextPriceCentsAtGrant) / 100}
  if !x.inGrantOrder || !t.grant.valid || !t.exercised.valid || !t.lastDay.valid then none
  else some (if Remuneration.qualifies t then n else 0)

def companyOptionRows (co : Bool) (q : StateOptionTranche) : List Finding :=
  let n := optionSharesHere q
  let ok := n.any (· > 0)
  let defer := ok && !q.terms.elected83b
  let a := instructionIf defer "Defer employee inclusion until disposition of the stock or option."
  let b := instructionIf defer "Employer receives no §162 deduction on grant or exercise."
  [countIf n.isSome (q.shares.nextCount - n.getD 0) ++
     instructionIf (n.any (· < q.shares.nextCount)) "Nonqualified remainder." ++
     instructionIf ok "Apply §421(a)(1) through (3) to qualifying shares.",
   instructionIf q.terms.designatedAtGrantEmployeeOfIssuer "Issuer designated the employee grant.",
   countIf n.isSome (n.getD 0) ++ reviewIf n.isNone "Check the dates and all earlier exercised grants.",
   instructionIf q.inGrantOrder "Account for all classes in original grant order."] ++
   (if co then [a ++ b] else [a,b]) ++
   [instructionIf (ok && q.terms.elected83b) "Omit subdivision (d) because of the §83(b) election."]

def oldEmployeeOption (lastCent : Nat) : StateOptionTranche :=
  ⟨⟨true,⟨2001,12,31⟩,⟨2003,1,5⟩,⟨2003,2,4⟩,false,40000,0,0,false⟩,
   ⟨999,9990000,2,lastCent⟩,true⟩

theorem option_cap_last_cent :
    optionSharesHere (oldEmployeeOption 9999) = some 1 ∧
    optionSharesHere (oldEmployeeOption 10000) = some 0 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
