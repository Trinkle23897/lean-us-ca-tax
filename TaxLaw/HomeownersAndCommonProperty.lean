import TaxLaw.ConditionsForCounseling
namespace TaxLaw.EntityIncomeLaw
open Lean
open TaxExempt (Residential Assessment)
inductive MemberPayor where
  | condominiumHouseholder | residenceOrLotOwner | tenantStockholder | timeshareOwner
  | otherOwnerOfRealEstate | other
  deriving Repr,FromJson,ToJson,DecidableEq
structure Dues where
    received : Nat
    membershipDuesFeesOrAssessment : Bool
    payor : MemberPayor
    deriving Repr,FromJson,ToJson

/-- §528(c)(1)(B)(ii) is narrower than §528(d)(3)(B).
    Costs and receipts are allocated per return. -/
def countsFor (ca exclusion : Bool) (r : Residential) (x : Dues) : Bool :=
    x.membershipDuesFeesOrAssessment && (if ca then
       x.payor == .residenceOrLotOwner || x.payor == .condominiumHouseholder ||
        x.payor == .tenantStockholder || (r == .timeshare && x.payor == .timeshareOwner)
      else match r with
       | .homes => x.payor == .residenceOrLotOwner || (exclusion && x.payor == .otherOwnerOfRealEstate)
       | .condo => x.payor == .condominiumHouseholder
       | .timeshare => x.payor == .timeshareOwner
       | .cooperativeOnly => false)

inductive AssociationProperty where
   | heldByAssociation | heldInCommon | heldPrivatelyWithin | governmentalForResidents
   | timeshareRecordedRights | memberActivities | other
   deriving Repr,ToJson,FromJson,DecidableEq
structure Project where
   outlay : Nat
   acquisitionConstructionManagementMaintenanceOrCare : Bool
   property : AssociationProperty
   deriving Repr,ToJson,FromJson

def countsExpense (ca : Bool) (r : Residential) (z : Project) : Bool :=
   match z.property with
   | .memberActivities => r == .timeshare
   | .other => false
   | .governmentalForResidents => !ca && z.acquisitionConstructionManagementMaintenanceOrCare
   | .timeshareRecordedRights => r == .timeshare && z.acquisitionConstructionManagementMaintenanceOrCare
   | _ => z.acquisitionConstructionManagementMaintenanceOrCare

structure HOA where
   kind : Residential
   requiredPurposeAndDefinitionForEachReturn : Bool
   noInurementExceptPropertyActivitiesOrDuesRebate : Bool
   receipts : List Dues
   spending : List Project
   authorizedConnectedCostsFederalNetOfDisallowed172AndPartVIII : Nat
   authorizedConnectedCostsCalifornia : Nat
   elected528ForThisYear : Bool
   unusedDuesInTrustAndStateDetermination : Bool
   deriving Repr,ToJson,FromJson

def duesCount (ca exemption : Bool) (q : HOA) :=
   ((q.receipts.filter (countsFor ca exemption q.kind)).map Dues.received).sum
def totalGross (q : HOA) := (q.receipts.map Dues.received).sum
def allowedOutlay (ca : Bool) (q : HOA) :=
    ((q.spending.filter (countsExpense ca q.kind)).map Project.outlay).sum
def spent (q : HOA) := (q.spending.map Project.outlay).sum

def housingScope (ca : Bool) (q : HOA) :=
   q.requiredPurposeAndDefinitionForEachReturn && q.noInurementExceptPropertyActivitiesOrDuesRebate &&
     (if ca then q.unusedDuesInTrustAndStateDetermination
      else q.elected528ForThisYear && q.kind != .cooperativeOnly)
def housingLimits (ca : Bool) (q : HOA) :=
     5*duesCount ca false q≥3*totalGross q && 10*allowedOutlay ca q≥9*spent q

def housingAssessment (ca : Bool) (q : HOA) :=
    let included := totalGross q-duesCount ca true q
    TaxExempt.assessed (if ca then 884 else if q.kind == .timeshare then 3200 else 3000)
       included (if ca then q.authorizedConnectedCostsCalifornia
                   else q.authorizedConnectedCostsFederalNetOfDisallowed172AndPartVIII)
       (!ca || included>100)

def memberAssociation (ca : Bool) (q : HOA) :=
   if housingScope ca q && housingLimits ca q then some (housingAssessment ca q) else none

theorem ratio_and_exempt_income (ca : Bool) (q : HOA) (v : Assessment) :
    memberAssociation ca q=some v ↔ housingScope ca q ∧
       60*totalGross q≤100*duesCount ca false q ∧
       90*spent q≤100*allowedOutlay ca q ∧ v.includedGross=totalGross q-duesCount ca true q ∧
       v.taxable=v.includedGross-100-(if ca then q.authorizedConnectedCostsCalifornia
                 else q.authorizedConnectedCostsFederalNetOfDisallowed172AndPartVIII) ∧
       v.rateBP=(if ca then 884 else if q.kind = .timeshare then 3200 else 3000) ∧
       v.regular=DRD.ratio v.rateBP 10000 v.taxable ∧ (v.incomeReturn ↔ ¬ca ∨ v.includedGross>100) := by
    cases v; simp [memberAssociation,housingLimits,housingAssessment,TaxExempt.assessed,TaxExempt.specific];grind

def bothAssociations (x : HOA) :=
   TaxExempt.bothSpecial (memberAssociation false x) (memberAssociation true x)
theorem both_hoa_amounts (x : HOA) (n : Nat) :
    (bothAssociations x).bothRegular=some n ↔
    ∃ f s,memberAssociation false x=some f ∧ memberAssociation true x=some s ∧
      n=f.regular+s.regular := by
   unfold bothAssociations
   cases memberAssociation false x <;> cases memberAssociation true x <;>
      simp [TaxExempt.bothSpecial];grind

def homeownerBill (q : HOA) : Except String TaxExempt.SpecialTax := do
   if totalGross q==0 || spent q==0 then
     throw "Resolve the percentage tests in an empty year."
   return bothAssociations q

def neighborhood (publicSite : Bool) : HOA :=
   ⟨.homes,true,true,[⟨60000,true,.residenceOrLotOwner⟩,⟨5200,true,.otherOwnerOfRealEstate⟩,
       ⟨34800,false,.other⟩],
    [⟨53900,true,.heldInCommon⟩,⟨6000,false,.other⟩,
       ⟨100,true,if publicSite then .governmentalForResidents else .heldInCommon⟩],
    5900,5900,true,true⟩
end TaxLaw.EntityIncomeLaw
