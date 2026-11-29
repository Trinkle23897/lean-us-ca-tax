import TaxLaw.Affiliated
namespace TaxLaw.Elections
open Lean SourceReading

structure Member where
  usBeforeStateTax : Int
  hereSeparately : Int
  assignedCAWhenUnitary : Int
  stateDeduction : Corp.StateDeduction
  dualResidentOrSeparateUnit : Bool
  foreignUseExceptionEstablished : Bool
  deriving Repr, ToJson, FromJson
def noCross (m : Member) := m.dualResidentOrSeparateUnit && !m.foreignUseExceptionEstablished
def toGroup (m : Member) (income : Int) :=
  if noCross m then max 0 income else income
def dualNetLoss : Article "US:1503" :=
  ⟨checked (fun x : Member × Int => x.1.dualResidentOrSeparateUnit && x.2 < 0)
    (fun x => x.1.foreignUseExceptionEstablished) (fun _ => (0:Int))
    (fun x => x.2) (fun x => toGroup x.1 x.2) (by
      rintro ⟨m,n⟩ h; simp [toGroup,noCross] at *; grind)⟩
theorem domestic_offset_blocked (m : Member) (x : Int) (b : noCross m) :
    0 ≤ toGroup m x := by simp only [toGroup,b,↓reduceIte]; omega

-- E&P allocation under §1552(a)(1) and Reg. §1.1552-1(a)(1)(ii).
-- Round parent dollars and assign the residual to the subsidiary.
def splitTotal (total a b : Nat) :=
  let left := min total (Markets.scaled total a (a+b))
  (left,total-left)
def taxAllocation : Article "US:1552" :=
  ⟨direct (fun x : Nat × Int × Int => x.1 == 0 || x.2.1 > 0 || x.2.2 > 0)
    (fun x => splitTotal x.1 x.2.1.toNat x.2.2.toNat)⟩
theorem assigned (t a b : Nat) : (splitTotal t a b).1+(splitTotal t a b).2 = t := by
  simp only [splitTotal]; omega

structure Businesses where
  ownership : Group
  controlOfBoardAfterCaliforniaAttribution : Bool
  unitaryAndCombinationRequiredOrValidlyElected : Bool
  parent : Member
  daughter : Member
  onePersonalService : Bool
  regularDomesticNoOtherDifferencesAndAdjustedSharesVerified : Bool
  deriving Repr, ToJson, FromJson
def combinedState (p : Businesses) :=
  Multistate.includedGroup ⟨2025,2,p.controlOfBoardAfterCaliforniaAttribution,false,false,false,false,
    p.unitaryAndCombinationRequiredOrValidlyElected,false,false⟩
structure MemberTax where
  stateBase : Int
  stateTax : Int
  regularBase : Int
  poolable : Int
  taxIfSeparate : Nat
  deriving DecidableEq, Repr, ToJson
def memberTaxes (combined : Bool) (q : Member) : MemberTax :=
  let cb := if combined then q.assignedCAWhenUnitary else q.hereSeparately
  let ct := (Corp.assessed (Corp.parameters Cases.company.state .franchise cb) false).tax
  let fb := q.usBeforeStateTax-Corp.deduct q.stateDeduction ct
  ⟨cb,ct,fb,toGroup q fb,(California.Equity.federal1120 fb.toNat).toNat⟩
structure Consolidation where
  groupFor1561 : Bool
  commonLimitIfControlled : Option Nat
  ownershipFor1504 : Bool
  filedTogether : Bool
  stateCombined : Bool
  reports : MemberTax × MemberTax
  federalAllocated : Nat × Nat
  combinedFederal : Nat
  combinedCalifornia : Int
  both : Int
  deriving DecidableEq, Repr, ToJson
def filingPair (p : Businesses) : Except String Consolidation := do
  let a := p.ownership
  if !p.regularDomesticNoOtherDifferencesAndAdjustedSharesVerified ||
      !a.allIncludible || !a.others.isEmpty || !a.firstDirectLink.votes.valid ||
      !a.firstDirectLink.value.valid || !a.everyMemberConsentsIncludingFormer then
    throw "Require exactly two full-year ordinary domestic C members eligible where indicated. Certify §1504 and §1563 attribution, verified state allocations, whole dual losses, deductible state amounts and no intercompany items, prior consolidation requirement, carryovers, other allocation, tax or credits."
  let group := filesGroup a
  let state := combinedState p
  let participated := controlledShares a.firstDirectLink
  let x := memberTaxes state p.parent
  let y := memberTaxes state p.daughter
  let pool := (California.Equity.federal1120 (x.poolable+y.poolable).toNat).toNat
  let split := if group then splitTotal pool x.regularBase.toNat y.regularBase.toNat
      else (x.taxIfSeparate,y.taxIfSeparate)
  let u := split.1+split.2
  let c := x.stateTax+y.stateTax
  return ⟨participated,if participated then some (oneGroupLimit p.onePersonalService) else none,
    affiliated a,group,state,(x,y),split,u,c,c+u⟩
def twoFirms (value : Nat) (dualResident := false) (unit := true) : Businesses :=
  ⟨⟨⟨⟨80,100⟩,⟨value,100⟩⟩,[],true,none,false,true,true⟩,true,unit,
    ⟨200000,200000,90000,.currentLiabilityDeductible,false,false⟩,
    ⟨-80000,-80000,30000,.currentLiabilityDeductible,dualResident,false⟩,false,true⟩
end TaxLaw.Elections
