import TaxLaw.StatusAtClosingDate
import TaxLaw.MoreChecks
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.CodeConstructionLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
/-- Two cohabiting full-year CA residents whose registered domestic partnership
    exists at year-end. Neither is married. Individual wage ownership, e.g.
    wages earned before registration, is determined before the split. -/
structure PartnerWages where
  stateJoint : Bool
  cohabitingResidentsWagesOnly : Bool
  first : Community.Employee
  second : Community.Employee
  deriving Repr, ToJson, FromJson

def partnerPair (p : PartnerWages) : Community.Pair :=
  ⟨(if p.stateJoint then .registeredJointCA else .registeredSeparateCA),
     p.cohabitingResidentsWagesOnly,p.first,p.second⟩

def partnerFiling (p : PartnerWages) : CloseOfYear :=
  let q := regularFile true
  let c := Community.assigned p.first.communityWage p.second.communityWage false
  {q with
    status := {q.status with stateProposedJoint:=p.stateJoint, stateProposedSeparate:= !p.stateJoint},
    firstIncome:=Int.ofNat (p.first.separateWage+c.1),
    secondIncome:=Int.ofNat (p.second.separateWage+c.2)}

theorem partnership_agrees (p : PartnerWages) :
    let s := partnerFiling p
    choicePermitted s.status = true ∧ jointMade false s = false ∧
    jointMade true s = p.stateJoint ∧
    Community.federalStatus (partnerPair p).relationship = .single ∧
    (Community.stateStatus (partnerPair p).relationship = .mfj ↔ jointMade true s = true) := by
  cases p with
  | mk joint paid one two =>
    cases joint
    · exact ⟨rfl,rfl,rfl,rfl,by change TaxCode.Individual.Filing.mfs = .mfj ↔ false=true; decide⟩
    · exact ⟨rfl,rfl,rfl,rfl,Iff.intro (fun _ => rfl) (fun _ => rfl)⟩

theorem both_owners_kept (p : PartnerWages)
    (h : (p.first.communityWage+p.second.communityWage)%2 = 0) :
    (partnerFiling p).firstIncome + (partnerFiling p).secondIncome =
      Int.ofNat (p.first.separateWage+p.first.communityWage+p.second.separateWage+p.second.communityWage) := by
  have total := (Community.split_balanced _ _ false h).1
  simp only [partnerFiling,Int.ofNat_eq_natCast] at *
  omega

structure PartnershipBill where
  bothUSSingle : Bool
  jointCA : Bool
  firstUSAGI : Int
  secondUSAGI : Int
  firstUSTax : Int
  secondUSTax : Int
  stateIncomes : List Int
  stateTaxes : List Int
  netTax : Int
  deriving Repr, DecidableEq, ToJson

def partnershipBill (r : Community.Result) : PartnershipBill :=
  ⟨r.filingUS == .single,r.filingCA == .mfj,r.firstUS.line.agi,r.secondUS.line.agi,
    r.firstUS.line.netTax,r.secondUS.line.netTax,
    r.california.map California.StateLine.worldAGI,r.california.map California.StateLine.netTax,r.netTax⟩

def summarizePartners (t : PartnershipBill) :=
   (t.firstUSAGI,t.secondUSAGI,t.firstUSTax+t.secondUSTax,t.stateIncomes,t.stateTaxes.sum,t.netTax)

def registeredLater (joint : Bool) : PartnerWages :=
  let e := Cases.partners
  ⟨joint,true,{e.first with separateWage:=130000,communityWage:=50000},e.second⟩

def registeredPairRule (k : String) (p : PartnerWages) : Option (Resolution PartnershipBill) := do
    if k  !=  "12.2" && k  !=  "18521" && k  !=  "US:6013" then none
    else
      let r ← (Community.calculate (partnerPair p)).toOption.map partnershipBill
      return .onlyWhen true r r

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem different_state_choice :
   (resolve (registeredPairRule "18521") (registeredLater true)).map summarizePartners =
     some (185000, 55000, 37942, [240000], 13830, 51772) ∧
   (resolve (registeredPairRule "US:6013") (registeredLater false)).map summarizePartners =
     some (185000, 55000, 37942, [185000, 55000], 14300, 52242) := by
  constructor <;> decide +kernel

theorem registered_returns_exact (k : String) (x : PartnerWages) (v : PartnershipBill) :
    resolve (registeredPairRule k) x=some v ↔ permits (registeredPairRule k) x v :=
  prescribed_effect (registeredPairRule k) x v
end TaxLaw.CodeConstructionLaw
