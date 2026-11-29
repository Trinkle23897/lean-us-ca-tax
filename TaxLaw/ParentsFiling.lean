import TaxLaw.ChildTaxConsistency
import TaxLaw.FamilyReturn
namespace TaxLaw.ParentLaw
open Lean
open TaxCode.Individual (Filing)
-- The two preparation paths intentionally start from uncounted
-- dependents. The main engine must derive the roles from the record.
def returnInput (x : FamilyYear) (b : Bool) : Personal.Input :=
  let c := x.family
  let me := adult c b
  let f := fileAs c b
  let k := {Cases.familyFacts (recordChild c b) with home := me.home}
  let bill := listedCosts x b
  let h := {California.Examples.worker with
    filing:=f,wages:=wages x b,taxableInterest:=me.taxableDepositInterest,
    childCareExpenses:=PersonalCredit.allowedCost false bill}
  let id := FilingCredit.Number.timely (identifier me.employmentSSN)
  let earned := {claimCA (separateCA x b) with qualifyingChildren:=0,childUnderSix:=false}
  let ca := {California.Examples.owner.california with
     claims := {family:=choice (legalHome c b 0),earned:=some earned,
                care:=some {PersonalCredit.caCareInput bill with persons:=0}}}
  {base := {California.Examples.owner with
     household:=h,california:=ca, federalItemize:=some false,californiaItemize:=some false},
   kin := some k, elections:={headEmploymentSSN:=me.employmentSSN,childPolicy:=.requireAgreement},
   credits := {excludedDependentCare:=(benefits x b).1,family?:=some (FilingCredit.filing id)}}

structure UnitedStates where
  agi : Int
  deduction : Int
  taxable : Int
  regular : Int
  careCredit : Int
  childOrOther : Int
  additionalChild : Int
  work : Int
  net : Int
  deriving ToJson,Repr,DecidableEq
structure State where
  agi : Int
  deduction : Int
  taxable : Int
  regular : Int
  exemptionUsed : Int
  careCredit : Int
  familyCredit : Int
  work : Int
  young : Int
  net : Int
  deriving ToJson,Repr,DecidableEq
structure TaxPair where
  us : UnitedStates
  ca : State
  combined : Int
  deriving ToJson,Repr,DecidableEq
def readBoth (r : Personal.Output) : TaxPair :=
  let u := r.federal.line
  let a := r.california
  ⟨⟨u.agi,u.deduction,u.taxableIncome,u.regularTax,u.cdcc,u.ctc+u.odc,u.actc,u.eitc,u.netTax⟩,
   ⟨a.worldAGI,a.deduction,a.worldTaxable,a.worldRegular,a.exemptionCredit,
     a.creditsUsed.aboveTMT,a.creditsUsed.belowTMT,a.refundable.eitc,a.refundable.young,a.netTax⟩,r.netTax⟩
def payFederal (x : FamilyYear) (b : Bool) : UnitedStates :=
  let t := billedTax false x b
  let d := careUsed x b
  let a := childFor x b
  let work := workAmount (separateWork x b)
  let gross := federal16 x b
  ⟨income x b,basic false t.filing,t.taxable,gross,d,used a,actc a,work,gross - d - used a - actc a - work⟩
def payState (x : FamilyYear) (b : Bool) : State :=
  let q := billedTax true x b
  let charge := california31 x b
  let u := orderNonref (roomCA x b)
  let refs := enteredCA (separateCA x b)
  ⟨income x b,basic true q.filing,q.taxable,charge,charge-california35 x b,u.service,u.family,
      refs.eitc,refs.young,(u.remaining:Int)-refs.eitc-refs.young⟩
def assessed (x : FamilyYear) (b : Bool) : TaxPair :=
  let us := payFederal x b
  let ca := payState x b
  ⟨us,ca,us.net+ca.net⟩

-- Reject differences. Neither this independent statement of amounts
-- nor the wider filing engine is allowed to silently override the other.
def certifyParent (x : FamilyYear) (b : Bool) : Except String TaxPair :=
  match Personal.calculate (returnInput x b) with
  | .error reason => .error reason
  | .ok t =>
    let draft := assessed x b
    if t.events.kin != some [expectedRoles x.family b] then .error "Claims on the return differ from custody records"
    else if readBoth t != draft then .error "Individual return and separated-parent worksheets differ"
    else .ok draft
theorem paired_statement (x : FamilyYear) (b : Bool) (t : TaxPair) :
  certifyParent x b = .ok t ↔ t = assessed x b ∧ ∃ r, Personal.calculate (returnInput x b) = .ok r ∧
    r.events.kin = some [expectedRoles x.family b] ∧ readBoth r = t := by
  unfold certifyParent
  cases u : Personal.calculate (returnInput x b)
  · simp
  · simp;grind
end TaxLaw.ParentLaw
