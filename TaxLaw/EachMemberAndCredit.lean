import TaxLaw.ReturnsOfTwoMembers
namespace TaxLaw.MembersLaw
open Lean
open PteLedger
def trades (b : EntityBook) (p : Person) :=
   {California.Examples.worker with wages := p.earnedWages, seIncome := b.federalOrdinaryEach+p.guaranteedServices}
def halfSE (b : EntityBook) (p : Person) := TaxCode.Individual.A.halfSeTax (trades b p)
def stateTrade (b : EntityBook) (p : Person) : Int :=
    (b.stateOrdinaryEach:Int)+p.guaranteedServices-halfSE b p

def returnForm (x : TwoMembers) (b : EntityBook) (p : Person) : Personal.Input :=
  let profit := QBI.ordinary 1 ((b.federalOrdinaryEach:Int)-halfSE b p) 0
  let profit := {profit with income := profit.income ++ [⟨.guaranteedServices,true,true,p.guaranteedServices⟩]}
  let state := stateTrade b p
  let business := California.BusinessAMT.mk (x.annualGrossReceiptsAllLocal/2) state 0
  let initial := ResidencyFlow.blank (trades b p) (if p.resident then .resident else
    .nonresident ⟨state+p.californiaWages,California.businessAMT business⟩)
  let ca := { initial.base.california with
    adjustments := {otherAdditions := b.deductibleStateTaxesEach},
    preferences := {business := some business} }
  let t := {initial with
    base := {initial.base with california := ca},
    businessDeduction? := some {QBI.empty with columns := [QBI.asColumn profit]}}
  match p.taxedTwice with
  | some a => Reciprocal.add t a (Reciprocal.isCovered p.resident a)
  | none => t

def beforeBoth (u : Personal.Output) :=
  u.california.creditsUsed.otherState + roomOn540 u
def scheduleInput (o : Reciprocal.Overlap) (j : Joint) : Across :=
  ⟨(beforeBoth j.income).toNat,j.income.california.source.agi.toNat,o,j.account.eligibleAmount⟩
def postOther (p : Person) (j : Joint) :=
  p.taxedTwice.bind (fun a => crossing p.resident (scheduleInput a j))
def creditAgrees (p : Person) (j : Joint) :=
  let ca := j.income.california.creditsUsed
  match postOther p j with
  | some t => t.otherStateUsed == ca.otherState && t.pteUsed == ca.pte && t.leftForNextCredit == ca.left
  | none => p.taxedTwice.isNone && ca.otherState == 0

def allCredits (p : Person) (award : Nat) := p.previousCredits ++ [Lot.mk false 2025 award]

def linesMatch (b : EntityBook) (p : Person) (u : Personal.Output) :=
  let net := stateTrade b p
  u.federal.line.agi == (p.earnedWages:Int)+b.federalOrdinaryEach+p.guaranteedServices-halfSE b p &&
    u.california.worldAGI == (p.earnedWages:Int)+net &&
    u.california.source.agi == (if p.resident then p.earnedWages else p.californiaWages) + net

structure SeparateReturn where
  deductibleHalfSE : Int
  eligibleBusinessBeforeLimits : Int
  sharedCredits : Option SplitCredit
  filed : Joint
  deriving Repr,ToJson

def completePerson (b : EntityBook) (p : Person) (j : Joint) :=
  SeparateReturn.mk (halfSE b p) ((b.federalOrdinaryEach:Int)-halfSE b p) (postOther p j) j

def eachMember (x : TwoMembers) (b : EntityBook) (p : Person) (award : Nat) : Except String SeparateReturn := do
  let f ← Personal.calculate (returnForm x b p)
  let j ← personal verifiedClaims (allCredits p award) f
  if !(linesMatch b p j.income && creditAgrees p j) then throw "Reconcile both incomes, Schedule S and credits used in Schedule P"
  return completePerson b p j

def FiledPerson (x : TwoMembers) (b : EntityBook) (p : Person) (award : Nat) (v : SeparateReturn) :=
    linesMatch b p v.filed.income ∧ creditAgrees p v.filed ∧ v = completePerson b p v.filed ∧
    ∃ f, Personal.calculate (returnForm x b p)=.ok f ∧ personal verifiedClaims (allCredits p award) f=.ok v.filed

theorem single_person (x : TwoMembers) (b : EntityBook) (p : Person) (n : Nat) (v : SeparateReturn) :
    eachMember x b p n = .ok v ↔ FiledPerson x b p n v := by
  constructor
  · intro h;unfold eachMember at h
    cases f : Personal.calculate (returnForm x b p) <;> simp only [f,Bind.bind,Except.bind] at h
    · cases h
    rename_i a
    cases u : personal verifiedClaims (allCredits p n) a <;> simp only [u] at h
    · cases h
    rename_i j
    split at h
    · cases h
    rename_i ok
    cases h
    have t : linesMatch b p j.income ∧ creditAgrees p j := by simpa using ok
    exact ⟨t.1,t.2,rfl,a,f,u⟩
  · rintro ⟨g,t,r,f,h,u⟩
    simp only [eachMember,h,u,Bind.bind,Except.bind,g,t,Bool.and_self,Bool.not_true,Bool.false_eq_true,↓reduceIte,←r]
    rfl
end TaxLaw.MembersLaw
