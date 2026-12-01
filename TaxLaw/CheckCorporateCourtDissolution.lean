import TaxLaw.CheckCorporateSuspendedTaxpayer

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

namespace DissolutionBar

deriving instance FromJson for CompanyLife.Status

inductive Officer where
  | court | countyClerk | secretary | other
  deriving Repr, ToJson, FromJson, DecidableEq

inductive Instrument where
  | decree | reducesOrTerminatesExistence | foreignSurrenderOfIntrastateRight | other
  deriving Repr, ToJson, FromJson, DecidableEq

inductive BasisOfSuspension where
  | unpaidTax | unpaidPenalty | unpaidInterest | unfiledReturn | other
  deriving Repr, ToJson, FromJson, DecidableEq

structure Proposal where
  actor : Officer
  instrument : Instrument
  powersAtEvent : CompanyLife.Status
  actionByFTB : Bool
  debtUnderPart11or10_2 : Bool
  grounds : List BasisOfSuspension
  deriving Repr, ToJson, FromJson

def specifiedAct (p : Proposal) : Bool :=
  match p.instrument with
  | .decree => p.actor != Officer.other
  | .reducesOrTerminatesExistence => p.actor == Officer.countyClerk || p.actor == Officer.secretary
  | .foreignSurrenderOfIntrastateRight => p.actor == Officer.secretary
  | .other => false

def forMoney : BasisOfSuspension → Bool
  | .unpaidTax | .unpaidPenalty | .unpaidInterest => true
  | _ => false

def bar (p : Proposal) :=
  specifiedAct p && p.actionByFTB && p.powersAtEvent != .noAction && p.powersAtEvent != .undetermined &&
    p.debtUnderPart11or10_2 && p.grounds.any forMoney

def MayNotEnterOrFile (p : Proposal) :=
  ((p.actor = .court ∧ p.instrument = .decree) ∨
    (p.actor ∈ [.countyClerk,.secretary] ∧ p.instrument ∈ [.decree,.reducesOrTerminatesExistence]) ∨
    (p.actor = .secretary ∧ p.instrument = .foreignSurrenderOfIntrastateRight)) ∧
   p.actionByFTB ∧ (∃ d, p.powersAtEvent = .suspended d ∨ p.powersAtEvent = .forfeited d) ∧
   p.debtUnderPart11or10_2 ∧
    (.unpaidTax ∈ p.grounds ∨ .unpaidPenalty ∈ p.grounds ∨ .unpaidInterest ∈ p.grounds)

theorem filed_action (p : Proposal) : bar p ↔ MayNotEnterOrFile p := by
  have action : specifiedAct p ↔
     ((p.actor = .court ∧ p.instrument = .decree) ∨
      (p.actor ∈ [.countyClerk,.secretary] ∧ p.instrument ∈ [.decree,.reducesOrTerminatesExistence]) ∨
      (p.actor = .secretary ∧ p.instrument = .foreignSurrenderOfIntrastateRight)) := by
    cases a:p.actor <;> cases i:p.instrument <;> simp [specifiedAct,a,i]
  have money (c : BasisOfSuspension) : forMoney c ↔ c ∈ [.unpaidTax,.unpaidPenalty,.unpaidInterest] := by
    cases c <;> simp [forMoney]
  have lost : p.powersAtEvent ≠ .noAction ∧ p.powersAtEvent ≠ .undetermined ↔
      ∃ d, p.powersAtEvent = .suspended d ∨ p.powersAtEvent = .forfeited d := by
    cases p.powersAtEvent <;> simp
  simp [bar, MayNotEnterOrFile,action,money,←lost]
  grind

def knownPowers (p : Proposal) :=
  (p.powersAtEvent != .undetermined) ||
    !(specifiedAct p && p.actionByFTB && p.debtUnderPart11or10_2 && p.grounds.any forMoney)

def statusGap := "核实拟作出或登记文件时FTB的停权或资格丧失有无发生，及是否已恢复"

def protection (p : Proposal) := requireFacts (knownPowers p) statusGap (exception (bar p))

def DissolutionLimited (p : Proposal) (y : Outcome Bool) :=
  Supported (knownPowers p) statusGap (Exception (MayNotEnterOrFile p) y) y

theorem tax_based_bar (p : Proposal) (v : Outcome Bool) :
    protection p = v ↔ DissolutionLimited p v :=
  supported Iff.rfl (exceptions (filed_action p) v)

def defaultDecree : Proposal :=
  ⟨.court,.decree,(onTransmission unpaidExample).statusAtTransmission,true,true,[.unpaidPenalty]⟩

def rule23561 := rule DissolutionLimited protection tax_based_bar defaultDecree

theorem monetary_default_only :
    bar defaultDecree ∧ ¬bar {defaultDecree with grounds := [.unfiledReturn]} ∧
      ¬bar {defaultDecree with powersAtEvent := .noAction} ∧
      protection {defaultDecree with powersAtEvent := .undetermined} = .needs statusGap := by decide +kernel

end DissolutionBar
end TaxLaw.CheckCorporate
