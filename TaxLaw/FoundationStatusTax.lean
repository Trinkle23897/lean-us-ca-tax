import TaxLaw.FoundationInvestmentGains

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw California
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure CharityAccount where
  investment : FoundationInterest
  /-- Whether a nonexempt charitable trust is a §509 private foundation
      is determined separately, before applying §4940. -/
  privateFoundation : Bool
  trust : Option NonexemptGiftTrust := none
  party : FoundationPerson
  event : CharityDuty.Event
  deriving Repr, ToJson, FromJson

structure FoundationReach where
  tax : Option InvestmentResult
  provisionsViaTrust : List Nat
  reachesEvent : Bool
  disqualifiedForEvent : Bool
  boardDisqualified : Bool
  managerForAct : Bool
  deriving Repr, DecidableEq, ToJson

def determineFoundation (q : CharityAccount) : Option FoundationReach := do
  let i ← foundationInterest q.investment
  let coverage := (q.trust.map trust4947Reach).getD []
  let part := CharityDuty.sectionNo q.event
  let ownScope := q.privateFoundation && part≥4941 && part≤4945
  let reaches := (ownScope || coverage.contains part) && !i.otherChapter42GenerallyExcluded
  return ⟨if q.privateFoundation then some i else none, coverage,reaches,
    CharityDuty.barred q.event (q.party.basis q.event),q.party.boardDisqualified,
    q.party.managerByPosition || q.party.employeeWithAuthorityForAct⟩

def foundationScenario (split foreignFund : Bool) : CharityAccount :=
  ⟨if foreignFund then priorForeignWarning false else endowedFoundation,!split,
    if split then some (incomeTrustAt 60) else none,ownerPerson 2001,.excessBusiness⟩

def foundationAccountRule (k : String) (x : CharityAccount) : Option (Resolution FoundationReach) := do
  guard (["US:4940","US:4946","US:4947","US:4948"].contains k)
  let r ← determineFoundation x
  return .onlyWhen true r r

theorem foundationAccount_exact (k : String) (x : CharityAccount) (r : FoundationReach) :
    resolve (foundationAccountRule k) x = some r ↔ permits (foundationAccountRule k) x r :=
  prescribed_effect _ _ _

inductive FoundationIdentity where
  | investment (facts : FoundationInterest)
  | parties (facts : (FoundationPerson × CharityDuty.Event))
  | trust (facts : NonexemptGiftTrust)
  | foreign (facts : FoundationInterest)
  deriving Repr, ToJson, FromJson

def foundationStatusPlan : FoundationIdentity → Plan TradeEffect
  | .investment x => ⟨"US:4940",foundationNetRows x⟩
  | .parties x => ⟨"US:4946",personRows4946 x⟩
  | .trust x => ⟨"US:4947",splitFundRows x⟩
  | .foreign x => ⟨"US:4948",foreignFoundationRows x⟩

abbrev foundationStatusRule := readPlan foundationStatusPlan
theorem foundationStatus_cases (k : String) (x : FoundationIdentity) (v : Judgments TradeEffect) :
    resolve (foundationStatusRule k) x = some v ↔ permits (foundationStatusRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
