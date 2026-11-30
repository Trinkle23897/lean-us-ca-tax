import TaxLaw.TwoTierCorrection

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open CharityDuty (Party Event Relationship)

inductive InterestType where
  | votes | profits | beneficial
  deriving Repr, DecidableEq, ToJson, FromJson

inductive PublicOffice where
  | none | federalElective | presidentialAppointee | scheduleC | seniorPay
  | congress | stateLocal | assistantToOfficial | oversightBoard
  deriving Repr, DecidableEq, ToJson, FromJson

structure FoundationPerson where
  substantialUnder507 : Bool := false
  managerByPosition : Bool := false
  employeeWithAuthorityForAct : Bool := false
  ownerOfSubstantialInterestBP : Nat := 0
  kindOfInterest : InterestType := .votes
  /-- Relation to a natural person described in §4946(a)(1)(A), (B), (C). -/
  familyLink : Relationship := .other
  familyLinkedOnlyToManager : Bool := false
  entityOwnedBySuchPersonsBP : Nat := 0
  commonPFControl : Bool := false
  samePFContributors : Bool := false
  office : PublicOffice := .none
  specialGovernmentEmployee : Bool := false
  annualOfficePay : Nat := 0
  deriving Repr, ToJson, FromJson

def FoundationPerson.isOfficial (q : FoundationPerson) :=
  !q.specialGovernmentEmployee &&
    match q.office with
    | .none => false
    | .congress => q.annualOfficePay≥15000
    | .stateLocal => q.annualOfficePay≥20000
    | _ => true

def FoundationPerson.boardDisqualified (q : FoundationPerson) :=
  q.substantialUnder507 || q.ownerOfSubstantialInterestBP>2000 ||
    (!q.familyLinkedOnlyToManager && CharityDuty.family q.familyLink)

def FoundationPerson.basis (q : FoundationPerson) (e : Event) : Party :=
  if q.isOfficial && e==.selfDeal then .governmentOfficial
  else if q.substantialUnder507 then .substantial
  else if q.managerByPosition then .manager4946b1
  else if q.ownerOfSubstantialInterestBP>2000 then .ownerOfSubstantial q.ownerOfSubstantialInterestBP
  else if CharityDuty.family q.familyLink then .relativeOfIndividualABC q.familyLink
  else if q.entityOwnedBySuchPersonsBP>3500 then .entityHeldByABCD q.entityOwnedBySuchPersonsBP
  else if e==.excessBusiness && (q.commonPFControl || q.samePFContributors) then .relatedFoundation
  else .other

def personRows4946 (x : FoundationPerson × Event) : TradeRows :=
  let q := x.1
  let e := x.2
  let barred := CharityDuty.barred e (q.basis e)
  let sub := traceIf q.substantialUnder507 "Substantial contributor"
  let manager := traceIf q.managerByPosition "Office or equivalent responsibility"
  let employee := traceIf q.employeeWithAuthorityForAct "Employee with authority for the act"
  let owner := fun k => ratioIf (k==q.kindOfInterest && q.ownerOfSubstantialInterestBP>2000)
    q.ownerOfSubstantialInterestBP 10000
  let owned := fun k => ratioIf (k==q.kindOfInterest && q.entityOwnedBySuchPersonsBP>3500)
    q.entityOwnedBySuchPersonsBP 10000
  let pf := e==.excessBusiness
  let official := q.isOfficial && e==.selfDeal
  let role := fun k => traceIf (official && q.office==k) "Government official"
  let status := traceIf official "Government official for self-dealing"
  let relative := traceIf (CharityDuty.family q.familyLink) "Covered family"
  [[traceIf barred "Disqualified"],[sub],[manager],[owner q.kindOfInterest],[owner .votes],
   [owner .profits],[owner .beneficial],[owner q.kindOfInterest],[relative],
   [owned .votes],[owned .profits],[owned .beneficial],
   [traceIf (pf && (q.commonPFControl || q.samePFContributors)) "Related private foundation"],
   [traceIf (pf && q.commonPFControl) "Common control"],[traceIf (pf && q.samePFContributors) "Same contributors"],
   [status],[sub],[owner .votes,owned .votes],[owner .profits,owned .profits,owner .beneficial,owned .beneficial],
   [manager,employee],[manager],[employee],[status],[role .federalElective],[role .presidentialAppointee],
   [role .scheduleC,role .seniorPay],[role .scheduleC],[role .seniorPay],
   [role .congress,valueIf (official && q.office==.congress) q.annualOfficePay],
   [role .stateLocal,valueIf (official && q.office==.stateLocal) q.annualOfficePay],
   [role .assistantToOfficial],[role .oversightBoard],[relative]]

namespace FoundationConnectionsInstances
deriving instance Repr, ToJson, FromJson for CharityDuty.SplitTrust
end FoundationConnectionsInstances

structure NonexemptGiftTrust where
  nature : CharityDuty.SplitTrust
  firstSubject : California.Date
  incomePaymentWithoutSpecialDeduction : Bool := false
  segregatedNondeductiblePortion : Bool := false
  transferredBefore19690527 : Bool := false
  qualifiedESOPGift : Bool := false
  segregatedNetValue507 : Option Nat := none
  deriving Repr, ToJson, FromJson

def trust4947Reach (x : NonexemptGiftTrust) : List Nat :=
  let t := x.nature
  if !t.taxableWithDeduction then [] else
    let excepted := t.exceptedBalance || x.incomePaymentWithoutSpecialDeduction ||
      x.segregatedNondeductiblePortion || x.transferredBefore19690527
    CharityDuty.reachesTrust {t with exceptedBalance := excepted}

def splitFundRows (x : NonexemptGiftTrust) : TradeRows :=
  let t := x.nature
  let reached := trust4947Reach x
  let allCharity := reached.contains 501
  let split := t.taxableWithDeduction && !t.allUnexpiredCharitable
  let apply := fun k => countIf (reached.contains k) k
  let excepted := fun b => traceIf (split && b) "Excepted amount"
  let segregated := split && x.segregatedNetValue507.isSome
  let limited := split && CharityDuty.limitedTrust t
  [[apply 501,dateIf allCharity x.firstSubject],
   [apply 507,apply 508,apply 4941,apply 4943,apply 4944,apply 4945],
   [excepted x.incomePaymentWithoutSpecialDeduction],[excepted x.segregatedNondeductiblePortion],
   [excepted x.transferredBefore19690527],[traceIf segregated "Account separately"],
   [checkIf split "Apply regulations"],[valueIf segregated (x.segregatedNetValue507.getD 0 : Nat)],
   [traceIf limited "Exempt from 4943 and 4944"],
   [ratioIf (limited && t.incomeAllCharitableRemainderNone) t.deductedValue t.allAmountsValue],
   [traceIf (split && t.deductionForEveryRemainderNoIncome) "Remainder interests only"],
   [traceIf (split && x.qualifiedESOPGift) "ESOP distribution does not trigger 507(a)"]]

def incomeTrustAt (share : Nat) : NonexemptGiftTrust :=
  {nature := ⟨true,false,false,true,share,100,false⟩,firstSubject := ⟨2025,1,1⟩}

theorem split_interest_sixty_percent :
    !(trust4947Reach (incomeTrustAt 60)).contains 4943 &&
      (trust4947Reach (incomeTrustAt 61)).contains 4943 := by decide +kernel

def ownerPerson (bp : Nat) : FoundationPerson := {ownerOfSubstantialInterestBP := bp}

theorem board_ownership_excludes_exact_twenty :
    !(ownerPerson 2000).boardDisqualified && (ownerPerson 2001).boardDisqualified := by decide +kernel

end TaxLaw.BusinessCreditsLaw
