import TaxLaw.ProducerAndMutualExemptions
namespace TaxLaw.EntityIncomeLaw
open Lean
inductive FundsTo where
   | exemptPolitical | exemptPublic509a1or2 | generalFundUSStateOrLocal | other
   deriving Repr,ToJson,FromJson,DecidableEq

structure FundAction where
   fund : Political
   recipientHere : FundsTo
   payment : Nat
   organizedOrQualifiedCorporationInCA : Bool
   minimumTax23153Paid : Bool
   ftbIssuedExemptionCertificate : Bool
   politicalTaxableIncome : Nat
   deriving Repr,ToJson,FromJson

def actionApplies (x : FundAction) := politicalStatus x.fund

structure PoliticalProcedure where
   nondeductibleNondiversion : Nat
   exemptFrom23701aProcedure23772and23774 : Bool
   meetsCorporatePreconditionForFilingWithSecretaryOfState : Bool
   stateReturnOrStatementOnTaxableIncome : Bool
   deriving Repr,ToJson,DecidableEq

def stateFund (s : FundAction) : Option PoliticalProcedure :=
    if actionApplies s then
      some ⟨if s.recipientHere == .other then 0 else s.payment,true,
        !s.organizedOrQualifiedCorporationInCA || s.minimumTax23153Paid || s.ftbIssuedExemptionCertificate,
        s.politicalTaxableIncome>0⟩ else none

theorem incorporation_and_return (x : FundAction) (v : PoliticalProcedure) :
    stateFund x=some v ↔ politicalStatus x.fund ∧
      v.nondeductibleNondiversion=(if x.recipientHere = .other then 0 else x.payment) ∧
      v.exemptFrom23701aProcedure23772and23774 ∧
      (v.meetsCorporatePreconditionForFilingWithSecretaryOfState ↔
        (x.organizedOrQualifiedCorporationInCA → x.minimumTax23153Paid ∨ x.ftbIssuedExemptionCertificate)) ∧
      (v.stateReturnOrStatementOnTaxableIncome ↔ x.politicalTaxableIncome>0) := by
    cases v; simp [stateFund,actionApplies];grind

structure CommitteeNotice where
   solely501cSpending : Bool
   highestGrossReasonablyExpected : Nat
   stateOrLocalCandidateCommitteeOrPartyUnit : Bool
   reportsCommitteeUnderFECA : Bool
   hoursAfterEstablishmentDate : Option Nat
   changeDay : Option Nat
   updatedOnDay : Option Nat
   informationCompleteAndElectronic : Bool
   deriving Repr,ToJson,FromJson

def subject527i (x : CommitteeNotice) :=
   !x.solely501cSpending && x.highestGrossReasonablyExpected≥25000 &&
      !x.stateOrLocalCandidateCommitteeOrPartyUnit && !x.reportsCommitteeUnderFECA

def politicalDeadlines (x : CommitteeNotice) :=
    if !subject527i x then none else
    some (x.informationCompleteAndElectronic && x.hoursAfterEstablishmentDate.any (·≤24),
       x.changeDay.map (fun d => x.informationCompleteAndElectronic &&
         x.updatedOnDay.any (fun t => d≤t && t≤d+30)))

theorem deadline_if_required (q : CommitteeNotice) (v : Bool × Option Bool) :
    politicalDeadlines q=some v ↔
      q.highestGrossReasonablyExpected≥25000 ∧ ¬q.solely501cSpending ∧
      ¬q.stateOrLocalCandidateCommitteeOrPartyUnit ∧ ¬q.reportsCommitteeUnderFECA ∧
      (v.1 ↔ q.informationCompleteAndElectronic ∧
        ∃ h,q.hoursAfterEstablishmentDate=some h ∧ h≤24) ∧
      v.2=q.changeDay.map (fun d => q.informationCompleteAndElectronic &&
        q.updatedOnDay.any (fun t => d≤t && t≤d+30)) := by
   cases v; cases h : q.hoursAfterEstablishmentDate <;>
     simp [politicalDeadlines,subject527i,h] <;> grind
end TaxLaw.EntityIncomeLaw
