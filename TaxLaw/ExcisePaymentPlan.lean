import TaxLaw.FranchiseRightsAdministration
import TaxLaw.Collection

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive JeopardyLimit where
  | removesTermination | removesNotice | noException
  deriving Repr, DecidableEq
structure ExciseInstallment where
  principalCents : Nat
  interestCents : Nat
  applicablePenaltyCents : Nat
  signedOverAgreedTerm : Option Date
  determinationOrRedeterminationFinal : Option Date
  taxBillDue : Option Date
  bothAgreeToChange : Bool
  fullyComplies : Bool
  jeopardyFound : Bool
  terminationMailed : Option Date
  reasonsAndReviewRights : Bool
  fraud : Bool
  reviewRequested : Bool
  deriving Repr, ToJson, FromJson
def fullBalance (q : ExciseInstallment) :=
  q.principalCents+q.interestCents+q.applicablePenaltyCents
def startOfPlanClock (bill : Bool) (q : ExciseInstallment) :=
  if bill then q.taxBillDue else q.determinationOrRedeterminationFinal
def signedPlan (q : ExciseInstallment) := q.signedOverAgreedTerm.filter Date.valid
def validTermination (q : ExciseInstallment) :=
  q.terminationMailed.filter fun d =>
    d.valid && q.reasonsAndReviewRights && (signedPlan q).any (fun s => s.stamp ≤ d.stamp)
def installmentActions (penalty : String) (bill : Bool) (j : JeopardyLimit) (q : ExciseInstallment) :=
  let start := startOfPlanClock bill q
  Procedure.agreement penalty bill
    ⟨(start.map civilDay).getD 0,(signedPlan q).map civilDay,q.bothAgreeToChange,
      q.fullyComplies,j == .removesTermination && q.jeopardyFound,
      (validTermination q).map civilDay,q.fraud⟩
def penaltyWaived (penalty : String) (bill : Bool) (j : JeopardyLimit) (q : ExciseInstallment) :=
  (startOfPlanClock bill q).any Date.valid &&
    (installmentActions penalty bill j q).relievePenaltyUnder.isSome
def planRows (src penalty : String) (bill : Bool) (j : JeopardyLimit) (q : ExciseInstallment) : Plan Effect :=
  let result := installmentActions penalty bill j q
  let accelerated := result.voidAndFullBalanceDueDay.isSome
  let endDay := (validTermination q).map (California.Statute.plusDays 15)
  let base := [
    [clause (fullBalance q > 0) False
       (Effect.instruction "May agree in writing to installments over an agreed term, covering the amount due plus interest and applicable penalties."),
     clause result.mayMutuallyModify False (.instruction "May modify the written agreement by mutual consent.")],
    [clause result.mayTerminateWithNotice False
       (.instruction "On default may terminate by mailing reasons and the right to administrative review."),
     clause accelerated False (.deadline (endDay.getD ⟨0,0,0⟩)),
     clause accelerated False (.instruction "Agreement void and entire remaining balance immediately payable on that date."),
     clause accelerated False (.cents (fullBalance q)),
     clause (q.terminationMailed.isSome && !accelerated) False (.review "Check default, jeopardy and termination notice.")],
    [clause True False (.instruction "Set procedures for requested administrative review of a termination under (b)."),
     clause (accelerated && q.reviewRequested) False
       (.instruction "Provide review. Collection may not be stayed during the review.")]]
  let jeopardy := match j with
    | .noException => []
    | .removesTermination => [directRow q.jeopardyFound "Subdivision (b) is inapplicable."]
    | .removesNotice => [[
        clause q.jeopardyFound False (Effect.instruction "Dispense with the subdivision (b) notice requirement."),
        clause (q.jeopardyFound && result.mayTerminateWithNotice && !accelerated) False
          (.review "Without a mailing, verify the effective termination and acceleration dates.")]]
  let relief := [
    clause (penaltyWaived penalty bill j q) False
        (Effect.instruction ("Relieve the penalty under §" ++ penalty ++ ".")),
    clause ((signedPlan q).isSome && q.fullyComplies && !q.fraud &&
      !(startOfPlanClock bill q).any Date.valid) False
       (.review (if bill then "Obtain the tax bill due date." else "Obtain the finality date of the notice."))]
  ⟨src,base ++ jeopardy ++ [relief]⟩

def signedAfterBill : ExciseInstallment :=
  ⟨5000,60,500,some ⟨2025,2,15⟩,some ⟨2024,12,31⟩,some ⟨2025,1,1⟩,true,true,false,none,false,false,false⟩
theorem two_installment_clocks :
    penaltyWaived "11341" true .removesNotice signedAfterBill ∧
    penaltyWaived "30264" false .removesTermination signedAfterBill = false ∧
    penaltyWaived "11341" true .removesNotice {signedAfterBill with fraud := true} = false := by decide +kernel
theorem jeopardy_differs :
    let q := {signedAfterBill with jeopardyFound := true, fullyComplies := false}
    (installmentActions "30264" false .removesTermination q).mayTerminateWithNotice = false ∧
    (installmentActions "40096" false .noException q).mayTerminateWithNotice := by decide +kernel

structure LevyGrounds where
  propertyLevied : Bool
  jeopardyFound : Bool
  unlawful : Bool
  installmentUnder : Option String
  inComplianceForSameDebt : Bool
  levyAuthorizedByAnyAgreement : Bool
  willFacilitateCollection : Bool
  inStateBestInterest : Bool
  inPayerBestInterest : Bool
  deriving Repr, ToJson, FromJson
def mutuallyBeneficial (g : LevyGrounds) :=
  g.willFacilitateCollection || (g.inStateBestInterest && g.inPayerBestInterest)
def planForDebt (g : LevyGrounds) := g.installmentUnder.filter fun _ => g.inComplianceForSameDebt
def agencyReturn (plan bankFees : String) (jeopardyBar : Bool) (g : LevyGrounds) :=
  let l : Procedure.Levy := ⟨g.propertyLevied,jeopardyBar && g.jeopardyFound,g.unlawful,
        planForDebt g,g.levyAuthorizedByAnyAgreement,mutuallyBeneficial g⟩
  if g.propertyLevied then Procedure.branch (Procedure.undoLevy plan bankFees) l else ⟨false,none⟩

-- §41172.5(a)(2) literally points to §41127.5 (partnerships), while
-- installment agreements appear at §41127.6. Only use conclusions
-- and consequences invariant under those two possible references.
def propertyRows (src plan bankFees : String) (g : LevyGrounds) : Plan Effect :=
  let telecom := src == "41172.5"
  let active := g.propertyLevied && (telecom || !g.jeopardyFound)
  let literal := agencyReturn plan bankFees (!telecom) g
  let other := if telecom then agencyReturn "41127.6" bankFees false g else literal
  let due := literal.returnPropertyOrSaleProceeds && other.returnPropertyOrSaleProceeds
  let byPlan := active && planForDebt g == some plan && !g.levyAuthorizedByAnyAgreement
  let disputed := active && telecom && !g.levyAuthorizedByAnyAgreement &&
    (planForDebt g).any (fun s => s == "41127.5" || s == "41127.6")
  let base := [
    directRow due "Return the levied property or its sale proceeds.",
    directRow (active && g.unlawful) "Unlawful levy independently requires return.",
    [clause byPlan disputed (Effect.instruction ("Compliant §" ++ plan ++ " installments for the same debt require return.")),
     clause disputed False (.review "Resolve §41172.5(a)(2)'s citation to §41127.5. Verify applicability of the installment provision §41127.6.")],
    directRow (active && mutuallyBeneficial g) "Facilitating collection or serving both parties' best interests independently requires return."]
  let linked := literal.returnedPropertyAlsoSubjectTo.isSome && other.returnedPropertyAlsoSubjectTo.isSome
  let extra := directRow linked ("Also subject the property to §" ++ bankFees ++ ".")
  ⟨src,if bankFees.isEmpty then base else base ++ [extra]⟩
def facilitatingReturn : LevyGrounds :=
  ⟨true,false,false,none,false,false,true,false,false⟩
theorem assistance_without_bank_link :
    let decision := agencyReturn "32389" "32474" true facilitatingReturn
    decision.returnPropertyOrSaleProceeds ∧ decision.returnedPropertyAlsoSubjectTo = none ∧
    (agencyReturn "32389" "32474" true {facilitatingReturn with jeopardyFound := true}).returnPropertyOrSaleProceeds = false :=
  by decide +kernel
theorem telecom_no_jeopardy_exception :
    let q := {facilitatingReturn with jeopardyFound := true, unlawful := true}
    (agencyReturn "41127.5" "41174" false q).returnedPropertyAlsoSubjectTo = some "41174" ∧
    (agencyReturn "41127.6" "41174" false q).returnedPropertyAlsoSubjectTo = some "41174" := by decide +kernel

end TaxLaw.StateProcedureLaw
