import TaxLaw.AbusiveTransactionAssessment
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure InitiativeYear where
  yearBegan : Date
  transaction : TransactionFindings
  reliesOnForeignBankCardsOrOffshoreFinance : Bool
  toAvoidOrEvadeIncomeOrFranchiseTax : Bool
  previouslyFiledUnderstatementDueToAbusiveUse : Bool
  previouslyOmittedOffshoreIncome : Bool
  amendmentFiled : Option Date
  reportsAllIncomeWithoutTransaction : Bool
  deductedAbuseTransactionOrOmittedOffshoreCosts : Bool
  deriving Repr, ToJson, FromJson
def offshoreFinance (p : InitiativeYear) :=
  p.reliesOnForeignBankCardsOrOffshoreFinance && p.toAvoidOrEvadeIncomeOrFranchiseTax
def coveredInitiativeYear (post : Bool) (x : InitiativeYear) :=
  x.yearBegan.valid && x.yearBegan.year < (if post then 2011 else 2003) &&
    ((x.previouslyFiledUnderstatementDueToAbusiveUse && stateAvoidance post x.transaction) ||
     (post && x.previouslyOmittedOffshoreIncome && offshoreFinance x))
def vciSnapshot (post : Bool) : Date := if post then ⟨2011,7,31⟩ else ⟨2003,12,31⟩
def vciLast (post : Bool) : Date := if post then ⟨2011,10,31⟩ else ⟨2004,4,15⟩
def duringVCI (post : Bool) (day : Date) :=
  withinProgram (California.Statute.plusDays 1 (vciSnapshot post)) (vciLast post) day
def validVCIAmendment (post : Bool) (x : InitiativeYear) :=
  x.amendmentFiled.any (duringVCI post) && x.reportsAllIncomeWithoutTransaction &&
    !(post && x.deductedAbuseTransactionOrOmittedOffshoreCosts)
structure VoluntaryInitiative where
  part : Nat
  election : Date
  oneChoiceAllYears2004 : Bool
  preserveAppeal2004 : Bool
  requested : InitiativeYear
  otherYears : List InitiativeYear
  completeYears : Bool
  irsOffshore2003Eligible : Bool
  connectedComplaintAtSnapshot : Bool
  connectedInvestigationAtSnapshot : Bool
  taxesAndInterestPaid : Option Date
  installment : Option ProgramInstallment
  failedFullCooperationOnInquiry : Bool
  previouslyPaidPenalty : Bool
  outstandingRelatedPenaltyCents : Nat
  penaltySection : String
  assessmentFinal : Option Date
  assessmentDueAndPayable : Option Date
  assessedPenaltyOn : Date
  selfAssessedOnOriginalOrAmendedReturn : Option Date
  initiativeLetterMailedToLastKnownAddress : Option Date
  laterDeficiency : Option Date
  amendedTax : Nat
  correctTax : Nat
  deriving Repr, ToJson, FromJson
def vciPlanLimit (post : Bool) : Option Date := if post then some ⟨2012,6,15⟩ else none
def vciPlan (post : Bool) (p : VoluntaryInitiative) :=
  p.installment.any (fun a => duringVCI post a.signedWithBoard && validHistoricalPlan a (vciPlanLimit post))
def vciDefault (post : Bool) (p : VoluntaryInitiative) :=
  vciPlan post p && p.installment.any (fun a => planDefault a || !planPaidWithin a (vciPlanLimit post))
def vciReturns (post : Bool) (p : VoluntaryInitiative) :=
  p.completeYears && (p.requested :: p.otherYears).all (fun y => y.yearBegan.valid &&
    (!coveredInitiativeYear post y || validVCIAmendment post y))
def voluntaryClaim (post : Bool) (p : VoluntaryInitiative) : TaxableYear.PastClaim :=
  let election := if post then .waiver2011 else if p.preserveAppeal2004 then .preserveClaim2004 else .waiver2004
  let before := fun d : Date => d.valid && d.stamp < (vciSnapshot post).stamp
  let x := p.requested
  ⟨election,p.election,x.yearBegan.year,stateAvoidance post x.transaction,offshoreFinance x,
   p.irsOffshore2003Eligible,p.connectedComplaintAtSnapshot || p.connectedInvestigationAtSnapshot,
   vciReturns post p, p.taxesAndInterestPaid.any (duringVCI post) || vciPlan post p,
   p.previouslyPaidPenalty,p.penaltySection == "19164",["19138","19777.5"].contains p.penaltySection,
   p.assessmentFinal.any before,p.assessmentDueAndPayable.any before,p.assessedPenaltyOn.stamp > 20110731 &&
     !p.selfAssessedOnOriginalOrAmendedReturn.any (fun d => d.valid && d.stamp < 20110801)⟩
def admittedVCI (post : Bool) (p : VoluntaryInitiative) :=
  [10,11].contains p.part && coveredInitiativeYear post p.requested &&
    (post || p.oneChoiceAllYears2004) && TaxableYear.enrolled (voluntaryClaim post p) post
def vciWaives (post : Bool) (p : VoluntaryInitiative) :=
  admittedVCI post p && p.assessedPenaltyOn.valid && p.assessmentFinal.all Date.valid &&
    p.assessmentDueAndPayable.all Date.valid && p.selfAssessedOnOriginalOrAmendedReturn.all Date.valid &&
    !vciDefault post p && !p.failedFullCooperationOnInquiry && TaxableYear.mayAbate (voluntaryClaim post p)
def programContactRows (src : String) (p : VoluntaryInitiative) : Plan Effect :=
  let post := src == "19761"
  let tax := [10,11].contains p.part
  let mail := p.initiativeLetterMailedToLastKnownAddress
  ⟨src,[
    directRow tax "FTB develops and administers the voluntary compliance initiative.",
    [clause tax False (.deadline (vciLast post))] ++
      directRow (tax && coveredInitiativeYear post p.requested && duringVCI post p.election)
        "Initiative transaction, tax year and election dates within scope.",
    directRow tax "Issue forms and instructions. Other necessary actions including closing agreements permitted.",
    directRow tax "Publicize broadly and coordinate implementation and publicity to the highest degree possible.",
    directRow (mail.any Date.valid) (if post then "Contact under Treasury Regulation 1.6664-2(c)(3) and sections 19164.5 and 19777."
      else "Contact under Treasury Regulation 1.6664-2(c)(3), former section 19773(e)(3) and section 19777.") ++
      [clause (mail.any Date.valid) False (.deadline (mail.getD p.election))]]⟩
def voluntaryExclusionsRows (src : String) (p : VoluntaryInitiative) : Plan Effect :=
  let post := src == "19763"
  let c := voluntaryClaim post p
  ⟨src,[
    directRow c.criminalComplaintOrInvestigationOnSnapshot "Connected violation outside initiative on this snapshot date." ++
      [clause True False (.deadline (vciSnapshot post))],
    directRow p.connectedComplaintAtSnapshot "Connected criminal complaint filed.",
    directRow p.connectedInvestigationAtSnapshot "Subject to connected criminal investigation.",
    directRow c.penaltyAlreadyPaid "Previously paid penalty cannot be refunded or credited.",
    directRow c.abusiveTransaction (if post then "Section 19777 definition as amended in 2011."
      else "Principal tax-avoidance purpose or section 18407(a)(4) listed transaction.") ]⟩
def voluntaryPerformanceRows (src : String) (p : VoluntaryInitiative) : Plan Effect :=
  let post := src == "19764"
  let joined := admittedVCI post p
  let row := directRow
  let late := joined && p.correctTax > p.amendedTax && p.laterDeficiency.any (fun d => d.valid && (vciLast post).stamp < d.stamp)
  let first := [
    row joined "Eligible election in the statutory initiative." ++
      row (!post && p.irsOffshore2003Eligible) "IRS Revenue Procedure 2003-11 eligibility excludes the 2004 initiative.",
    row (vciReturns post p) "Required amendments covering every affected year report all sources without the transaction." ++
      row post "Include all offshore income. No deduction for abusive transaction costs or costs related to unreported offshore income."]
  let offshore := if post then [row (offshoreFinance p.requested)
    "Offshore cards or offshore arrangements relied on to avoid or evade income or franchise tax."] else []
  let rest := [
    row (p.taxesAndInterestPaid.any (duringVCI post)) "Full tax and interest paid during initiative.",
    row (vciPlan post p) "Authorized installment agreement with section 19521 interest." ++
      row post "Final installment must be due and paid by June 15, 2012." ++
      row (vciDefault post p) "Penalty waiver void. All tax, interest and penalties immediately due.",
    row late "FTB may assess a deficiency, penalties or pursue criminal action on this difference. Earlier waivers survive." ++
      [clause late False (.cents (p.correctTax - p.amendedTax))],
    row joined "FTB may inquire into the arrangements to improve administration. Full cooperation required." ++
      row (joined && p.failedFullCooperationOnInquiry) "Penalty waiver void and applicable penalties assessable."]
  ⟨src,first ++ offshore ++ rest⟩
def initiativeCase (post : Bool) : VoluntaryInitiative :=
  let d := vciLast post
  let x : InitiativeYear := ⟨⟨if post then 2010 else 2002,1,1⟩,listedArrangement,post,post,true,post,some d,true,false⟩
  ⟨10,d,true,!post,x,[],true,false,false,false,some d,none,false,false,60000,"19164",none,none,d,none,
    some (California.Statute.plusDays 1 (vciSnapshot post)),none,540000,540000⟩
theorem cost_disallowance_and_vci_exclusions :
    let a := initiativeCase false
    let b := initiativeCase true
    admittedVCI false a ∧ !vciWaives false a ∧ vciWaives false {a with preserveAppeal2004 := false} ∧
    !admittedVCI false {a with irsOffshore2003Eligible := true} ∧
    vciWaives true b ∧ !vciWaives true {b with penaltySection := "19777.5"} ∧
    !admittedVCI true {b with requested := {b.requested with deductedAbuseTransactionOrOmittedOffshoreCosts := true}} :=
    by decide +kernel
end TaxLaw.StateProcedureLaw
