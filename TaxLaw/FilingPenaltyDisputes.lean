import TaxLaw.BankruptcyExclusion
import TaxLaw.SmallTender
import TaxLaw.AmnestyApplications
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure Title11Default where
  additionSection : Nat
  lateTaxPayment : Bool
  defaultOn : Date
  petitionFiled : Date
  lastPendingDay : Option Date
  failureUnderAdministrativeFundsInsufficiencyOrder : Bool
  incurredByEstate : Bool
  debtorTaxIncurred : Option Date
  reliefOrder : Date
  involuntaryTrusteeAppointed : Option Date
  filingDueWithExtensions : Date
  additionDate : Date
  withheldOrCollectedFromOthersForCalifornia : Bool
  deriving Repr, ToJson, FromJson
def title11Test (p : Title11Default) : Preparers.Bankrupt :=
  ⟨withinProgram p.petitionFiled (p.lastPendingDay.getD p.defaultOn) p.defaultOn,
    p.withheldOrCollectedFromOthersForCalifornia,
    p.incurredByEstate && p.failureUnderAdministrativeFundsInsufficiencyOrder,p.debtorTaxIncurred,p.petitionFiled,
    Procedure.earlier p.reliefOrder p.involuntaryTrusteeAppointed,p.filingDueWithExtensions,p.additionDate⟩
def bankruptcyStopsAddition (p : Title11Default) :=
  let q := title11Test p
  [19132,19136,19142].contains p.additionSection && p.lateTaxPayment && Preparers.barred q &&
    (q.estateTaxIncurredWithCourtInsufficientFundsOrder ||
      (p.reliefOrder.valid && p.involuntaryTrusteeAppointed.all Date.valid && p.debtorTaxIncurred.all Date.valid &&
       p.filingDueWithExtensions.valid && p.additionDate.valid))
def title11DefaultRows (src : String) (p : Title11Default) : Plan Effect :=
  let q := title11Test p
  let prevent := bankruptcyStopsAddition p
  let debtor := prevent && !q.estateTaxIncurredWithCourtInsufficientFundsOrder
  let row := directRow
  ⟨src,[row prevent "No specified addition for the covered late tax payment while the Title 11 case is pending.",
    row (prevent && q.estateTaxIncurredWithCourtInsufficientFundsOrder) "Estate tax and court order finding probable insufficiency for administrative expenses.",
    row debtor "Debtor tax and petition timing tests met.",
    row debtor "Tax incurred before the earlier relief order or involuntary trustee appointment.",
    row (debtor && p.petitionFiled.stamp < p.filingDueWithExtensions.stamp) "Petition before extended return deadline.",
    row (debtor && p.additionDate.stamp ≥ p.petitionFiled.stamp) "Addition date on or after petition.",
    row p.withheldOrCollectedFromOthersForCalifornia "Withheld or collected funds owed to California excluded."]⟩
def bankruptcyLateEstimate : Title11Default :=
  ⟨19136,true,⟨2025,9,15⟩,⟨2025,8,10⟩,none,false,false,some ⟨2025,8,9⟩,
    ⟨2025,8,14⟩,some ⟨2025,8,10⟩,⟨2026,4,15⟩,⟨2026,4,15⟩,false⟩
theorem title11_trustee_date_and_trust_funds :
    let q := bankruptcyLateEstimate
    bankruptcyStopsAddition q ∧ !bankruptcyStopsAddition {q with debtorTaxIncurred := some ⟨2025,8,10⟩} ∧
      !bankruptcyStopsAddition {q with withheldOrCollectedFromOthersForCalifornia := true} := by decide +kernel

-- Reuse SmallTender. Both amounts in the adapter have the same units,
-- so the strict and inclusive comparisons also work on cents.
structure TaxPenaltyContest where
  sectionNumber : Nat
  asOf : Date
  demand : Date
  assessedCents : Nat
  tenderCents : Nat
  tenderDay : Date
  claimedThatTender : Date
  denial : Option Date
  properSuperiorCourtSuit : Option Date
  finalResolution : Bool
  deriving Repr, ToJson, FromJson
def tenderDispute (q : TaxPenaltyContest) : Preparers.Dispute :=
  let role := if q.sectionNumber == 19166 then .preparer else if q.sectionNumber == 19177 then .promoter
    else if q.sectionNumber == 19178 then .assisting else .frivolous
  ⟨role,q.asOf,q.demand,q.assessedCents,q.tenderCents,q.tenderDay,q.claimedThatTender,q.denial,
    q.properSuperiorCourtSuit,q.finalResolution⟩
def penaltyStay (q : TaxPenaltyContest) :=
  let d := tenderDispute q
  (Preparers.dispute d).isOk && Preparers.enacted d
def partialPaymentRows (active : Bool) (q : TaxPenaltyContest) :=
  let d := tenderDispute q
  let begun := active && (Preparers.dispute d).isOk && Preparers.startStay d
  let stay := active && penaltyStay q
  let last := Preparers.lastSuit d
  [directRow stay "Levy and judicial collection of the remainder barred. Superior court may enjoin commencement despite section 19381. Counterclaim permitted." ++
     [clause active False (.deadline (Preparers.thirtyAfter q.demand)),
      clause active False (.cents ((15*q.assessedCents+99)/100)),
      clause (active && !(Preparers.dispute d).isOk) False (.review "Check tender amounts, claim and dates.")],
   directRow begun "Superior court suit deadline. Protection ends the following day without timely suit, otherwise at final resolution." ++
     [clause begun False (.deadline last)],
   directRow stay "Suspend the section 19371 collection limitation while the bar is in force."]
def abusivePenaltyReviewRows (src : String) (q : TaxPenaltyContest) : Plan Effect :=
  let applies := [19177,19178,19179].contains q.sectionNumber
  ⟨src,[directRow applies "FTB bears the burden on penalty liability.",
    directRow applies "Sections 19041 through 19049 do not apply to assessment or collection."] ++
      partialPaymentRows (applies && q.sectionNumber != 19179) q⟩
def disputedPromotion : TaxPenaltyContest :=
  ⟨19177,⟨2025,12,2⟩,⟨2025,3,31⟩,25001,3751,⟨2025,4,30⟩,⟨2025,4,30⟩,
   some ⟨2025,7,1⟩,some ⟨2025,7,31⟩,false⟩
theorem tender_cents_and_deadline :
    let q := disputedPromotion
    penaltyStay q ∧ !penaltyStay {q with tenderCents := 3750} ∧
    !penaltyStay {q with properSuperiorCourtSuit := some ⟨2025,8,1⟩} ∧
    !penaltyStay {q with sectionNumber := 19179} := by decide +kernel
end TaxLaw.StateProcedureLaw
