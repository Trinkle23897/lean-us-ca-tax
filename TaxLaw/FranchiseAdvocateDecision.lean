import TaxLaw.TaxpayerSafeguards
import TaxLaw.KatzHarris

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

-- §21004(c)(3)(A)(iii) substitutes the start date of the adjustment
-- in §19442(b)(3)(B), but does not rewrite the June 2003 index date.
-- Use the published adjusted CCPI series and the year of last increase.
structure AnnualIndex where
  lastIncreaseYear : Option Nat
  previousCapDollars : Nat
  fromJuneYear : Nat
  fromJuneIndex : Nat
  toJuneYear : Nat
  toJuneIndex : Nat
  deriving Repr, ToJson, FromJson

def indexStart (a : AnnualIndex) := max 2003 (a.lastIncreaseYear.getD 0 - 1)
def capFromIndex (year : Nat) (a : AnnualIndex) : Option Nat := do
  guard (a.lastIncreaseYear.all (· < year) &&
    a.previousCapDollars ≥ 10000 && a.previousCapDollars % 100 == 0 &&
    (year != 2017 || a.previousCapDollars == 10000) &&
    a.fromJuneYear == indexStart a && a.toJuneYear + 1 == year &&
    a.fromJuneIndex > 0 && a.toJuneIndex ≥ a.fromJuneIndex)
  let hundreds := (a.previousCapDollars*a.toJuneIndex+50*a.fromJuneIndex)/(100*a.fromJuneIndex)
  return hundreds*10000

-- An official annual figure can be used directly. If both are supplied
-- the reconstructed and official values must agree.
def advocateLimit (year : Nat) (officialDollars : Option Nat) (a : Option AnnualIndex) : Option Nat := do
  if year < 2016 then return 0
  if year == 2016 then return 1000000
  match officialDollars with
  | none => a.bind (capFromIndex year)
  | some dollars =>
    guard (dollars ≥ 10000 && dollars % 100 == 0 &&
      a.all (fun i => capFromIndex year i == some (dollars*100)))
    return dollars*100

theorem index_rounds_to_hundreds :
    let a : AnnualIndex := ⟨some 2023,12000,2022,300,2024,304⟩
    advocateLimit 2025 none (some a) = some 1220000 ∧
    advocateLimit 2025 (some 12100) (some a) = none ∧
    advocateLimit 2025 none none = none := by decide +kernel

inductive BoardError where
  | erroneousProcessingAction | erroneousProcessingOmission
  | unreasonableBoardDelay | erroneousWrittenAdvice | other
  deriving Repr, ToJson, FromJson, DecidableEq
structure AdvocateReview where
  stay : TaxStay
  decision : Date
  error : BoardError
  processingFiledDocumentsOrPayments : Bool
  writingWithin21012 : Bool
  significantTaxpayerContribution : Bool
  otherStatutoryOrAdministrativeRelief : Bool
  assessedPenaltyAttributableCents : Nat
  assessedFeeAttributableCents : Nat
  assessedAdditionAttributableCents : Nat
  assessedInterestAttributableCents : Nat
  priorReliefForSameTaxpayerAndTaxYearCents : Nat
  publishedAnnualCapDollars : Option Nat
  annualIndex : Option AnnualIndex
  granted : Bool
  basisDateDeterminedByBoard : Option Date
  lastDayForClaimIncludingExtensions : Option Date
  deriving Repr, ToJson, FromJson
def errorOrigin (a : AdvocateReview) : TraderRights.Origin :=
  match a.error with
  | .erroneousProcessingAction | .erroneousProcessingOmission =>
    if a.processingFiledDocumentsOrPayments then .filingOrPaymentProcessingError else .other
  | .unreasonableBoardDelay => .unreasonableBoardDelay
  | .erroneousWrittenAdvice =>
    if a.writingWithin21012 then .other else .erroneousWritingOutside21012
  | .other => .other
def eligibleAdditions (a : AdvocateReview) :=
  a.assessedPenaltyAttributableCents + a.assessedFeeAttributableCents +
    a.assessedAdditionAttributableCents + a.assessedInterestAttributableCents
def annualCap (a : AdvocateReview) :=
  advocateLimit a.decision.year a.publishedAnnualCapDollars a.annualIndex
def abatement (a : AdvocateReview) : Option Nat := do
  guard a.decision.valid
  if errorOrigin a == .other || a.significantTaxpayerContribution ||
      a.otherStatutoryOrAdministrativeRelief || eligibleAdditions a == 0 then return 0
  let cap ← annualCap a
  let s := a.stay
  return TraderRights.additional
    ⟨⟨shouldIntervene s,pendingDays s,s.period.afterLast,continuingCharges s⟩,
      a.decision.year,errorOrigin a,a.significantTaxpayerContribution,
      a.otherStatutoryOrAdministrativeRelief,eligibleAdditions a,cap,
      a.priorReliefForSameTaxpayerAndTaxYearCents⟩

def submitForConcurrence (a : AdvocateReview) := (abatement a).any (· > 50000)
def refundWindowAtBasis (a : AdvocateReview) : Option Bool := do
  let d ← a.basisDateDeterminedByBoard
  let last ← a.lastDayForClaimIncludingExtensions
  guard (d.valid && last.valid && d.stamp ≤ a.decision.stamp)
  return d.stamp ≤ last.stamp

def advocateExample (penalty : Nat) : AdvocateReview :=
  ⟨overlappingStay,⟨2016,12,5⟩,.unreasonableBoardDelay,false,false,false,
    false,penalty,0,0,0,900000,none,none,true,some ⟨2016,10,8⟩,some ⟨2016,10,8⟩⟩

theorem cumulative_cap_and_concurrence :
    abatement (advocateExample 300000) = some 100000 ∧
    submitForConcurrence (advocateExample 50000) = false ∧
    submitForConcurrence (advocateExample 50001) := by decide +kernel
theorem refund_clock_checked_at_basis :
    let a := advocateExample 200
    refundWindowAtBasis a = some true ∧
    refundWindowAtBasis {a with lastDayForClaimIncludingExtensions := some ⟨2016,10,7⟩} = some false ∧
    abatement {a with error := .erroneousWrittenAdvice, writingWithin21012 := true} = some 0 := by
  decide +kernel

def franchiseAdvocateRows (src : String) (a : AdvocateReview) : Plan Effect :=
  let s := a.stay
  let inForce := a.decision.valid && a.decision.year ≥ 2016
  let cap := annualCap a
  let credit := abatement a
  let eligible := credit.any (· > 0)
  let granted := inForce && a.granted
  let publicRecord (item : String) := [clause granted False (Effect.instruction ("Public record must include " ++ item))]
  ⟨src,[
    [clause True False (.instruction "Establish the Advocate, reporting directly to the executive officer."),
     clause s.complaintOrProblem False (.instruction "Advocate or designee coordinates resolution, including complaints of treatment.")],
    [clause (shouldIntervene s) False (.instruction "Give highest priority to prompt review and action, including a stay."),
     clause (s.actualStay.isSome && stayDates s) False (.days (pendingDays s)),
     clause (s.actualStay.isSome && stayDates s) False (.cents (continuingCharges s)),
     clause (!stayDates s) False (.review "Verify the stay and limitation period.")],
    [clause eligible False (.instruction "Advocate shall abate the attributable assessments in coordination with Chief Counsel."),
     clause eligible False (.cents (credit.getD 0)),
     clause (credit.isNone || (granted && !eligible)) False (.review "Check decision date, grounds, annual limit and any grant.")],
    [clause (inForce ∧ errorOrigin a = .filingOrPaymentProcessingError) False (.instruction "Processing action or omission is a statutory basis.")],
    [clause (inForce ∧ errorOrigin a = .unreasonableBoardDelay) False (.instruction "Board delay is a statutory basis.")],
    [clause (inForce ∧ a.error = .erroneousWrittenAdvice) a.writingWithin21012 (.instruction "Written error is a statutory basis.")],
    [clause (inForce && (a.significantTaxpayerContribution || a.otherStatutoryOrAdministrativeRelief)) False
       (.instruction "Deny this route if significant fault or other relief under this part or Part 10, 10.2 or 11, including administrative relief.")],
    [clause (submitForConcurrence a) False (.instruction "Submit the grant to the executive officer for concurrence.")],
    [clause (inForce && cap.isSome) False (.cents (cap.getD 0 - a.priorReliefForSameTaxpayerAndTaxYearCents))],
    [clause (inForce && a.decision.year ≥ 2017) False (.instruction "Recompute annually as in §19442(b)(3)(B), beginning 2017."),
     clause (inForce && cap.isNone) False (.review "Verify official cap or CCPI years, base and rate.")],
    [clause granted False (.instruction "Notify the board itself and retain a public record in its executive officer's office for at least one year."),
     clause granted False (.deadline (Procedure.months a.decision 12))],
    publicRecord "the taxpayer's name.",
    publicRecord "the total amount involved.",
    publicRecord "the amount payable or refundable due to the error or delay.",
    publicRecord "why relief was warranted.",
    [clause (granted && eligible && refundWindowAtBasis a == some true) False (.instruction "Refund permitted to the extent due."),
     clause (granted && refundWindowAtBasis a == some false) False (.instruction "Refund barred despite abatement."),
     clause (granted && (refundWindowAtBasis a).isNone) False (.review "Obtain the FTB basis date and refund claim cutoff.")],
    [clause True False (.instruction "No other entity may participate in granting or denying this relief.")],
    [clause inForce False (.instruction "Determinations under (c)(1) are final against administrative and judicial review.")],
    [clause (a.decision.valid && a.decision.year ≥ 2013) False (.instruction "2012 chapter 349 section 1 amendments operative.")],
    [clause inForce False (.instruction "Apply the amendments operative January 1, 2016.")]]⟩

end TaxLaw.StateProcedureLaw
