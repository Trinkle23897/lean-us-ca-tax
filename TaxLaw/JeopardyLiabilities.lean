import TaxLaw.UrgentRedetermination
import TaxLaw.PaymentAtFinality
import TaxLaw.HazardousFeeArrears
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

inductive ImperiledAmount where
  | tax | taxRequiredToBeCollected | determination | fee | otherStateDebt | outside
  deriving Repr, DecidableEq, ToJson, FromJson
def urgentChargeIncluded (basis : String) (kind : ImperiledAmount) : Bool :=
  match basis with
  | "6481" => kind != .outside
  | "38411" => [ImperiledAmount.tax,.taxRequiredToBeCollected,.determination].contains kind
  | "45201" | "46201" | "50113" | "55061" => kind == .fee
  | _ => kind == .tax
def combinedJeopardyRule (basis : String) :=
  ["32271","43201","45201","46201","50113","55061"].contains basis
structure JeopardyBill where
  debt : BalanceAtFinality
  kind : ImperiledAmount
  underThisPart : Bool
  agencyBelievesCollectionEndangeredByDelay : Bool
  issued : Option Date
  /-- Tax, fee or collected tax only. The tax need not be the whole
      assessment for timber or sales and use tax. -/
  subjectPrincipalCents : Nat
  /-- For §60361.5 this is the day on which the backup tax applies. -/
  originalTaxDue : Option Date
  /-- Monthly (motor) or reporting (diesel) period to which the
      principal belongs. Split across periods before calculating. -/
  fuelPeriodEnd : Option Date
  hazardFeeUnder : String
  rates : Observations
  deriving Repr, ToJson, FromJson
def urgentAssessmentRequired (basis : String) (q : JeopardyBill) :=
  q.underThisPart && urgentChargeIncluded basis q.kind &&
    q.agencyBelievesCollectionEndangeredByDelay && q.debt.principalCents > 0
def urgentCutoff (src basis : String) (q : JeopardyBill) : Option Date := do
  let x := q.debt
  let p := x.proceeding
  let d ← q.issued
  guard (q.underThisPart && shortRuleApplies src basis p && d.valid &&
     d.stamp ≤ p.served.day.stamp && p.served.day.stamp ≤ x.asOf.stamp && x.asOf.valid)
  petitionLimit basis p
def urgentDefault (src basis : String) (q : JeopardyBill) : Option Bool := do
  let x := q.debt
  let last ← urgentCutoff src basis q
  guard (last.stamp < x.asOf.stamp && x.proceeding.filed.all Date.valid &&
    !x.proceeding.otherTimelyPetition && !toWasteDirector basis x.proceeding)
  let (principal, charges) ← unpaidAt x last
  -- CDTFA Audit Manual 0504.20 requires BOTH nonpayment and absence of
  -- a valid timely petition. Flag the disjunctive wording separately.
  return principal + charges > 0 && !timelyProperPetition basis x.proceeding
def urgentPrincipal (q : JeopardyBill) : Option (List PaymentPortion) := do
  let x := q.debt
  let paid := (x.payments.map CreditedPayment.principalCents).sum
  guard (q.subjectPrincipalCents ≤ x.principalCents && paid ≤ x.principalCents &&
      x.payments.all (fun p => p.day.valid))
  if q.subjectPrincipalCents == 0 then return []
  -- Partial payments of mixed tax and nontax principal need allocation.
  guard (paid == 0 || q.subjectPrincipalCents == x.principalCents)
  let credited := x.payments.map (fun p => PaymentPortion.mk p.principalCents (some p.day))
  return ⟨q.subjectPrincipalCents-paid,none⟩ :: credited
def urgentInterestFrom (basis : String) (q : JeopardyBill) : Option Date := do
  if basis == "60310" || basis == "7670" then
    let period ← if basis == "60310" && q.debt.proceeding.originalSection == "60361.5"
      then q.originalTaxDue else q.fuelPeriodEnd
    guard period.valid
    return Procedure.monthEndAfter period 1
  let d ← q.originalTaxDue
  guard d.valid
  return d
def urgentInterest (basis : String) (q : JeopardyBill) : Option Nat := do
  let portions ← urgentPrincipal q
  let start ← urgentInterestFrom basis q
  interestOnPortions start q.debt.asOf portions q.rates
def urgentPenaltyLaw (basis : String) (q : JeopardyBill) :=
  match basis with
  | "6481" => "6591" | "38411" => "38451" | "30201" => "30281" | "8776" => "8876"
  | "7670" => "7713" | "60310" => "60355" | "32271" => "32252" | "45201" => "45153"
  | "46201" => "46154" | "50113" => "50112" | "55061" => "55042"
  | "43201" => if q.originalTaxDue.any (fun d => handlingLateVersion q.hazardFeeUnder d q.debt.asOf)
                  then "43155.01" else "43155"
  | _ => ""
def urgentPenalty (src basis : String) (q : JeopardyBill) : Option Nat := do
  let trigger ← urgentDefault src basis q
  if !trigger then return 0
  let portions ← urgentPrincipal q
  let last ← urgentCutoff src basis q
  let unpaid := latePortions last q.debt.asOf portions
  if basis == "43201" then
    let due ← q.originalTaxDue
    guard (due.valid && !q.hazardFeeUnder.isEmpty)
    if handlingLateVersion q.hazardFeeUnder due q.debt.asOf then
      let charge (rate : Nat) := Merchants.nearest
         (portionAmount (unpaid.filter (fun p => generationPercent (daysOverdue due q.debt.asOf p.paid) == rate))) rate
      return min (portionAmount unpaid) (([10,25,50,100].map charge).sum)
  return Procedure.penaltyTen (portionAmount unpaid)
def immediateRequirement (basis : String) (q : JeopardyBill) :=
  let special := basis == "38411" || basis == "6481"
  let power := urgentAssessmentRequired basis q
  let issuer := if basis == "43201" then "CDTFA" else "Board"
  let issued := q.underThisPart && jeopardySection basis == some q.debt.proceeding.originalSection &&
                q.issued.any (fun d => d.valid && q.debt.asOf.valid && d.stamp ≤ q.debt.asOf.stamp)
  [clause power False (Effect.instruction (issuer ++ " must determine the amount at once and note the jeopardy finding.")),
   clause (power && special) False
     (.instruction (if basis == "6481" then "Include required collections and other covered liabilities to the state."
          else "Determine the timber tax or required collections endangered by delay.")),
   clause issued False (.instruction "Determined amount immediately due and payable."),
   clause issued False (.deadline (q.issued.getD q.debt.asOf)),
   clause issued False (.cents q.debt.principalCents)]
def urgentFinalTerms (src basis : String) (q : JeopardyBill) :=
  let d := urgentCutoff src basis q
  let x := q.debt
  let p := x.proceeding
  let passed := d.any (fun last => last.stamp < x.asOf.stamp)
  let decision := urgentDefault src basis q
  let defaulted := decision == some true
  let amounts := d.bind (unpaidAt x)
  let paid := amounts == some (0,0)
  let petition := timelyProperPetition basis p
  let penalty := urgentPenalty src basis q
  let law := urgentPenaltyLaw basis q
  let interest := urgentInterest basis q
  let specified := Procedure.penaltyTen q.subjectPrincipalCents
  let stamped := src == "30174"
  let finalStamp := if stamped then redeterminationFinal basis p else none
  [clause (q.underThisPart && q.issued.isSome && shortRuleApplies src basis p) False
     (Effect.instruction "Check full payment or a proper petition with the required security within ten days after service."),
   clause d.isSome False (.deadline (d.getD x.asOf)),
   clause ((passed && decision.isNone) ||
     (q.underThisPart && q.issued.isSome && shortRuleApplies src basis p && d.isNone)) False
       (.review "Check issuance, notice, payments, petitions, dates and security."),
   clause defaulted False (.instruction "Unpaid determination became final at the expiration of the ten-day period."),
   clause (passed && combinedJeopardyRule basis && amounts.isSome && paid != petition) False
     (.review "The text describes nonpayment or absence of a petition. Check finality separately. Audit Manual 0504.20 imposes the delinquency penalty when both safeguards are absent."),
   clause (passed && petitionWithinTime basis p && !petition) False
     (.review "Check filing validity, security, waste classification or separately available remedies."),
   clause (stamped && d.isSome) False (.instruction "The stamp determination is payable at finality. Apply §30171 interest exclusive of interest and penalties."),
   clause (stamped && d.isSome && finalStamp.isSome) False (.deadline (finalStamp.getD x.asOf)),
   clause (defaulted && !stamped) False
     (.instruction ("Attach the delinquency penalty under §" ++ law ++ " and the applicable interest. Reconcile other penalties subject to the same cap.")),
   clause (defaulted && !stamped && penalty.isSome) False (.cents (penalty.getD 0)),
   clause (defaulted && !stamped && law != "43155.01" && penalty.any (· != specified)) False
     (.review "Compare the unpaid tax base and the full amount specified before assessing a partial-payment penalty."),
   clause (defaulted && !stamped && penalty.isNone) False (.review "Verify the covered tax, fee program, due date and allocation to principal."),
   clause ((defaulted || (stamped && d.isSome)) && interest.isSome) False (.cents (interest.getD 0)),
   clause ((defaulted || (stamped && d.isSome)) && (interest.isNone || x.interestInDeterminationCents > 0)) False
     (.review "Verify the original liability date, covered principal, billing periods and rates. Reconcile interest already assessed."),
   clause (defaulted && (basis == "60310" || basis == "7670")) False
     (.instruction (if p.originalSection == "60361.5" then "Use Article 5 starting at §60350, and §60361.5(a) for backup-tax interest."
                    else if basis == "60310" then "Use Article 5 starting at §60350, and §60339 for jeopardy interest."
                     else "Use Article 6 starting at §7710, and §7706 for interest."))]
def acceleratedAssessmentRows (src basis : String) (q : JeopardyBill) : Plan Effect :=
  ⟨src,[immediateRequirement basis q ++
    if combinedJeopardyRule basis then urgentFinalTerms src basis q else []]⟩
def acceleratedPaymentRows (src basis : String) (q : JeopardyBill) : Plan Effect :=
  ⟨src,[urgentFinalTerms src basis q]⟩
def urgentDebtExample (basis origin : String) : JeopardyBill :=
  let p := {shortExample basis origin with
       filed := none, security := none, orderIssued := none, orderNotice := none}
  let x := {debtExample basis with
    proceeding := p, principalCents := 120000,interestInDeterminationCents := 0,penaltiesInDeterminationCents := 0
    payments := [], asOf := ⟨2025,4,26⟩}
  let charge := if ["45201","46201","50113","55061"].contains basis then ImperiledAmount.fee else .tax
  ⟨x,charge,true,true,some ⟨2025,4,14⟩,120000,some ⟨2025,3,31⟩,some ⟨2025,2,28⟩,"25205.5",ordinaryObservations⟩
theorem emergency_finality_and_principal :
    let q := urgentDebtExample "6481" "6536"
    let paid := {q with debt := {q.debt with payments := [⟨⟨2025,4,25⟩,120000,0⟩]}}
    let secured := {q with debt := {q.debt with proceeding := urgentExample "6481"}}
    urgentPenalty "6537" "6481" q = some 12000 ∧
    urgentPenalty "6537" "6481" paid = some 0 ∧ urgentDefault "6537" "6481" secured = some false ∧
    urgentPenalty "6537" "6481" {q with subjectPrincipalCents := 0,kind := .otherStateDebt} = some 0 :=
  by decide +kernel
theorem fee_classification_and_fuel_period :
    let q := urgentDebtExample "43201" "43350"
    let day31 := {q with debt := {q.debt with asOf := ⟨2025,5,1⟩}}
    urgentPenalty "43350" "43201" day31 = some 30000 ∧
    urgentPenalty "43350" "43201" {day31 with hazardFeeUnder := "25205.6"} = some 12000 ∧
    urgentInterestFrom "7670" q = some ⟨2025,3,31⟩ ∧
    urgentInterestFrom "60310" (urgentDebtExample "60310" "60361.5") = some ⟨2025,4,30⟩ ∧
    !urgentChargeIncluded "38411" .otherStateDebt ∧ urgentChargeIncluded "6481" .otherStateDebt :=
  by decide +kernel
end TaxLaw.StateProcedureLaw
