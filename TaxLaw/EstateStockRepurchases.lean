import TaxLaw.RedemptionAgreements

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)
open CodeConstructionLaw (Plan Judgments readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive TransferAtDeath where
  | estate (gross allowable2053and2054 : Nat)
  | generationSkip (amountOfConcurrentTransfer tax2601 : Nat)
  deriving Repr, FromJson, ToJson
structure EstatePayment where
  day : Date
  dollars : Nat
  madeBeforeRedemptionIfSameDay : Bool := false
  deriving Repr, FromJson, ToJson
def beforeEstateDistribution (d : Date) (p : EstatePayment) :=
  p.day.stamp < d.stamp || (p.day.stamp == d.stamp && p.madeBeforeRedemptionIfSameDay)

structure EstateDistribution where
  deathOrTransfer : Date
  on : Date
  event : TransferAtDeath
  successorByReferenceBasis : Bool
  redeemedOrOldCompany : Payout.CompanyValue
  otherCompanies : List Payout.CompanyValue
  deathTaxesWithInterestExcluding2601AlreadyInEvent : Nat
  funeralAndAdministration2053or2106 : Nat
  interestReductionIncludingBindingContribution : Nat
  priorChargeableRedemptionsIncluding302 : List EstatePayment
  paymentsOfTaxesAndExpenses : List EstatePayment
  ordinaryAssessment6501aOnly : Date
  finalDecisionOnTimelyPetition : Option Date
  final6166Installment : Option Date
  distributed : Nat
  inclusionTimingStockValuationAndChargeHistoryVerified : Bool
  deriving Repr, FromJson, ToJson
def estateAmounts : TransferAtDeath → Nat × Nat × Nat
  | .estate gross costs => (gross,costs,0)
  | .generationSkip amount charge => (amount,0,charge)
def dollarsPaid (ps : List EstatePayment) := (ps.map (·.dollars)).sum
def executorFacts (x : EstateDistribution) : Payout.Executor :=
  let (value,expenses,gst) := estateAmounts x.event
  let taxed := x.deathTaxesWithInterestExcluding2601AlreadyInEvent+gst
  let before := beforeEstateDistribution x.on
  let endDate := ISO.afterMonths x.on 12
  let paid := dollarsPaid (x.paymentsOfTaxesAndExpenses.filter before)
  let following := dollarsPaid (x.paymentsOfTaxesAndExpenses.filter
    (fun p => !before p && p.day.stamp < endDate.stamp))
  let count := fun d => civilDay d - civilDay x.deathOrTransfer
  ⟨x.redeemedOrOldCompany,x.otherCompanies,value,expenses,taxed,x.funeralAndAdministration2053or2106,
   dollarsPaid x.priorChargeableRedemptionsIncluding302,x.interestReductionIncludingBindingContribution,
   x.distributed,count x.on,count x.ordinaryAssessment6501aOnly,
   x.finalDecisionOnTimelyPetition.map count,x.final6166Installment.map count,
   count (ISO.afterMonths x.deathOrTransfer 48),taxed+x.funeralAndAdministration2053or2106-paid,following,
   x.inclusionTimingStockValuationAndChargeHistoryVerified⟩
def validEstateTiming (x : EstateDistribution) :=
  let supported := fun (d : Date) => d.valid && x.deathOrTransfer.stamp ≤ d.stamp
  let e := executorFacts x
  x.deathOrTransfer.valid && supported x.on && x.on.valid2025 &&
    (ISO.afterMonths x.deathOrTransfer 48).valid && (ISO.afterMonths x.on 12).valid &&
    supported x.ordinaryAssessment6501aOnly &&
    x.finalDecisionOnTimelyPetition.all supported && x.final6166Installment.all supported &&
    x.priorChargeableRedemptionsIncluding302.all (fun r => supported r.day && beforeEstateDistribution x.on r) &&
    x.paymentsOfTaxesAndExpenses.all (fun p => supported p.day) &&
    dollarsPaid x.paymentsOfTaxesAndExpenses ≤ e.deathTaxesIncludingInterest+e.deductibleFuneralAndAdministration
def estatePayment303 (x : EstateDistribution) :=
  if validEstateTiming x then (Payout.estateRedemption (executorFacts x)).toOption else none
def reachesEstate (one day : Nat) : EstateDistribution :=
  let e := Payout.testEstate one
  ⟨⟨2021,7,1⟩,⟨2025,7,day⟩,.estate 11000000 1000000,true,e.redeemedCompany,e.additionalCompanies,
   290000,30000,290000,[⟨⟨2024,5,1⟩,20000,false⟩],
   [⟨⟨2025,6,1⟩,170000,false⟩,⟨⟨2026,7,1⟩,100000,false⟩],
   ⟨2025,4,1⟩,none,some ⟨2026,7,1⟩,300000,true⟩
theorem annual_and_valuation_boundaries :
    (estatePayment303 (reachesEstate 0 1)).map (·.asExchange303) = some 0 ∧
    (estatePayment303 (reachesEstate 1 1)).map (·.asExchange303) = some 290000 ∧
    (estatePayment303 (reachesEstate 1 2)).map (·.asExchange303) = some 100000 ∧
    (estatePayment303 {reachesEstate 1 2 with final6166Installment := none}).map (·.asExchange303) = some 0 :=
  by decide +kernel
theorem no_repeated_use_of_estate_cap (x : EstateDistribution) :
    let e := executorFacts x
    Payout.afterDeath e ≤
      e.deathTaxesIncludingInterest+e.deductibleFuneralAndAdministration-
        dollarsPaid x.priorChargeableRedemptionsIncluding302 := by
  have bounded (e : Payout.Executor) :
      Payout.afterDeath e ≤ e.deathTaxesIncludingInterest+e.deductibleFuneralAndAdministration-e.alreadyCounted := by
    simp only [Payout.afterDeath,Payout.residual]
    split
    · split <;> omega
    · omega
  exact bounded _

def estateRows (x : EstateDistribution) : List Finding :=
  let r := estatePayment303 x
  let ok := r.isSome
  let e := executorFacts x
  let later := ok && e.distributedDay > e.fourthAnniversaryDay
  let old := ok && x.successorByReferenceBasis
  let skip := ok && match x.event with | .generationSkip .. => true | _ => false
  let pay := amountIf ok
  [pay (Payout.residual e) ++ instructionIf ok
      "Consume the aggregate ceiling in chronological order, including earlier §302 exchanges." ++
      reviewIf (!ok) "Verify stock values, included interests, liabilities, payment priority, taxes and legal deadlines.",
   pay e.deathTaxesIncludingInterest,pay e.deductibleFuneralAndAdministration,
   optionalAmount (r.map (·.asExchange303)),dateIf ok x.deathOrTransfer,
   dateIf ok (California.Statute.plusDays 90 x.ordinaryAssessment6501aOnly),
   optionalDate (x.finalDecisionOnTimelyPetition.map (California.Statute.plusDays 60)),
   optionalDate x.final6166Installment,
   pay (Payout.concentration e) ++ instructionIf (ok && 20*Payout.concentration e > 7*(e.estate-e.deductions2053and2054))
     "Exceeds 35% of the adjusted estate.",
   pay e.estate,pay e.deductions2053and2054,
   instructionIf (ok && Payout.mergeable e.redeemedCompany)
     "Combine issuers meeting 20%. Count the spouse's specified co-owned property only toward that entry threshold.",
   pay e.reducesThisInterest,amountIf later (min e.unpaidImmediatelyBefore e.paidFollowingYear),
   amountIf later e.unpaidImmediatelyBefore,amountIf later e.paidFollowingYear,
   instructionIf old "Successor shares.",
   instructionIf old "Basis determined by reference to predecessor shares.",
   amountIf old e.redeemedCompany.included,
   instructionIf (old && Payout.afterDeath e > 0) "Predecessor would qualify.",
   amountIf old (Payout.afterDeath e),
   instructionIf skip "Generation-skipping transfer concurrent with and caused by death.",
   amountIf skip e.redeemedCompany.included,amountIf skip (estateAmounts x.event).2.2,
   dateIf skip x.deathOrTransfer,amountIf skip e.estate]
inductive EstateStock where
  | death303 (x : EstateDistribution)
  deriving Repr, FromJson, ToJson
def estateStockPlan : EstateStock → Plan Effect
  | .death303 x => ⟨"US:303",estateRows x⟩
abbrev estateSharesRule := readPlan estateStockPlan
theorem estateShares_cases (k : String) (q : EstateStock) (r : Judgments Effect) :
    resolve (estateSharesRule k) q = some r ↔ permits (estateSharesRule k) q r :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
