import TaxLaw.PostponedDebt

namespace TaxLaw.Postponement
open Lean SourceReading
open California (Date)

structure Dispute where
  program : Program
  foundErroneouslyGranted : Bool
  aggrievedByAnyDenial : Bool
  contraryContext : Bool
  disclosureNecessaryForFTB : Bool
  disclosureNecessaryForController : Bool

def disputes (d : Dispute) := d.foundErroneouslyGranted || d.aggrievedByAnyDenial

def ordinaryLaw (d : Dispute) :=
  if !deferred d.program && disputes d && !d.contraryContext then [18501,19001,19201,19301] else []

def permitDisclosure (appealOfPostponement : Bool) (d : Dispute) :=
  d.disclosureNecessaryForController || (!appealOfPostponement && d.disclosureNecessaryForFTB)

def assistanceDispute : Article "CA:20645" :=
  ⟨applyAll (fun x => (ordinaryLaw x,"Claim treated as return",permitDisclosure false x))⟩
def postponementDispute : Article "CA:20645.1" :=
  ⟨direct (fun x : Dispute => deferred x.program && disputes x)
    (fun x => ("May appeal to Controller or designee",permitDisclosure true x))⟩

structure Delinquency where
  program : Program
  receivedWithin20622 : Bool
  wilfullyNeglectedPerfection : Bool
  costsInterestPenaltiesFeesCurrent : Nat
  controllerPaidCounty : Bool
  daysSincePayment : Nat
  moneyProvidedWithin30Days : Nat

def cancellationRule (z : Delinquency) :=
  deferred z.program && z.program != .cooperative && z.receivedWithin20622

structure Collection where
  cancel : Nat
  taxpayerMustSupply : Nat
  writtenNoticeOfPayment : Bool
  thirtyDayNoticeAndCollectorCopy : Bool
  mayReturnPaymentToDeny : Bool
  deriving DecidableEq

def cancellation (z : Delinquency) : Collection :=
  let costs := z.costsInterestPenaltiesFeesCurrent
  let neglect := z.wilfullyNeglectedPerfection
  ⟨if neglect then 0 else costs,if neglect then costs else 0,z.controllerPaidCounty,
   z.controllerPaidCounty && neglect,z.controllerPaidCounty && neglect &&
     z.daysSincePayment > 30 && z.moneyProvidedWithin30Days < costs⟩

def lateCharges : Article "CA:20645.5" := ⟨direct cancellationRule cancellation⟩

structure AppealYear where
  program : Program
  reversedDenial : Bool
  chargesForFiscalYear : Nat
  alreadyPaid : Nat
  resultingPenaltiesInterest : Nat

def afterReversal (z : AppealYear) :=
  (z.chargesForFiscalYear,min z.chargesForFiscalYear z.alreadyPaid,
    z.resultingPenaltiesInterest,"Controller notifies claimant in writing upon payment")

def reinstated : Article "CA:20645.6" :=
  ⟨direct (fun z : AppealYear => deferred z.program && z.reversedDenial) afterReversal⟩

theorem distinct_remedies (z : Delinquency) :
    cancellationRule {z with program := .cooperative} = false ∧
    (z.daysSincePayment ≤ 30 → (cancellation z).mayReturnPaymentToDeny = false) ∧
    (cancellation z).cancel + (cancellation z).taxpayerMustSupply = z.costsInterestPenaltiesFeesCurrent := by
  simp [cancellationRule,cancellation]; grind

structure Warrant where
  compensatedFullOrSubstantialPreparationOrEmployer : Bool
  onlyMechanicalOrFiduciary : Bool
  assistanceWarrantsIssuedToOthersAndNegotiated : Nat
  fullBank581DepositCount : Nat
  advance : Option Nat
  refund : Nat
  convicted : Bool

def prohibited (x : Warrant) := x.compensatedFullOrSubstantialPreparationOrEmployer &&
  !x.onlyMechanicalOrFiduciary && x.assistanceWarrantsIssuedToOthersAndNegotiated > 0 &&
  !x.advance.any (fun c => c ≥ x.refund)

def civilFine (x : Warrant) :=
  if prohibited x then 25000*(x.assistanceWarrantsIssuedToOthersAndNegotiated-x.fullBank581DepositCount)
  else 0

def civil : Article "CA:20645.7" := ⟨applyAll civilFine⟩
def misdemeanor : Article "CA:20645.9" :=
  ⟨direct prohibited (fun x => ("Misdemeanor under statutory conditions",
     if x.convicted then some (100000,1,"Maximum fine cents or imprisonment years, or both, plus costs")
     else none))⟩

theorem sufficient_advance (w : Warrant) (n : Nat) (paid : n ≥ w.refund) :
    prohibited {w with advance := some n} = false ∧
      civilFine {w with advance := some n} = 0 := by simp [prohibited,civilFine,paid]

def amendment (start : Nat) (enacted : Date) (special : Option Bool) :=
  special.getD (enacted.stamp < (Date.mk start 7 1).stamp)

def fiscalEffect : Article "CA:20646" :=
  ⟨direct (fun z : Program × Nat × Date × Option Bool => z.1 == .assistance && z.2.2.1.valid)
     (fun z => amendment z.2.1 z.2.2.1 z.2.2.2)⟩

end TaxLaw.Postponement
