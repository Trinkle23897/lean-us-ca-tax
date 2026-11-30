import TaxLaw.DeferralBalances

namespace TaxLaw.Postponement
open Lean
deriving instance Repr, ToJson, FromJson for Dispute, Delinquency, AppealYear, Warrant
end TaxLaw.Postponement

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw Postponement
open California (Date)

def homeFormRows (p : Program) : List EstimateLine :=
  [taxLine true (agency p ++ " supplies forms statewide on request. Require a written declaration under penalty of perjury and prescribed information.")]
def extendHomeRows (x : Program × Nat × Bool × Date) : List EstimateLine :=
  [quarterDate (deferred x.1 && extension x.2.1 x.2.2.1 x.2.2.2) x.2.2.2]
def ftbHomeRows (expressOverride : Bool) : List EstimateLine :=
  [taxUnless true expressOverride "FTB administers and enforces under §19501 powers."]
def denyHomeRows (x : Bool × Bool) : List EstimateLine :=
  [taxLine (shortfall x.1 x.2) "Disallow assistance or postponement."]
def excessiveHomeRows (x : Nat × Nat × Bool) : List EstimateLine :=
  let amount := x.1-x.2.1
  [installmentLine (amount > 0) amount ++
   taxLine (amount > 0 && x.2.2) "Arithmetic excess is excluded without a fraud finding."]
def noClaimantInterest (paid : Nat) : List EstimateLine :=
  [installmentLine (paid > 0) 0]
def appealRows (ptp : Bool) (x : Dispute) : List EstimateLine :=
  let applies := deferred x.program == ptp && disputes x
  [taxLine (applies && ptp) "Appeal to the Controller or designee." ++
   taxUnless (applies && !ptp) x.contraryContext
     "Treat the claim as a return for chapters beginning 18501, 19001, 19201 and 19301." ++
   taxUnless applies (permitDisclosure ptp x) "Prohibit disclosure."]

def delinquencyRows (x : Delinquency) : List EstimateLine :=
  let c := cancellation x
  let active := cancellationRule x
  [installmentLine active c.cancel,
   installmentLine (active && x.wilfullyNeglectedPerfection) c.taxpayerMustSupply ++
     taxLine (active && c.mayReturnPaymentToDeny) "Tax collector may return the payment and deny postponement.",
   taxLine (active && c.writtenNoticeOfPayment) "Controller notifies claimant in writing.",
   taxLine (active && c.thirtyDayNoticeAndCollectorCopy) "Give written notice of 30-day cure and possible return. Copy tax collector."]
def reversalRows (x : AppealYear) : List EstimateLine :=
  let active := deferred x.program && x.reversedDenial
  let (amount,over,charges,notice) := afterReversal x
  [installmentLine active amount ++ installmentLine active over ++ installmentLine active charges,
   taxLine active notice]

structure WarrantDeposit where
  paidPreparationOrEmployer : Bool
  onlyMechanical : Bool
  onlyFiduciary : Bool
  otherPeopleWarrants : Nat
  fullDepositsToClaimantBy581Bank : Nat
  priorAdvance : Option Nat
  taxRefund : Nat
  convicted : Bool
  deriving Repr, ToJson, FromJson
def processedWarrant (x : WarrantDeposit) : Warrant :=
  ⟨x.paidPreparationOrEmployer,x.onlyMechanical || x.onlyFiduciary,x.otherPeopleWarrants,
   x.fullDepositsToClaimantBy581Bank,x.priorAdvance,x.taxRefund,x.convicted⟩
def advancedRefund (w : Warrant) := w.advance.any (fun n => n ≥ w.refund)
def homeCivilRows (x : WarrantDeposit) : List EstimateLine :=
  let w := processedWarrant x
  let ok := x.fullDepositsToClaimantBy581Bank ≤ x.otherPeopleWarrants
  [installmentLine ok (civilFine w) ++ missingEstimate (!ok) "Reconcile the number deposited with the number negotiated.",
   taxUnless x.paidPreparationOrEmployer w.onlyMechanicalOrFiduciary "Tax preparer.",
   taxLine w.onlyMechanicalOrFiduciary "These services alone confer no preparer status.",
   taxLine x.onlyMechanical "Mechanical assistance only.",taxLine x.onlyFiduciary "Fiduciary only.",
   taxLine (advancedRefund w) "Full advance excludes civil penalty."]
def homeOffenseRows (x : WarrantDeposit) : List EstimateLine :=
  let w := processedWarrant x
  [taxLine (prohibited w) "Misdemeanor under the specified facts." ++
    taxLine (prohibited w && x.convicted) "Upon conviction, up to $1,000 or one year or both, plus prosecution costs.",
   taxLine (advancedRefund w) "Full advance excludes §20645.9."]
def enactmentHomeRows (x : Nat × Date × Option Bool) : List EstimateLine :=
  [taxLine (x.2.1.valid && amendment x.1 x.2.1 x.2.2) "Apply the amendment to this assistance fiscal year."]

def bankDeposit : WarrantDeposit := ⟨true,false,false,2,1,some 20000,20001,false⟩
def delayHome : Delinquency := ⟨.manufactured,true,true,12500,true,30,12499⟩
theorem distinct_claim_protections :
    civilFine (processedWarrant bankDeposit) = 25000 ∧
    civilFine (processedWarrant {bankDeposit with priorAdvance := some 20001}) = 0 ∧
    (cancellation delayHome).mayReturnPaymentToDeny = false ∧
    (cancellation {delayHome with daysSincePayment := 31}).mayReturnPaymentToDeny = true ∧
    cancellationRule {delayHome with program := .cooperative} = false := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
