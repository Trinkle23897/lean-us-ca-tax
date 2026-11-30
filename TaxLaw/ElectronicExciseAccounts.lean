import TaxLaw.MissingPrepayments
import TaxLaw.HazardousFeeArrears
import TaxLaw.ExciseFilingAuthority
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure SettledTransfer where
  cents : Nat
  instructions : BankOrder
  creditedToStatesDemandAccount : Bool
  banking : Merchants.BankDay
  deriving Repr, ToJson, FromJson
def onTransfer (x : SettledTransfer) : Option Date := do
  guard x.creditedToStatesDemandAccount
  let deemed ← transferDate x.banking
  return if authorizedRoute false x.instructions then deemed else x.banking.settled
structure EFTAccount where
  -- account.amounts contains paper payments and still outstanding amounts.
  account : DelinquentReturn
  profile : Merchants.Profile
  estimateMadeByAuthority : Bool
  prescribedReturnForPrecedingPeriod : Bool
  transfers : List SettledTransfer
  advance : Option PrepaymentAccount
  methodFailure : Option TransferFailure
  generation : Option GenerationAccount
  deriving Repr, ToJson, FromJson
def subjectToEFTTest (basis : String) (q : EFTAccount) :=
  basis != "41070" || q.account.role == .serviceSupplier
def electronicRequired (basis : String) (q : EFTAccount) :=
  subjectToEFTTest basis q && q.estimateMadeByAuthority &&
    (if basis == "6481" then Merchants.mandatory q.profile
     else ElectronicExcise.avgThreshold q.profile.avgTaxDuePerMonthCents)
def canElectEFT (basis : String) (q : EFTAccount) :=
  subjectToEFTTest basis q && (if basis == "6481" then
      q.profile.voluntaryUseCollector || q.profile.avgTaxDuePerMonthCents < 1000000
    else !ElectronicExcise.avgThreshold q.profile.avgTaxDuePerMonthCents)
def includedInEFT (basis : String) (q : EFTAccount) :=
  electronicRequired basis q || (canElectEFT basis q && q.profile.electionApproved) ||
    q.account.remittingByEFT || !q.transfers.isEmpty
def allRemittances (q : EFTAccount) : Option (List PaymentPortion) := do
  let a := q.account
  guard (a.asOf.valid && a.amounts.all (fun p => p.paid.all Date.valid))
  let bank ← q.transfers.mapM fun t => do
    guard (t.banking.settled.stamp ≤ a.asOf.stamp)
    let on ← onTransfer t
    return PaymentPortion.mk t.cents (some on)
  return a.amounts ++ bank
def wrongElectronicMethod (src basis : String) (q : EFTAccount) :=
  let due (day : Date) := day.stamp ≤ q.account.asOf.stamp &&
    !(basis == "6481" && Merchants.methodProtected {q.profile with year := day.year})
  let paper := portionAmount (q.account.amounts.filter fun p => p.paid.any due)
  let nonconforming := q.transfers.filter (fun t => due t.banking.settled && !authorizedRoute false t.instructions)
  if electronicRequired basis q && !q.methodFailure.any (eftRelief src) then
    paper + (nonconforming.map SettledTransfer.cents).sum
  else 0
def electronicFilingBasis (basis : String) (a : DelinquentReturn) :=
  if ["6481","7670","55061","43201"].contains basis then
    a.amountForPeriodCents - a.priorPrepaymentsOrInstallmentsCents else a.amountForPeriodCents
def electronicCeilingBase (basis : String) (a : DelinquentReturn) :=
  if basis == "43201" then a.amountForPeriodCents else electronicFilingBasis basis a
def coveredAdvance (basis : String) (p : PrepaymentAccount) :=
  ((basis == "7670" && p.activity.motor) || (basis == "6481" && !p.activity.motor)) && prepaymentRequired p
def prepaymentForEFT (basis : String) (q : EFTAccount) (payments : List PaymentPortion) :=
  (q.advance.filter (coveredAdvance basis)).map fun x =>
    {x with amounts := payments, mustUseEFT := electronicRequired basis q, asOf := q.account.asOf}
def electronicFilingRequired (q : EFTAccount) :=
  (q.account.remittingByEFT || !q.transfers.isEmpty) && (q.advance.isNone || q.account.filingRequired)
structure EFTAmounts where
  lateReturn : Nat
  wrongMethod : Nat
  wrongAdvanceMethod : Nat
  latePayment : Nat
  interest : Option Nat
  ordinaryTotal : Nat
  advanceTotal : Nat
  negligence : Nat
  verifyPartial : Bool
  deriving Repr, DecidableEq
def electronicAmounts (src basis : String) (q : EFTAccount) : Option EFTAmounts := do
  let a := q.account
  guard (includedInEFT basis q && a.paymentDue.valid && a.filed.all Date.valid &&
    q.profile.year == a.paymentDue.year && q.advance.all (coveredAdvance basis))
  let payments ← allRemittances q
  let advance := prepaymentForEFT basis q payments
  let fees := advance.bind advanceCharges
  if let some prepay := advance then
    guard (fees.isSome && Returns.following prepay.activity.due prepay.holidays == some a.paymentDue)
  let extra := fees.getD ⟨0,0,0,0,0,false⟩
  let breach := wrongElectronicMethod src basis q
  let mode := if advance.isSome then 0 else Procedure.penaltyTen breach
  let advanceMode := if advance.isSome then Merchants.nearest breach 6 else 0
  let omitted := excludedAssessment basis a.assessedUnder ||
    (basis == "30201" && a.assessedUnder == some "30173")
  let unpaid := if omitted || advance.isSome then 0 else portionAmount (latePortions a.paymentDue a.asOf payments)
  let fileLate := electronicFilingRequired q && daysOverdue a.paymentDue a.asOf a.filed > 0
  let noReturn := if fileLate then Procedure.penaltyTen (electronicFilingBasis basis a) else 0
  let late := Procedure.penaltyTen unpaid
  let interest := if unpaid == 0 then some 0 else interestOnPortions a.paymentDue a.asOf payments a.observations
  let regular := min (Procedure.penaltyTen (electronicCeilingBase basis a)) (noReturn + mode + late)
  let underAdvance := if advance.isSome then Merchants.onAdvance (max extra.capBase breach)
                        (extra.earlyLate+extra.missed) breach else 0
  return ⟨noReturn,mode,advanceMode,late,interest,regular,underAdvance,
          extra.negligentMissing+extra.negligentShort,extra.splitOrPartial⟩
def handlingAndTransfer (basis : String) (q : EFTAccount) :=
  basis == "43201" && (q.account.remittingByEFT || q.transfers.any (fun t => authorizedRoute false t.instructions)) &&
    handlingLateVersion q.account.hazardFeeUnder q.account.paymentDue q.account.asOf
def samePortionsByDate (a b : List PaymentPortion) :=
  let credited (items : List PaymentPortion) (on : Option Date) :=
     portionAmount (items.filter (fun p => p.paid == on))
  (a++b).all fun p => credited a p.paid == credited b p.paid
def additionalHandling (q : EFTAccount) : Option Nat := do
  let a ← q.generation
  guard (q.account.hazardFeeUnder == a.hscSection && q.account.asOf == a.asOf &&
      q.account.assessedUnder == a.amountDeterminedUnder)
  let dates ← adjustedInstallments a
  guard (q.account.paymentDue == dates.1 || q.account.paymentDue == dates.2)
  let portions ← allRemittances q
  guard (samePortionsByDate portions (if q.account.paymentDue == dates.1 then a.firstInstallment else a.secondInstallment))
  guard (q.account.paymentDue != dates.2 || q.account.filed == a.filed)
  handlingDelinquency a

def electronicArrearsExample : EFTAccount :=
  let charge : DelinquentReturn := {defaultLateExample "6591" with
    amountForPeriodCents := 20000
    priorPrepaymentsOrInstallmentsCents := 0
    role := .serviceSupplier
    remittingByEFT := true
    amounts := [⟨5000,some ⟨2025,4,25⟩⟩,⟨5000,none⟩]}
  let transfer : SettledTransfer := ⟨10000,orderedDebit,true,⟨⟨2025,4,30⟩,⟨2025,5,1⟩,⟨2025,5,1⟩⟩⟩
  ⟨charge,⟨2025,2000000,false,false,false,false⟩,true,true,[transfer],none,none,none⟩
theorem monthly_method_and_limits :
    let q := electronicArrearsExample
    let half := {q with profile := {q.profile with avgTaxDuePerMonthCents := 1000000}}
    electronicRequired "6481" half ∧ !electronicRequired "40071" half ∧
    !electronicRequired "41070" {q with account := {q.account with role := .serviceUser}} ∧
    (electronicAmounts "41060" "41070" q).map EFTAmounts.wrongMethod = some 500 ∧
    (electronicAmounts "41060" "41070" q).map EFTAmounts.latePayment = some 500 ∧
    (electronicAmounts "41060" "41070" q).map EFTAmounts.ordinaryTotal = some 2000 :=
  by decide +kernel
theorem reconcile_settlements :
    samePortionsByDate [⟨700,none⟩,⟨150,none⟩] [⟨850,none⟩] ∧
    !samePortionsByDate [⟨700,none⟩,⟨150,none⟩] [⟨850,some ⟨2025,1,1⟩⟩] :=
  by decide +kernel
end TaxLaw.StateProcedureLaw
