import TaxLaw.DelinquentExciseReturns
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

structure GenerationAccount where
  hscSection : String
  generatorSubjectToFee : Bool
  administeredUnder43053 : Bool
  wasteYear : Nat
  fiscalStartYear : Nat
  totalFeeCents : Nat
  firstInstallment : List PaymentPortion
  secondInstallment : List PaymentPortion
  amountDeterminedUnder : Option String
  filed : Option Date
  filingWithSecondInstallment : Bool
  filedWithCDTFAElectronically : Bool
  prescribedFormAndAuthentication : Bool
  asOf : Date
  holidays : List Date
  observations : Observations
  deriving Repr, ToJson, FromJson
def generationApplies (q : GenerationAccount) :=
  q.generatorSubjectToFee && q.administeredUnder43053 && ["25205.5","25205.5.2"].contains q.hscSection
def scheduledInstallments (year fiscal : Nat) : Date × Date :=
  if year == 2022 then (⟨2023,11,30⟩,⟨2024,2,28⟩)
  else (⟨fiscal,11,30⟩,ElectronicExcise.monthEnd ⟨fiscal+1,2,1⟩)
def adjustedInstallments (q : GenerationAccount) : Option (Date × Date) := do
  guard (q.holidays.all Date.valid)
  let (a,b) := scheduledInstallments q.wasteYear q.fiscalStartYear
  let first ← Returns.following a q.holidays
  let second ← Returns.following b q.holidays
  return (first,second)
def paymentAmountsMatch (q : GenerationAccount) :=
  let left := portionAmount q.firstInstallment
  let right := portionAmount q.secondInstallment
  left+right == q.totalFeeCents && left ≤ right+1 && right ≤ left+1
def generationDueRows (src : String) (q : GenerationAccount) : Plan Effect :=
  let active := generationApplies q
  let old := q.wasteYear == 2022
  let due := scheduledInstallments q.wasteYear q.fiscalStartYear
  let dates := adjustedInstallments q
  let halves (enabled : Bool) := [
      clause enabled False (Effect.instruction "Two equal installments to CDTFA. Dates shown before holiday adjustment."),
      clause enabled False (.deadline due.1),clause enabled False (.deadline due.2),
      clause (enabled && q.totalFeeCents % 2 == 0) False (.cents (q.totalFeeCents/2)),
      clause (enabled && (!paymentAmountsMatch q || q.totalFeeCents % 2 != 0)) False (.review "Verify the equal installment amounts and allocation of fractional cents.")]
  let properlyFiled := q.filingWithSecondInstallment && q.filedWithCDTFAElectronically && q.prescribedFormAndAuthentication &&
    q.filed.any (fun day => day.valid && dates.any (fun dates => day.stamp ≤ dates.2.stamp))
  ⟨src,[halves (active && !old),halves (active && old),
      [clause active False (.instruction "File an authenticated electronic fiscal year return with CDTFA on the prescribed form with the second payment. Pay the proper fee."),
       clause (active && dates.isSome) False (.deadline ((dates.getD due).2)),
       clause (active && !properlyFiled) False (.review "Verify filing with the second installment, format, authentication and timing.")]]⟩

-- SB 1528 removed §25205.5.2 from §43155.01(e) for 2025. SB 166
-- restored the former section on July 6, 2026. §43201.01 has distinct scope.
def handlingLateVersion (hsc : String) (due action : Date) :=
  generatingOrHandlingFee hsc due && action.valid && action.stamp ≥ 20250101 &&
   (hsc == "25205.5" || !beforeAssessmentChange action)
def generationPercent (days : Nat) :=
  if days == 0 then 0 else if days ≤ 30 then 10 else if days ≤ 60 then 25
  else if days ≤ 90 then 50 else 100
def tierBasis (q : GenerationAccount) (percent : Nat) (date : Date) (p : List PaymentPortion) :=
  if handlingLateVersion q.hscSection date q.asOf && !excludedAssessment "43201" q.amountDeterminedUnder then
    portionAmount (p.filter fun x => generationPercent (daysOverdue date q.asOf x.paid) == percent)
  else 0
def previouslyRemitted (q : GenerationAccount) :=
  let beforeFiling (d : Date) := d.stamp ≤ q.asOf.stamp && q.filed.all (fun filed => d.stamp < filed.stamp)
  portionAmount ((q.firstInstallment ++ q.secondInstallment).filter (fun p => p.paid.any beforeFiling))
structure HandlingBand where
  percent : Nat
  first : Nat
  second : Nat
  filing : Nat
  deriving Repr, DecidableEq
def handlingBand (q : GenerationAccount) (dates : Date × Date) (pct : Nat) : HandlingBand :=
  let filedLate := handlingLateVersion q.hscSection dates.2 q.asOf &&
    generationPercent (daysOverdue dates.2 q.asOf q.filed) == pct
  ⟨pct,Merchants.nearest (tierBasis q pct dates.1 q.firstInstallment) pct,
       Merchants.nearest (tierBasis q pct dates.2 q.secondInstallment) pct,
       if filedLate then Merchants.nearest (q.totalFeeCents - previouslyRemitted q) pct else 0⟩
def cappedGeneration (base : Nat) (bands : List HandlingBand) :=
  min base (bands.map (fun x => x.first + x.second + x.filing)).sum
def ratingDates (q : GenerationAccount) : Option (Date × Date) := do
  guard (generationApplies q && paymentAmountsMatch q && q.asOf.valid && q.filed.all Date.valid &&
     (q.firstInstallment ++ q.secondInstallment).all (fun p => p.paid.all Date.valid))
  adjustedInstallments q
def handlingDelinquency (q : GenerationAccount) : Option Nat := do
  let dates ← ratingDates q
  guard (handlingLateVersion q.hscSection dates.1 q.asOf || handlingLateVersion q.hscSection dates.2 q.asOf)
  return cappedGeneration q.totalFeeCents ([10,25,50,100].map (handlingBand q dates))
def handlingInterest (q : GenerationAccount) : Option Nat := do
  let dates ← ratingDates q
  if excludedAssessment "43201" q.amountDeterminedUnder then return 0
  let interest (d : Date) (p : List PaymentPortion) :=
    if handlingLateVersion q.hscSection d q.asOf then interestOnPortions d q.asOf p q.observations else some 0
  let first ← interest dates.1 q.firstInstallment
  let second ← interest dates.2 q.secondInstallment
  return first+second
def handlingArrearsRows (src : String) (q : GenerationAccount) : Plan Effect :=
  let dates := ratingDates q
  let d := dates.getD (q.asOf,q.asOf)
  let total := handlingDelinquency q
  let active := total.isSome
  let interest := handlingInterest q
  let payment := active && !excludedAssessment "43201" q.amountDeterminedUnder
  let lateReturn := active && handlingLateVersion q.hscSection d.2 q.asOf && daysOverdue d.2 q.asOf q.filed > 0
  let band (filing : Bool) (pct : Nat) :=
    let item := handlingBand q d pct
    let charge := if filing then item.filing else item.first + item.second
    let applies := if filing then lateReturn && pct == generationPercent (daysOverdue d.2 q.asOf q.filed)
                   else payment && (tierBasis q pct d.1 q.firstInstallment + tierBasis q pct d.2 q.secondInstallment > 0)
    [clause applies False (Effect.rate (pct*100) 1),clause applies False (.cents charge)]
  ⟨src,[
    [clause payment False (.instruction "Assess delinquent §43152.7 installments by length of delay and §6591.5 monthly interest through payment."),
     clause (payment && interest.isSome) False (.cents (interest.getD 0)),
     clause (payment && interest.isNone) False (.review "Verify interest observations and periods.")],
    band false 10,band false 25,band false 50,band false 100,
    directRow (payment && q.asOf.stamp ≥ 20260706) "Expressly apply to every delinquent fee or installment.",
    [clause lateReturn False (.instruction "Assess filing delay on the fee excluding previously remitted installments."),
     clause lateReturn False (.cents (q.totalFeeCents - previouslyRemitted q)),
     clause (lateReturn && q.filed.isSome && q.firstInstallment.any (fun p => p.paid == q.filed)) False
         (.review "Check whether the first installment made on the filing date had been remitted previously.")],
    band true 10,band true 25,band true 50,band true 100,
    [clause active False (.instruction "Combined subdivisions (a) and (b) limited to the total required fee."),
     clause active False (.cents (total.getD 0)),
     clause (active && q.totalFeeCents % 2 != 0) False (.review "Confirm allocation of fractional cents between installments.")],
    directRow active "Add applicable penalties under other provisions regardless of their limits per installment, fee or return.",
    [clause active False (.instruction "Apply only to covered fee payments and returns due from November 30, 2024."),
     clause (generationApplies q && !active) False (.review "Check the covered HSC fee, installment amounts and dates. The 2025 text omitted former §25205.5.2.")]]⟩
def generationExample : GenerationAccount :=
  ⟨"25205.5",true,true,2023,2024,20000,[⟨10000,some ⟨2025,1,2⟩⟩],[⟨10000,none⟩],none,none,
   false,false,false,⟨2025,6,10⟩,[],ordinaryObservations⟩
theorem generation_tiers_and_exception :
    [0,1,30,31,60,61,90,91].map generationPercent = [0,10,10,25,25,50,50,100] ∧
    (scheduledInstallments 2022 2023).2 = ⟨2024,2,28⟩ ∧ (scheduledInstallments 2026 2027).2 = ⟨2028,2,29⟩ ∧
    !handlingLateVersion "25205.5.2" ⟨2025,2,28⟩ ⟨2026,7,5⟩ ∧
     handlingLateVersion "25205.5.2" ⟨2025,2,28⟩ ⟨2026,7,6⟩ := by decide +kernel
theorem charged_on_each_installment :
    previouslyRemitted generationExample = 10000 ∧
    handlingDelinquency generationExample = some 20000 ∧
    handlingDelinquency {generationExample with amountDeterminedUnder := some "43201.01"} = some 10000 :=
   by decide +kernel
theorem statutory_ceiling_on_both (fee : Nat) (bands : List HandlingBand) :
    cappedGeneration fee bands ≤ fee := Nat.min_le_left _ _
end TaxLaw.StateProcedureLaw
