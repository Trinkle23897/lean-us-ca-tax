import TaxLaw.ElectronicExciseAccounts
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

def electronicRemittanceRows (src basis refs : String) (q : EFTAccount) : Plan Effect :=
  let a := q.account
  let sales := src == "6479.3"
  let authority := if ["41060","43170","6479.3"].contains src then "department" else "board"
  let advanceArticle := sales || src == "7659.9"
  let selected := electronicRequired basis q
  let election := canElectEFT basis q
  let active := includedInEFT basis q
  let status := (allRemittances q).bind (fun paid => (prepaymentForEFT basis q paid).bind prepaymentStatus)
  let assessment := electronicAmounts src basis q
  let valid := assessment.isSome
  let res := assessment.getD ⟨0,0,0,0,none,0,0,0,false⟩
  let charge (cents : Nat) := [clause (valid && cents > 0) False (Effect.cents cents)]
  let dates := q.transfers.map fun t =>
    let d := onTransfer t
    clause (active && d.isSome && a.asOf.valid && t.banking.settled.stamp ≤ a.asOf.stamp)
        False (Effect.deadline (d.getD t.banking.settled))
  let header := [
      [clause selected False (Effect.instruction ("Use EFT under prescribed " ++ authority ++ " procedures.")),
       clause (sales && q.profile.voluntaryUseCollector) False (.instruction "Voluntary use tax collection excluded from mandatory EFT."),
       clause (subjectToEFTTest basis q && !q.estimateMadeByAuthority) False (.review "Obtain the official monthly estimate.")],
      [clause election False (.instruction ("May elect EFT with approval of the " ++ authority ++ ".")),
       clause (election && q.profile.electionApproved) False (.instruction "Election approved.")],
      [clause active False (.instruction ("Observe the due dates under " ++ refs ++
          ". Timely next-banking-day settlement to the state gives the initiation date. Otherwise use settlement.")),
       clause (active && a.paymentDue.valid) False (.deadline a.paymentDue),
       clause (active && !valid) False (.review "Verify dates, demand-account credit, prepayment details and account year.")] ++ dates,
      [clause (electronicFilingRequired q) False (.instruction "File the prescribed preceding-period return by the remittance due date."),
       clause (electronicFilingRequired q && !q.prescribedReturnForPrecedingPeriod) False
          (.review "Verify correct reporting period, form and manner.")] ++ charge res.lateReturn,
      directRow (selected && q.advance.isNone) "Ten percent for incorrect remittance method, subject to relief and the cap." ++
          charge res.wrongMethod]
  let advanceMode := directRow (selected && q.advance.isSome)
      "Six percent of a prepayment made by an incorrect method." ++ charge res.wrongAdvanceMethod
  let general := [
      [clause (valid && res.latePayment > 0) False (.instruction "Ten-percent late-payment penalty and §6591.5 monthly interest, including a partial month."),
       clause (valid && res.latePayment > 0) False (.cents res.latePayment),
       clause (valid && res.interest.any (· > 0)) False (.cents (res.interest.getD 0)),
       clause (valid && res.interest.isNone) False (.review "Verify rates and periods for the unpaid principal."),
       clause (status == some .quarterAlsoLate || res.verifyPartial) False
         (.review "Assess the unpaid regular tax separately. Verify the exceptions for missed or late prepayments.")],
      directRow (subjectToEFTTest basis q) ("The " ++ authority ++ " may consider filed returns and other information in its possession."),
      [clause active False (.instruction "Apply the ten-percent combined EFT limit. Use this penalty article for electronic remitters."),
       clause valid False (.cents res.ordinaryTotal)]]
  let added := handlingAndTransfer basis q
  let separate := additionalHandling q
  let hazardous := [
      clause added False (.instruction "The §43155.01 charges also apply. The additional figure covers the whole linked fee year."),
      clause (added && separate.isSome) False (.cents (separate.getD 0)),
      clause (added && separate.isNone) False (.review "Reconcile §43152.7 installments and filing for the entire fee year.")]
  let advanceCap := [
      clause (valid && q.advance.isSome) False (.instruction "Six-percent combined cap on (e)(2) and the two enumerated prepayment penalties."),
      clause (valid && q.advance.isSome) False (.cents res.advanceTotal),
      clause (valid && res.negligence > 0) False (.cents res.negligence),
      clause (valid && res.verifyPartial) False (.review "Check partial prepayment allocation and deficiency.")]
  let cannabis := [
       directRow (q.profile.year ≥ 2022 && q.profile.licensedDivision10 && q.profile.departmentFindsOtherMethodNecessary)
           "Commercial cannabis licensee may use an alternative necessary to facilitate collection.",
       directRow (Merchants.methodProtected q.profile) "No penalty here for a licensed commercial cannabis business's 2022 method failure."]
  let rules := directRow true ("The " ++ authority ++ " must adopt implementing regulations under Government Code Chapter 3.5 beginning with §11340.")
  ⟨src,header ++ (if advanceArticle then [advanceMode] else []) ++ general ++
     (if advanceArticle then [advanceCap] else if src == "43170" then [hazardous] else []) ++
     [rules] ++ if sales then cannabis else []⟩

structure SalesDocument where
  document : ElectronicDocument
  returnFiling : Bool
  due : Date
  transmissionCompleted : Option Date
  deriving Repr, ToJson, FromJson
def timelyTransmission (q : SalesDocument) :=
  q.returnFiling && q.document.electronicallyFiled && q.due.valid &&
    q.transmissionCompleted.any (fun d => d.valid && d.stamp ≤ q.due.stamp)
def salesElectronicRows (src : String) (q : SalesDocument) : Plan Effect :=
  ⟨src,(electronicRows src false q.document).rows ++
     [directRow (timelyTransmission q) "Payment deemed timely upon timely completion of electronic return transmission."]⟩
def salesMethodRelief (src : String) (q : TransferFailure) : Plan Effect :=
  ⟨src,[directRow (eftRelief "6479.3" q) "Relieve the §6479.3(e) penalty for reasonable cause beyond control despite ordinary care and without willful neglect."]⟩
def transmittedSales : SalesDocument :=
  ⟨⟨true,true,true,true,true,false,false,false,false⟩,true,⟨2025,6,30⟩,some ⟨2025,6,30⟩⟩
def transferOfAdvance : EFTAccount :=
  let bill := {electronicArrearsExample.account with
     role := .motorFuelSupplier
     periodEnds := selectedSupplier.activity.period
     paymentDue := ⟨2025,7,15⟩
     amounts := selectedSupplier.amounts
     amountForPeriodCents := selectedSupplier.taxesDueForRegularPeriodCents
     remittingByEFT := false
     filingRequired := false
     asOf := selectedSupplier.asOf}
  {electronicArrearsExample with
     account := bill
     profile := {electronicArrearsExample.profile with avgTaxDuePerMonthCents := 90000000}
     advance := some selectedSupplier
     transfers := []}
theorem method_and_lateness_share_cap :
    let result := electronicAmounts "7659.9" "7670" transferOfAdvance
    result.map EFTAmounts.wrongAdvanceMethod = some 4560000 ∧
    result.map EFTAmounts.latePayment = some 0 ∧
    result.map EFTAmounts.advanceTotal = some 4560000 ∧
    timelyTransmission transmittedSales ∧ !timelyTransmission {transmittedSales with transmissionCompleted := some ⟨2025,7,1⟩} :=
    by decide +kernel
theorem cannabis_exceptions_differ :
    let q : Merchants.Profile := ⟨2022,1000000,false,false,true,false⟩
    Merchants.mandatory q ∧ Merchants.methodProtected q ∧
    !Merchants.methodProtected {q with year := 2023} ∧
    !Merchants.mandatory {q with year := 2023,departmentFindsOtherMethodNecessary := true} := by decide +kernel
end TaxLaw.StateProcedureLaw
