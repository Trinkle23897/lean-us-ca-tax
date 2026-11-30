import TaxLaw.DelinquentExciseReturns
import TaxLaw.QuarterlyAdvanceAndCredit
import TaxLaw.FuelAdvances
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

structure FuelMonth where
  period : Date
  supplierReturn7651 : Bool
  designatedAndContinuing : Bool
  monthlyEstimateAtSelection : Nat
  currentTaxCents : Nat
  previousTaxReportedCents : Option Nat
  deriving Repr, ToJson, FromJson
inductive PrepaidActivity where
  | sales (m : Merchants.Installment)
  | supplier (m : FuelMonth)
  deriving Repr, ToJson, FromJson
def PrepaidActivity.period : PrepaidActivity → Date
  | .sales m => m.monthOfSales | .supplier m => m.period
def PrepaidActivity.motor : PrepaidActivity → Bool
  | .sales _ => false | .supplier _ => true
def PrepaidActivity.eligible : PrepaidActivity → Bool
  | .sales m => Merchants.eligiblePeriod m && Merchants.owing m.entity && ReturnsAndCollectionLaw.consistentDealer m.entity
  | .supplier m => m.period.valid &&
     ElectronicExcise.advanceNeeded m.supplierReturn7651 m.designatedAndContinuing m.monthlyEstimateAtSelection
def PrepaidActivity.normalAmount : PrepaidActivity → Nat
  | .sales m => (Merchants.ways m).actual90Cents
  | .supplier m => Merchants.upper (95*m.currentTaxCents) 100
def PrepaidActivity.minimum : PrepaidActivity → Nat
  | .sales m => Merchants.least (Merchants.ways m)
  | .supplier m => ElectronicExcise.minimum m.currentTaxCents (m.previousTaxReportedCents.getD m.currentTaxCents)
def PrepaidActivity.due : PrepaidActivity → Date
  | .sales m => Merchants.advanceNominal m
  | .supplier m => Procedure.following m.period 15
def PrepaidActivity.last (x : PrepaidActivity) :=
  Procedure.monthEndAfter (if x.motor then x.period else Procedure.quarterEnd x.period) 1

structure PrepaymentAccount where
  activity : PrepaidActivity
  notice : AssessmentDelivery
  mustUseEFT : Bool
  prescribedAmountReportFiledWithBoard : Bool
  payee : Agency
  amounts : List PaymentPortion
  asOf : Date
  returnDate : Option Date
  fullyPaidBy : Option Date
  taxesDueForRegularPeriodCents : Nat
  negligentOrIntentionalDisregard : Bool
  alsoSubjectTo : List String
  holidays : List Date
  deriving Repr, ToJson, FromJson
def prepaymentNotice (q : PrepaymentAccount) : Option Date := do
  let ref := if q.activity.motor then "7671" else "6486"
  let n := q.notice
  guard (n.issuer == .board && n.written && n.namesCorrectParty && n.day.valid &&
    (!q.activity.motor || n.position == .motorFuelSupplier))
  ReturnsAndCollectionLaw.personalOrMail (recognizedDispatch ref n)
def prepaymentRequired (q : PrepaymentAccount) :=
  q.activity.eligible && (prepaymentNotice q).any (fun date => date.stamp ≤ q.activity.due.stamp)
def totalPrepaidThrough (q : PrepaymentAccount) (before : Bool) (day : Date) :=
  portionAmount (q.amounts.filter fun p => p.paid.any (fun d => d.valid && d.stamp ≤ q.asOf.stamp &&
     (if before then d.stamp < day.stamp else d.stamp ≤ day.stamp)))
def prepayCredit (q : PrepaymentAccount) :=
  ElectronicExcise.creditBalance (totalPrepaidThrough q false q.asOf) q.taxesDueForRegularPeriodCents
def instructionsOnAdvance (q : PrepaymentAccount) (enabled : Bool) :=
  let fuel := q.activity.motor
  let paper := enabled && !q.mustUseEFT
  let payee := if fuel then Agency.controller else .board
  [clause paper False (Effect.instruction ("File the prescribed amount report with the board and remit to the " ++ agencyName payee ++ ".")),
   clause (enabled && q.mustUseEFT) False (.instruction "Meet the due dates under the applicable EFT article."),
   clause (paper && (!q.prescribedAmountReportFiledWithBoard || q.payee != payee)) False (.review "Check accompanying report and payee.") ]
def creditOfAdvance (q : PrepaymentAccount) (withinPart : Bool) :=
  let credit := prepayCredit q
  let valid := withinPart && q.activity.period.valid && q.asOf.valid && q.amounts.all (fun a => a.paid.all Date.valid)
  [clause valid False (Effect.instruction (if q.activity.motor then
        "Credit the tax for this month and carry unused credit into subsequent monthly prepayments or periods until exhausted."
      else "Credit the quarterly period in which the prepayment became due. Show any excess separately.")),
   clause valid False (.cents credit.1),clause valid False (.cents credit.2),
   clause valid False (.deadline (if q.activity.motor then ElectronicExcise.monthEnd q.activity.period
                                    else Procedure.quarterEnd q.activity.due)),
   clause (withinPart && !valid) False (.review "Verify credited amounts and dates.")]
def advanceNoticeTerms (q : PrepaymentAccount) (scope : Bool) :=
  let first := prepaymentNotice q
  [clause scope False (Effect.instruction "Board may serve written notice by personal delivery or mail in the prescribed manner."),
   clause (scope && first.isSome) False (.deadline (first.getD q.notice.day)),
   clause (scope && first.isNone) False (.review "Verify written notice served personally or by mail.")]
def salesOptions (q : PrepaymentAccount) (m : Option Merchants.Installment) :=
  let applies := !q.activity.motor && prepaymentRequired q
  let w := (m.map Merchants.ways).getD ⟨0,none,none⟩
  let april := q.activity.period.month == 4
  let may := q.activity.period.month == 5
  let q2 := april || may
  let sum (on : Bool) (cents : Nat) := [clause (applies && on) False (Effect.cents cents)]
  [directRow applies "Prepay after written designation at a monthly average measure of at least $17,000.",
   sum (!q2) w.actual90Cents,
   directRow (applies && q2) "Pay 90% of April and choose either method for May plus the first half of June." ++ sum april w.actual90Cents,
   sum may w.actual90Cents,sum may (w.may135Cents.getD 0),
   sum (!q2 && w.correspondingQuarterCents.isSome) (w.correspondingQuarterCents.getD 0),
   sum (q2 && w.correspondingQuarterCents.isSome) (w.correspondingQuarterCents.getD 0),
   directRow applies "Continue each designated and succeeding quarter until further written notice."]
def salesAdvanceRows (src : String) (q : PrepaymentAccount) : Plan Effect :=
  let m := match q.activity with | .sales m => some m | .supplier _ => none
  let t := m.map Merchants.Installment.entity
  let scope := t.any Merchants.Trader.quarterly
  let active := scope && prepaymentRequired q
  let may := q.activity.period.month == 5
  let april := q.activity.period.month == 4
  let valid := scope && t.any ReturnsAndCollectionLaw.consistentDealer
  let dealer := valid && t.any Merchants.mayExcuse
  let due (on : Bool) := [clause (active && on) False (Effect.deadline q.activity.due)]
  let rows := match src with
    | "6470" => [directRow scope "Quarterly returns only. Apply equally to ordinances under Parts 1.5 and 1.6 and Part 17 Article 2."]
    | "6471" => salesOptions q m
    | "6471.4" => [directRow (valid && t.any Merchants.fuelOut)
         "No additional prepayment required with an Article 1.5 prepayment and over 75% of receipts from retail motor, diesel or aircraft jet fuel."]
    | "6471.6" => [[clause dealer False (.instruction "Department may relieve this dealer of §6471 prepayments."),
         clause (dealer && t.any Merchants.Trader.departmentGrantedDealerRelief) False (.instruction "Dealer relief granted.")],
         directRow (valid && t.any Merchants.Trader.paysDMV6295) "Dealer pays DMV under §6295.",
         directRow (valid && t.any (fun e => 4*e.priorYearEligibleRetailMotorCentsExcludingSpecifiedRV > 3*e.priorYearTotalCents))
           "Over 75% in the prior year from registered-vehicle retail sales excluding truck-mounted RVs, RVs permanently towable without permit and park trailers."]
    | "6472" => [instructionsOnAdvance q active,due (!may && !april),directRow (active && (may || april)) "Second-quarter schedule.",
         due april,due may]
    | "6473" => [creditOfAdvance q scope]
    | "6474" => [directRow scope "For the $17,000 test, board may consider returns and information in or coming into its possession. Former §6471.5 became §6471."]
    | _ => [advanceNoticeTerms q scope]
  ⟨src,rows⟩
def motorAdvanceRows (src : String) (q : PrepaymentAccount) : Plan Effect :=
  let scope := match q.activity with | .supplier m => m.supplierReturn7651 | _ => false
  let active := scope && prepaymentRequired q
  let previous := match q.activity with
    | .supplier m => m.previousTaxReportedCents.map (fun x => Merchants.upper (95*x) 100)
    | _ => none
  let terms := match src with
    | "7659" => directRow scope "Applies to suppliers required to file under §7651."
    | "7659.1" => [clause active False (.instruction "Upon written designation at $900,000 monthly average, pay 95% of current or previous reported monthly tax until further written notice."),
          clause active False (.cents q.activity.normalAmount),
          clause (active && previous.isSome) False (.cents (previous.getD 0)),
          clause active False (.cents q.activity.minimum)]
    | "7659.2" => instructionsOnAdvance q active ++ [clause active False (.deadline q.activity.due)]
    | "7659.3" => creditOfAdvance q scope
    | "7659.4" => directRow scope "Board may consider returns and information in or coming into its possession for the $900,000 monthly average."
    | _ => advanceNoticeTerms q scope
  ⟨src,[terms]⟩
def selectedSales : PrepaymentAccount :=
  let n := {assessmentExample .retailer with issuer := .board, route := .post true true true true true}
  ⟨.sales (Merchants.summerBank 25).sales,n,true,true,.board,[],⟨2025,8,1⟩,some ⟨2025,7,31⟩,some ⟨2025,7,31⟩,
     4500000,true,[],[]⟩
def selectedSupplier : PrepaymentAccount :=
  let m : FuelMonth := ⟨⟨2025,6,30⟩,true,true,90000000,100000000,some 80000000⟩
  {selectedSales with
     activity := .supplier m
     notice := {selectedSales.notice with position := .motorFuelSupplier}
     payee := .controller
     amounts := [⟨76000000,some ⟨2025,7,16⟩⟩]
     taxesDueForRegularPeriodCents := 100000000}
def exemptDealerExample (fuel : Bool) (qualifying : Nat) :=
  let m := (Merchants.summerBank 25).sales
  let t := {m.entity with
    prepaidFuel6480 := fuel
    namedRetailFuelCents := if fuel then qualifying else 0
    paysDMV6295 := !fuel
    priorYearTotalCents := 30000000
    priorYearEligibleRetailMotorCentsExcludingSpecifiedRV := if fuel then 0 else qualifying
    departmentGrantedDealerRelief := !fuel && qualifying > 22500000}
  {selectedSales with activity := .sales {m with entity := t}}
theorem prepaid_alternatives :
    prepaymentRequired selectedSales ∧ prepaymentRequired selectedSupplier ∧
    selectedSales.activity.normalAmount = 3150000 ∧ selectedSales.activity.minimum = 2925000 ∧
    selectedSupplier.activity.minimum = 76000000 ∧ selectedSupplier.activity.due = ⟨2025,7,15⟩ ∧
    (PrepaidActivity.supplier ⟨⟨2025,6,30⟩,true,true,90000000,100000000,none⟩).minimum = 95000000 ∧
    !prepaymentRequired {selectedSupplier with notice := {selectedSupplier.notice with route := .electronic true true false false}} :=
  by decide +kernel
theorem strictly_above_three_quarters :
    prepaymentRequired (exemptDealerExample true 22500000) ∧
    !prepaymentRequired (exemptDealerExample true 22500001) ∧
    prepaymentRequired (exemptDealerExample false 22500000) ∧
    !prepaymentRequired (exemptDealerExample false 22500001) := by decide +kernel
end TaxLaw.StateProcedureLaw
