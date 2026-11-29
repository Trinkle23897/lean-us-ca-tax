import TaxLaw.GraduatedDelinquency
namespace TaxLaw.ExciseAssessment
open SourceReading Procedure Merchants Lean
def additionalDue (decemberFollowingLevy mailed : Date) :=
 later decemberFollowingLevy (some (California.Statute.plusDays 15 mailed))
theorem full_response_period (december posted : Date) :
 (California.Statute.plusDays 15 posted).stamp ≤ (additionalDue december posted).stamp :=
 ExciseReimbursement.second_le_later _ _
def variableMinimum (minimum : Nat) (returnLate payLate : Bool) (unpaid : Nat) :=
 max (if returnLate then minimum else 0) (if payLate then penaltyTen unpaid else 0)
theorem only_one (m tax : Nat) :
 variableMinimum m true true tax = m ∨ variableMinimum m true true tax = penaltyTen tax := by
 simp only [variableMinimum,ite_true]; omega
def timberError (timely : Bool) (e : ErrorRelief) :=
 if timely && e.officialEmployeeUnreasonableErrorOrDelayContributed && !e.significantAspectFromTaxpayer &&
   e.taxPeriodBegins.stamp ≥ 20000101 && e.prescribedDeclarationUnderPenaltyOfPerjuryAndOtherInformation
 then e.interestCharged else 0
def interestDiscretion_38455 : Article "CA:38455" :=
  ⟨onFacts (fun q : Bool × ErrorRelief =>
    let (timely,e) := q
    timberError timely e)⟩
def interestDiscretion_40103_5 : Article "CA:40103.5" :=
  ⟨asRule delayInterest⟩
def interestDiscretion_41097_5 : Article "CA:41097.5" :=
  ⟨asRule delayInterest⟩
def interestDiscretion_46157_5 : Article "CA:46157.5" :=
  ⟨asRule delayInterest⟩
def interestDiscretion_7658_1 : Article "CA:7658.1" :=
  ⟨asRule delayInterest⟩
def correct_11426 : Article "CA:11426" :=
  ⟨onFacts (fun q : Bool × Bool × Date × Date =>
    let (clerical,intentionShown,assessedOn,today) := q
    clerical && intentionShown && withinMonths assessedOn 48 today)⟩
def objection_11427 : Article "CA:11427" :=
  ⟨onFacts (fun q : Bool × Nat × Nat × Bool =>
    let (increase,notice,hearingDate,opportunity) := q
    !increase || (opportunity && notice+10≤hearingDate))⟩
def record_11428 : Article "CA:11428" :=
  ⟨onFacts (fun q : Date × String =>
    let (day,nature) := q
    (day,nature,"Enter and mail correction"))⟩
def payMore_11429 : Article "CA:11429" :=
  ⟨onFacts (fun q : Date × Date × Nat =>
    let (december10,mailed,increase) := q
    (additionalDue december10 mailed,increase))⟩
def privateCars_11430 : Article "CA:11430" :=
  ⟨onFacts (fun q : Date × Date × Nat =>
    let (expiry,paid,extra) := q
    if paid.stamp > expiry.stamp then some (penaltyTen extra,expiry,paid,"§19521 interest on increase") else none)⟩
def unstamped_30181 : Article "CA:30181" :=
  ⟨onFacts (fun q : Date × Bool × Bool × Option Date =>
    let (monthEnd,tobaccoDistributor,unstamped,authorizedLonger) := q
    if unstamped || tobaccoDistributor then some (authorizedLonger.getD (following monthEnd 25)) else none)⟩
def electronic_30182 : Article "CA:30182" :=
  ⟨onFacts (fun q : Date × Bool =>
    let (monthEnd,category) := q
    if category then some (following monthEnd 25,"Cigarette distributions, stamps and meter units") else none)⟩
def electronic_30183 : Article "CA:30183" :=
  ⟨onFacts (fun q : Date × Bool =>
    let (monthEnd,category) := q
    if category then some (following monthEnd 25,"Report and return by section 30108 collector") else none)⟩
def electronic_30186 : Article "CA:30186" :=
  ⟨onFacts (fun q : Date × Bool =>
    let (monthEnd,category) := q
    if category then some (following monthEnd 25,"30104 carrier sales report") else none)⟩
def electronic_30188 : Article "CA:30188" :=
  ⟨onFacts (fun q : Date × Bool =>
    let (monthEnd,category) := q
    if category then some (following monthEnd 25,"Wholesaler inventory, purchases and sales") else none)⟩
def accompany_30184 : Article "CA:30184" :=
  ⟨onFacts (fun taxDue : Nat => (taxDue,"Remit with return"))⟩
def accompany_38403 : Article "CA:38403" :=
  ⟨accompany_30184.rule⟩
def accompany_40064 : Article "CA:40064" :=
  ⟨accompany_30184.rule⟩
def accompany_41053 : Article "CA:41053" :=
  ⟨accompany_30184.rule⟩
def accompany_8753 : Article "CA:8753" :=
  ⟨accompany_30184.rule⟩
def consumer_30187 : Article "CA:30187" :=
  ⟨onFacts (fun q : Date × Bool × Bool =>
    let (quarter,taxed30008b,uncollected) := q
    if taxed30008b && uncollected then some (quarterDue quarter) else none)⟩
def alternatives_32251_5 : Article "CA:32251.5" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (authorized,periodMonths) := q
    authorized && (periodMonths==3 || periodMonths==12))⟩
def alternatives_38404 : Article "CA:38404" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (authorized,periodMonths) := q
    authorized && periodMonths>0)⟩
def alternatives_8755 : Article "CA:8755" :=
  ⟨alternatives_38404.rule⟩
def alternatives_41052_1 : Article "CA:41052.1" :=
  ⟨alternatives_38404.rule⟩
def alternatives_55041_1 : Article "CA:55041.1" :=
  ⟨alternatives_38404.rule⟩
def liquor_32251 : Article "CA:32251" :=
  ⟨onFacts (fun monthEnd : Date => (following monthEnd 15,"Taxpayer directly obligated. Return with remittance."))⟩
def greater_32252 : Article "CA:32252" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat =>
    let (fileLate,payLate,underOrdinaryNotDeficiency,unpaid) := q
    variableMinimum 5000 fileLate (payLate && underOrdinaryNotDeficiency) unpaid)⟩
def greater_38451 : Article "CA:38451" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat =>
    let (fileLate,payLate,underOrdinaryNotDeficiency,unpaid) := q
    variableMinimum 10000 fileLate (payLate && underOrdinaryNotDeficiency) unpaid)⟩
def serveAlcohol_32306 : Article "CA:32306" :=
  ⟨asRule (serviceMode true "32271")⟩
def scaled_38401 : Article "CA:38401" :=
  ⟨onFacts quarterDue⟩
def harvest_38402 : Article "CA:38402" :=
  ⟨onFacts (fun q : Date × Bool =>
    let (harvested,assessorOfHarvestCountyAsks) := q
    (quarterDue harvested,assessorOfHarvestCountyAsks))⟩
def powerReturn_40061 : Article "CA:40061" :=
  ⟨onFacts (fun q : Date × Bool × Bool =>
    let (quarter,utility,taxableBuyerNotPaid) := q
    if utility || taxableBuyerNotPaid then some (quarterDue quarter) else none)⟩
def energy_40051 : Article "CA:40051" :=
  ⟨scaled_38401.rule⟩
def bill_40052 : Article "CA:40052" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (billBeforeClose,taxDue) := q
    if billBeforeClose then taxDue else 0)⟩
def unbilled_40053 : Article "CA:40053" :=
  ⟨onFacts (fun requiredButNotOrdinarilyBilled : Bool => if requiredButNotOrdinarilyBilled then ["utility","consumer","both"] else [])⟩
def contents_40062 : Article "CA:40062" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Nat =>
    let (firstBilledKWh,bought,produced,selfUse) := q
    (firstBilledKWh,bought,produced,selfUse))⟩
def prescribe_40063 : Article "CA:40063" :=
  ⟨direct (fun otherThanUtility : Bool => otherThanUtility) (fun _ => "May prescribe return contents")⟩
def line_41050 : Article "CA:41050" :=
  ⟨onFacts (fun q : List Nat × Nat =>
    let (lineMonthsBySupplierIncludingPartial,surchargePerLine) := q
    lineMonthsBySupplierIncludingPartial.sum * surchargePerLine)⟩
def supplierDeadline_41051 : Article "CA:41051" :=
  ⟨onFacts (fun collected : Date => monthEndAfter collected 2)⟩
def refusers_41052 : Article "CA:41052" :=
  ⟨onFacts (fun q : Date × Nat =>
    let (collected,cumulativeRefusedCents) := q
    (monthEndAfter collected 2,decide (cumulativeRefusedCents ≥ 300)))⟩
def seller_41053_1 : Article "CA:41053.1" :=
  ⟨onFacts (fun q : Bool × Bool × Date =>
    let (collected41028,supplier,day) := q
    if collected41028 && !supplier then some (quarterDue day) else none)⟩
def payable_41055 : Article "CA:41055" :=
  ⟨onFacts (fun amount : Nat => (amount,"Pay CDTFA"))⟩
def records_41056 : Article "CA:41056" :=
  ⟨onFacts (fun due : Date => months due 48)⟩
def useQuarter_8751 : Article "CA:8751" :=
  ⟨scaled_38401.rule⟩
def vendorCredit_8751_5 : Article "CA:8751.5" :=
  ⟨onFacts (fun q : Bool × Nat × Nat =>
    let (permitValid,dueSameFuel,payment) := q
    if permitValid then min dueSameFuel payment else 0)⟩
def user_8752 : Article "CA:8752" :=
  ⟨onFacts (fun q : Date × Bool × Bool × Bool =>
    let (quarter,except8608,privatePassengerOnly,purchasedAndTankDeliveredExceptBroughtIn) := q
    if except8608 || (privatePassengerOnly && purchasedAndTankDeliveredExceptBroughtIn) then none else some (quarterDue quarter))⟩
end TaxLaw.ExciseAssessment
