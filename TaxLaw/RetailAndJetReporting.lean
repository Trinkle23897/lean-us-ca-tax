import TaxLaw.FoodSalesAndMeals
import TaxLaw.SellerQuarterlyFiling
import TaxLaw.AviationInformationReturn

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

def missedShopReturn (b : Bool) :=
  regionalRow b "Failure or refusal as to a required return, supplement or other required data is a misdemeanor under §7153."
def shopReturnRows (src : String) (x : Merchants.Reporter) : Plan RegionalEffect :=
  let sales := x.sellerOrLiableSales
  let buyer := Merchants.useReturn x
  let needed := sales || buyer
  ⟨src,[regionalRow needed "File the prescribed, authenticated return with the board. Electronic media may be prescribed." ++
      dueOn (needed && x.d.valid) (Merchants.quarterDue x.d) ++ seek (needed && !x.d.valid) "Check the quarter.",
    regionalRow sales "Sales return required." ++ regionalRow buyer "Use return required.",
    missedShopReturn x.failedRequiredReturnOrSupplementOrData]⟩
def receiptRows (src : String) (x : Merchants.ReportOn × Nat) : Plan RegionalEffect :=
  let applies := !Merchants.lease x.1
  let base := (Merchants.fields x.1).1
  ⟨src,[regionalAmount (applies && base.isSome) (base.getD 0) ++
      regionalRow (applies && base.isNone) "Purchaser reports under §6452.1." ++
      regionalRow (!applies) "Check the separate §6457 lease return.",
    regionalRow applies "Show period tax and additional information deemed necessary." ++ regionalAmount applies x.2]⟩
structure SpecialSalesQuarter where
  boardDeemsNeededForPaymentOrCollection : Bool
  noncalendarQuarterBasedOnPrincipalBusinessLocation : Bool
  nonquarterly : Bool
  designatedEnd : Option Date
  requiredReturnSupplementOrDataRefusedOrMissing : Bool
  deriving Repr, ToJson, FromJson
def specialQuarterRows (src : String) (x : SpecialSalesQuarter) : Plan RegionalEffect :=
  let may := x.boardDeemsNeededForPaymentOrCollection &&
    (x.noncalendarQuarterBasedOnPrincipalBusinessLocation || x.nonquarterly)
  let selected := may && x.designatedEnd.any (·.valid)
  let last := x.designatedEnd.getD ⟨2000,1,1⟩
  ⟨src,[regionalRow may "Board may require reporting and payment for this period.",
    regionalRow selected "File prescribed return with board." ++ dueOn selected (Procedure.monthEndAfter last 1) ++
      seek (x.designatedEnd.isSome && !selected) "Verify designated period and authority.",
    missedShopReturn x.requiredReturnSupplementOrDataRefusedOrMissing]⟩

structure JetQuarter where
  information : Merchants.AircraftReport
  reportedArticleXIII35And6051_2_3And6201_2_3 : List Nat
  reportedLocalTransactionsAndUse7251 : List Nat
  deriving Repr, ToJson, FromJson
def jetDisclosureRows (src : String) (x : JetQuarter) : Plan RegionalEffect :=
  let q := x.information
  let must := q.inQuarter.valid && Merchants.needsJet q
  let disclose := q.inQuarter.valid && q.inQuarter.year ≥ 2020
  ⟨src,[regionalRow must "File additional prescribed FAA information under 79 FR 66282 as of November 7, 2014 and department requirements." ++
      dueOn must (Merchants.quarterDue q.inQuarter) ++ seek (!q.inQuarter.valid) "Check quarter.",
    regionalAmount (must && q.reportOrDataFailure) 500000,
    regionalRow must "No remittance on this filing. Separate §6452 return still required.",
    regionalRow disclose "Department compiles and posts both reported amounts online each quarter.",
    regionalAmount disclose x.reportedArticleXIII35And6051_2_3And6201_2_3.sum,
    regionalAmount disclose x.reportedLocalTransactionsAndUse7251.sum]⟩
def jetAccuracyRows (src : String) (x : Merchants.AircraftReport) : Plan RegionalEffect :=
  let due := x.inQuarter.valid && Merchants.needsJet x
  ⟨src,[regionalAmount due (100 * Merchants.accuracyAmount x) ++ seek (!x.inQuarter.valid) "Check quarter.",
    regionalRow (due && x.penalty6452_05Imposed) "No §6591.3 accuracy penalty for this return."]⟩
theorem jet_and_shop_deadlines :
    Merchants.quarterDue ⟨2025,12,18⟩ = ⟨2026,1,31⟩ ∧
    Merchants.accuracyAmount (ReturnsAndCollectionLaw.jetQuarter false) = 5000 ∧
    Merchants.accuracyAmount (ReturnsAndCollectionLaw.jetQuarter true) = 0 := by decide +kernel
end TaxLaw.StateProcedureLaw
