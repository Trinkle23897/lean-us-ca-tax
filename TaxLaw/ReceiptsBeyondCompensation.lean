import TaxLaw.StateRatesAndTables
import TaxLaw.FederalRateYears
import TaxLaw.DealerPremium
import TaxLaw.JobInsurance
import TaxLaw.FarmReceipts
import TaxLaw.ForeignRecovery

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

def childService73 (q : ReceiptsLaw.Performer) : List EstimateLine :=
  let e := ReceiptsLaw.earned73 false q
  [baseLine true e.childIncome ++ baseLine true e.parentIncome,baseLine true e.childCosts,
   taxLine (q.parent || q.servicesByRightAndDuty) "Parent under §73.",
   baseLine true e.assessedAgainstParentUS]

structure AwardCalculation where
  facts : ReceiptsLaw.Trophy
  exemptEmployer : Bool := false
  deriving Repr, ToJson, FromJson

def achievements74 (x : AwardCalculation) : List EstimateLine :=
  let q := x.facts
  let v := q.value
  let incl := ReceiptsLaw.ordered74 q
  let charitable := fun (test : Bool → Bool → Bool → Bool) =>
    let yes := match q.type with | .listedAchievement a b c => test a b c | _ => false
    taxLine yes "Achievement-award condition satisfied."
  let employee := match q.type with | .employee274j a b => some (a,b) | _ => none
  let (cost,allowed) := employee.getD (0,0)
  let employer := employee.isSome
  let excess := employer && cost>allowed
  let sport := match q.type with | .olympicOrParalympic a b => some (a,b) | _ => none
  let (income,separate) := sport.getD (0,false)
  let preliminary := q.calculatingAGIFor.any (fun n => [85,86,135,137,219,221,469].contains n)
  [baseLine true incl, charitable (fun a b c => a&&b&&c),charitable (fun a _ _ => a),
   charitable (fun _ b _ => b),charitable (fun _ _ c => c),
   baseLine (employer && !excess) v,baseLine excess incl,baseLine excess (min v (cost-allowed)),
   baseLine excess (v-allowed),baseLine employer (v-incl),baseLine (employer && x.exemptEmployer) allowed,
   taxLine true "Check §132(e) for a de minimis fringe.",baseLine sport.isSome (v-incl),
   baseLine (sport.isSome && !preliminary && income>(if separate then 500000 else 1000000)) incl,
   baseLine (sport.isSome && preliminary) 0]

structure MunicipalInventory where
  obligation : ReceiptsLaw.Inventory
  sale : Bool := true
  deriving Repr, ToJson, FromJson

def premiumRows75 (p : MunicipalInventory) : List EstimateLine :=
  let x := p.obligation
  let b := ReceiptsLaw.obligation x
  let r := ReceiptsLaw.yearOfBond x
  let ok := r.isSome && b.governmentExcludableDealerInventory
  let result := r.getD (0,0)
  let excepted := Listed.excepted b
  let municipal := ok && !excepted
  let disposition := ok && x.saleOrOtherDisposition
  let amt := fun a => baseLine (disposition && a) x.proceedsOrFairValue
  let excluded := fun a => taxLine (ok && excepted && a) "Omit this obligation under §75(b)(1)."
  let raw : Int := (x.opening:Int)+x.purchases-x.closing
  [signedLine ok result.1 ++ baseLine ok result.2 ++ missingEstimate r.isNone "Check disposition and year-end holding.",
   signedLine (municipal && x.noncostInventory) (raw-result.1),
   baseLine (municipal && disposition && !x.noncostInventory) result.2,
   signedLine (ok && x.noncostInventory && b.maturityAndFirstCallBeyond5) (raw-result.1),
   taxLine municipal "Covered dealer obligation.",taxUnless ok excepted "Municipal bond.",
   excluded b.disposedWithin30Days,excluded b.maturityAndFirstCallBeyond5,amt true,
   amt p.sale,amt (!p.sale),excluded b.profitExclusiveOfInterest,
   taxLine disposition "Ignore interest for the comparison.",signedLine ok raw,baseLine ok x.opening,
   baseLine ok x.purchases]

def farmerRows77 (q : Listed.Method × Nat) : List EstimateLine :=
  let amount := ReceiptsLaw.loanChoice q
  [baseLine amount.isSome (amount.getD 0),
   taxLine amount.isNone "A change after election requires consent." ++
     taxLine (amount.isSome && q.1.chosen) "Continue inclusion in the receipt year."]

def restorationRows80 (q : Listed.Restored) : List EstimateLine :=
  let ok := q.domestic11or801ForeignTaking165g && !q.special1351
  let m := baseLine ok
  let (plain,gain) := ReceiptsLaw.restored80 q
  let raw := min q.restoredNow (q.allowedLoss-q.restoredPreviously)
  [m (plain+gain),m q.restoredNow,m q.allowedLoss,m raw,m (min raw q.noBenefitStillAvailable),
   m plain ++ m gain,baseLine (ok && !q.capital) plain,baseLine (ok && q.capital) gain,
   taxLine q.special1351 "Use §1351."]

def benefitRows85 (q : Benefits.Jobless) : List EstimateLine :=
  let ok := q.individual && q.usOrStateCompensation && (q.joint || q.spouse==0)
  let crisis := ok && q.beginsYear==2020
  let modified := signedLine crisis q.agiWithout85AfterListedSections
  [baseLine ok (Benefits.compensation q),baseLine ok (Benefits.gross q),
   baseLine (crisis && Benefits.pandemic q) (Benefits.gross q - Benefits.excess q),modified,
   taxLine crisis "Compute §§86,135,137,219,221,222 and 469 first.",modified]

def fuelRows87 (q : Listed.Fuel) : List EstimateLine :=
  let m := baseLine true
  [m (ReceiptsLaw.threeCredits q),m q.determined40a,m q.determined40Aa,m q.determined40Ba]

def irrigationRows90 (q : Listed.Water) : List EstimateLine :=
  let fed := q.federalProjectAgriculturalDelivery
  let w := ReceiptsLaw.irrigation false q
  let m := baseLine fed
  [m w.1,m w.1,m w.1,m q.required,m q.paid,numbers fed q.deliveredYear,m w.2]

def branchRows91 (q : Listed.ForeignBranch) : List EstimateLine :=
  let ok := q.domesticTransferredSubstantiallyAll && q.specified10PercentAndUSShareholderAfter
  let m := baseLine ok
  let v := (ReceiptsLaw.assets91 q).1
  let before := q.allowedPost2017PreTransferLosses
  let credits := q.eligibleLaterIncomeThroughTransferYear+q.recognized904f3
  [m v,m (before-credits),m before,m before,m before,m credits,m q.eligibleLaterIncomeThroughTransferYear,
   m q.recognized904f3,m (min (before-credits) q.otherTransferGain),m v ++ taxLine (ok && v>0) "U.S. source.",
   taxLine (ok && v>0) "Adjust stock and property bases reflecting this inclusion under implementing guidance."]

theorem municipal_thirtieth_day :
    ReceiptsLaw.yearOfBond (ReceiptsLaw.bondSale 30) = some (60000,0) ∧
    ReceiptsLaw.yearOfBond (ReceiptsLaw.bondSale 31) = some (59660,0) := by decide +kernel

theorem award_changes_by_purpose :
    ReceiptsLaw.ordered74 (ReceiptsLaw.medal true) = 0 ∧
    ReceiptsLaw.ordered74 (ReceiptsLaw.medal false) = 37500 := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
