import TaxLaw.RightToPartition

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
open OwnerRedemption (monthIndex)

structure RedemptionClock where
  defaultDate : Date
  paid : Secured.Moment
  firstYearBusinessClosingMinute : Nat
  holidaysAndBoardOrderedClosures : List Date
  deriving Repr, ToJson, FromJson
def redemptionMonths (t : RedemptionClock) (y : Nat) : Option Nat := do
  let d := t.paid.day
  guard (t.defaultDate.valid && d.valid && t.defaultDate.stamp ≤ d.stamp &&
    y ≥ t.defaultDate.year && y*12+7 ≤ monthIndex d &&
    t.firstYearBusinessClosingMinute < 1440 && t.paid.minute < 1440 &&
    t.holidaysAndBoardOrderedClosures.all Date.valid)
  let last := OwnerRedemption.previousEnd d
  let openOn ← Returns.following last t.holidaysAndBoardOrderedClosures
  guard (monthIndex openOn ≤ monthIndex d)
  let close := if y == t.defaultDate.year then t.firstYearBusinessClosingMinute else 1020
  return OwnerRedemption.monthCount y d (OwnerRedemption.shifted last openOn close t.paid)
structure SplitYear where
  julyYear : Nat
  ratePPM : Nat
  partRealty : Nat
  entireRealty : Nat
  personalEtcOnPart : Option Nat
  personalEtcOnWhole : Nat
  certifiedLienPart : Nat
  fixedLiensWhole : Nat
  selectedLien : ParcelLien
  taxesInLienDenominator : Nat
  delinquency : Nat
  costs : Nat
  deriving Repr, ToJson, FromJson
structure SplitPrice where
  byRate : Rat
  assigned : Rat
  fixed : Rat
  principal : Rat
  delinquent : Rat
  costs : Rat
  redemption : Rat
  deriving Repr, DecidableEq
def piecePrice (y : SplitYear) (months : Nat) (onlyLien leftover : Bool) : Option SplitPrice := do
  let atRate := fun v => parcelTaxRate v y.ratePPM
  let onPiece := atRate (y.partRealty+y.personalEtcOnPart.getD 0)
  let split := if y.personalEtcOnPart.isSome then 0 else atRate y.personalEtcOnWhole*y.partRealty/y.entireRealty
  let fixed := y.certifiedLienPart
  let byAsset := onPiece+split+fixed
  let all := atRate (y.entireRealty+y.personalEtcOnWhole)+y.fixedLiensWhole
  guard (onlyLien || (y.partRealty ≤ y.entireRealty && (y.personalEtcOnPart.isSome || y.entireRealty > 0) &&
    y.personalEtcOnPart.all (· ≤ y.personalEtcOnWhole) && fixed ≤ y.fixedLiensWhole && byAsset ≤ all))
  let divisor : Rat := if onlyLien then y.taxesInLienDenominator else all
  let bill := if onlyLien then lienAmount y.ratePPM y.selectedLien else if leftover then all-byAsset else byAsset
  guard (divisor > 0 && bill ≤ divisor)
  let charges := fun (n : Nat) => (n : Rat)*bill/divisor
  return ⟨onPiece,split,fixed,bill,charges y.delinquency,charges y.costs,bill*15*months/1000⟩
structure PartitionBill where
  title : SeparateTitle
  separatelyAppraisedAndCertifiedCurrentOrAllDelinquentYears : Bool
  ledger : List SplitYear
  timing : RedemptionClock
  firstYearWholeDefaultCents : Nat
  laterYearsWholeDefaultCents : List OwnerRedemption.Owed
  otherChargesIncludingDelinquency : Nat
  hearingOrBankruptcyClaim : Bool
  lawfulMoney : Bool
  deriving Repr, ToJson, FromJson
def splitTaxLedger (src : String) (x : PartitionBill) : Option (List SplitPrice) := do
  let current := ["2811","2825","2826"].contains src
  let onlyLien := src == "2811" || src == "4141"
  let years := x.ledger.map (·.julyYear)
  guard (partitionRoll (!current) x.title && !years.isEmpty && years.eraseDups.length == years.length &&
    (if current then years == [Supp.fiscal x.timing.paid.day] && x.timing.paid.day.valid
      else years.contains x.timing.defaultDate.year))
  guard (if onlyLien then x.ledger.any (fun y => y.selectedLien != .absent)
    else separateTitle (!current) x.title && x.separatelyAppraisedAndCertifiedCurrentOrAllDelinquentYears)
  x.ledger.mapM fun y => do
    let marked := y.personalEtcOnPart.isSome
    guard ((!(["2825","4154"].contains src) || marked) && (!(["2826","4155"].contains src) || !marked))
    let months ← if current then some 0 else redemptionMonths x.timing y.julyYear
    piecePrice y months onlyLien (src == "4157")
def pieceTotals (src : String) (x : PartitionBill) : Plan RegionalEffect :=
  let data := splitTaxLedger src x
  let sum := fun (f : SplitPrice → Rat) => ((data.getD []).map f).sum
  let cleared := x.ledger.all fun y => lienAmount y.ratePPM y.selectedLien == (y.taxesInLienDenominator : Rat)
  let feeDue := src == "4156" || src == "4157" || (src == "4141" && cleared)
  let fee := if feeDue then OwnerRedemption.fee x.timing.defaultDate else some 0
  let ready := data.isSome && fee.isSome
  let amount := fun f => measured ready (sum f)
  let subtotal := sum (·.principal)
  let omitted := src == "4154" || src == "4155"
  let gross := if omitted then subtotal else subtotal + sum (·.delinquent) + sum (·.costs) + sum (·.redemption) + fee.getD 0
  let start := [regionalRow ready (if omitted then "Total separated tax." else "Price before independent credits and sale charges.") ++
    measured ready gross ++ seek (!ready) "Check years, security, rights, liens, rate, notice and statutory fee date."]
  let parts := if src == "2826" || src == "4155" then [amount (·.byRate),amount (·.assigned),amount (·.fixed)]
    else if src == "2825" || src == "4154" then [amount (·.byRate),amount (·.fixed)] else [measured ready subtotal]
  let charges := [amount (·.delinquent), amount (·.costs)]
  let months := [amount (·.redemption),regionalAmount ready (fee.getD 0)]
  ⟨src,start ++ parts ++ (if omitted then [] else charges) ++
    (if ["4141","4156","4157"].contains src then months else [])⟩

def accrualForYear (t : RedemptionClock) (y : OwnerRedemption.Owed) : Option Rat := do
  let n ← redemptionMonths t y.julyYear
  return (OwnerRedemption.grossPenalties y n : Rat)/1000
def wholeDefaultAccrual (p : PartitionBill) : Option (Rat × Rat) := do
  let start := p.timing.defaultDate.year
  let others := p.laterYearsWholeDefaultCents
  guard (partitionRoll true p.title && others.all (fun y => y.julyYear > start) &&
    (others.map (·.julyYear)).eraseDups.length == others.length)
  let first ← accrualForYear p.timing ⟨start,p.firstYearWholeDefaultCents⟩
  let later ← others.mapM (accrualForYear p.timing)
  return (first,later.sum)
def defaultPriceRows (src : String) (p : PartitionBill) : Plan RegionalEffect :=
  let data := wholeDefaultAccrual p
  let (first,later) := data.getD (0,0)
  let accrued := first+later
  let fee := OwnerRedemption.fee p.timing.defaultDate
  let taxes := p.firstYearWholeDefaultCents+(p.laterYearsWholeDefaultCents.map (·.defaultCents)).sum
  let ok := data.isSome
  let check := seek (!ok) "Verify default, annual bills, holidays, time and right to redeem." ++
    seek (p.timing.defaultDate.year < 1984) "Check the historical penalty rate before applying this version."
  if src == "4102" then
    ⟨src,[regionalRow ok "Require lawful US money. Total per separately valued parcel before independent credits and sale fees." ++
      measured (ok && fee.isSome) (accrued+taxes+p.otherChargesIncludingDelinquency+fee.getD 0) ++
      parcelTest p.lawfulMoney ++ check,regionalAmount ok taxes,regionalAmount ok p.otherChargesIncludingDelinquency,
      measured ok accrued,regionalAmount fee.isSome (fee.getD 0) ++ seek fee.isNone "Check default date including gaps in fee bands."]⟩
  else ⟨src,[measured ok accrued ++ check,measured ok first,measured ok later,
      regionalRow (ok && p.hearingOrBankruptcyClaim) "Treat redemption penalties as interest."]⟩
def parcelClock : RedemptionClock := ⟨⟨2024,7,1⟩,⟨⟨2025,9,2⟩,970⟩,960,[⟨2025,9,1⟩]⟩
def parcelYear (here current : Bool) : SplitYear :=
  ⟨if current then 2025 else 2024,10000,20000000,80000000,if here then some 9000000 else none,
    9000000,11000,110000,.specialAssessmentOrBond 95000 15000 0,1000000,80000,4000⟩
def parcelYearBill (here current : Bool) : PartitionBill :=
  ⟨dividedInterest,true,[parcelYear here current],parcelClock,1000000,[⟨2025,200000⟩],90000,true,true⟩
theorem separation_prices_personal_assets :
    (piecePrice (parcelYear true false) 1 false false).map (·.principal) = some 301000 ∧
    (piecePrice (parcelYear false false) 1 false false).map (·.principal) = some 233500 ∧
    (piecePrice (parcelYear false false) 1 false true).map (·.principal) = some 766500 ∧
    (piecePrice {(parcelYear false false) with selectedLien := .absent} 1 true false).map (·.principal) = some 0 := by
  decide +kernel
theorem redemption_distinct_closing_times :
    redemptionMonths parcelClock 2024 = some 15 ∧ redemptionMonths parcelClock 2025 = some 2 ∧
    redemptionMonths {parcelClock with paid := ⟨⟨2025,9,2⟩,1021⟩} 2025 = some 3 := by decide +kernel
end TaxLaw.StateProcedureLaw
