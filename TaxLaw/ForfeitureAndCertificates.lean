import TaxLaw.FiniteTaxReference
import TaxLaw.DebtCertificate

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

inductive ForfeitureClass where
  | taxed | manufacture | premises | container | transport | other7302 | stamp7208 | package7271 | paper7207 | other | exempt
  deriving Repr, DecidableEq, ToJson, FromJson

/-- Class denotes property found within the specified statutory predicate. -/
structure SeizedItem where
  kind : ForfeitureClass
  seizure : California.Date
  appraisalDollars : Nat
  seized : Bool := true
  perishableOrDisproportionateExpense : Bool := false
  applicationAndSaleNecessary : Bool := false
  compliantBond : Option Nat := none
  neglectedBond : Bool := false
  returnedBeforeProcess : Bool := false
  saleProceeds : Nat := 0
  reasonableCosts : Nat := 0
  goodsEstimatedWithinCap : Bool := false
  threeQualifiedAppraisersAndLists : Bool := false
  compliantFirstNotice : Option California.Date := none
  claimDate : Option California.Date := none
  asOf : California.Date := ⟨2025,12,31⟩
  deriving Repr, ToJson, FromJson
structure Disposition7324 where
  forfeitable : Bool
  perishableRoute : Bool
  releaseOnBond : Bool
  serveBondParties : Bool
  publicSale : Bool
  payCourt : Nat
  claimThrough : Option California.Date
  referUSAttorney : Bool
  unclaimedAuction : Bool
  deriving Repr, DecidableEq, ToJson
def property7301 (x : SeizedItem) :=
  [ForfeitureClass.taxed,.manufacture,.premises,.container,.transport].contains x.kind
def property7303 (x : SeizedItem) :=
  [ForfeitureClass.stamp7208,.package7271,.paper7207].contains x.kind
def dispositionOfGoods (x : SeizedItem) : Disposition7324 :=
  let eligible := x.kind != .exempt
  let seized := eligible && x.seized
  let special := seized && (property7301 x || x.kind == .other7302) &&
    x.perishableOrDisproportionateExpense && x.applicationAndSaleNecessary
  let release := special && x.compliantBond == some x.appraisalDollars
  let sale := special && !release && x.neglectedBond
  let small := seized && !special && x.goodsEstimatedWithinCap &&
    x.threeQualifiedAppraisersAndLists && x.appraisalDollars ≤ 100000
  let first := x.compliantFirstNotice.filter (fun t => small && t.valid &&
    x.seizure.stamp ≤ t.stamp && t.stamp ≤ x.asOf.stamp)
  let last := first.map (California.Statute.plusDays 30)
  let timely := x.claimDate.any (fun d => first.any (fun t =>
    t.stamp ≤ d.stamp && d.stamp ≤ x.asOf.stamp && civilDay d ≤ civilDay t+30))
  let bond := x.compliantBond == some 2500
  ⟨eligible,special,release,release && x.returnedBeforeProcess,sale,
   if sale then x.saleProceeds-x.reasonableCosts else 0,last,timely && bond,
   last.any (fun d => x.asOf.stamp > d.stamp) && !timely && !bond⟩
structure VoidSecurity where
  coveredUnpaidTaxSale : Bool
  goodFaithInnocentTransfer : Bool
  paidDollars : Nat
  deriving Repr, ToJson, FromJson
inductive PropertySanction where
  | ref (source : String)
  | goods (result : Disposition7324)
  | transaction (unenforceable : Bool) (deemedForfeited shareEachCents : Nat)
  | passport (decision : Option Proceedings.Certificate)
  deriving Repr, DecidableEq, ToJson
def seizedLot : SeizedItem :=
  {kind := .taxed,seizure := ⟨2025,3,10⟩,appraisalDollars := 100000,
   goodsEstimatedWithinCap := true,threeQualifiedAppraisersAndLists := true,
   compliantFirstNotice := some ⟨2025,6,1⟩,claimDate := some ⟨2025,7,1⟩,compliantBond := some 2500}
def seizedPerishable : SeizedItem :=
  {seizedLot with
    perishableOrDisproportionateExpense := true, applicationAndSaleNecessary := true,
    compliantBond := none, neglectedBond := true, saleProceeds := 96000, reasonableCosts := 7000}
def passportYear2025 : Proceedings.IndividualDebt := Proceedings.taxStatus 64500 false .unpaid

def relatedPropertyValue (x : SeizedItem) : PropertySanction :=
  .goods (dispositionOfGoods x)

def fraudulentPropertyValue (x : SeizedItem) : PropertySanction :=
  .goods (dispositionOfGoods x)

def forfeitureActionValue (x : SeizedItem) : PropertySanction :=
  .goods (dispositionOfGoods x)

def perishableSaleValue (x : SeizedItem) : PropertySanction :=
  .goods (dispositionOfGoods x)

def smallForfeitureValue (x : SeizedItem) : PropertySanction :=
  .goods (dispositionOfGoods x)

def forfeitureRoutesValue (x : Fin 4) : PropertySanction :=
  .ref (["28 U. S. C. 2465","chapter 51","chapter 52","chapter 53"][x.val]?.getD "")

def fraudSaleValue (x : VoidSecurity) : PropertySanction :=
  let paid := if x.coveredUnpaidTaxSale then x.paidDollars else 0
  .transaction (x.coveredUnpaidTaxSale && !x.goodFaithInnocentTransfer) paid (50*paid)

def passportActionValue (x : Proceedings.IndividualDebt) : PropertySanction :=
  .passport (Proceedings.certificate x).toOption


theorem forfeiture_value_ceiling :
    (dispositionOfGoods seizedLot).referUSAttorney = true ∧
    (dispositionOfGoods {seizedLot with appraisalDollars := 100001}).claimThrough = none ∧
    (dispositionOfGoods seizedPerishable).payCourt = 89000 :=
  by decide +kernel

def relatedPropertyRows (x : SeizedItem) : TradeRows :=
  let yes (b : Bool) := traceIf b "Applies"

  [[yes (x.kind == .taxed)],
   [yes (x.kind == .manufacture)],
   [yes (x.kind == .premises)],
   [yes (x.kind == .container)],
   [yes (x.kind == .transport)]]

def fraudulentPropertyRows (x : SeizedItem) : TradeRows :=
  let yes (b : Bool) := traceIf b "Applies"

  [[yes (property7303 x)],
   [yes (x.kind == .stamp7208)],
   [yes (x.kind == .package7271)],
   [yes (x.kind == .paper7207)]]

def forfeitureActionRows (x : SeizedItem) : TradeRows :=
  let t := dispositionOfGoods x

  [[traceIf (x.seized && t.forfeitable) "District of seizure, in rem"],
   [traceIf t.serveBondParties "Marshal gives notice to bond parties"],
   [valueIf x.seized x.reasonableCosts, checkIf x.seized "Taxable pre-process seizure costs only"]]

def perishableSaleRows (x : SeizedItem) : TradeRows :=
  let t := dispositionOfGoods x
  let yes (b : Bool) := traceIf b "Applies"

  [[yes (x.seized && (property7301 x || x.kind == .other7302) && x.perishableOrDisproportionateExpense)],
   [traceIf t.perishableRoute "Owner or marshal may apply"],
   [valueIf t.perishableRoute x.appraisalDollars],
   [valueIf t.releaseOnBond x.appraisalDollars],
   [traceIf t.publicSale "Order prompt public sale"],
   [traceIf t.publicSale "Order prompt public sale"],
   [valueIf t.publicSale t.payCourt],
   [checkIf t.perishableRoute "§7101"]]

def smallForfeitureRows (x : SeizedItem) : TradeRows :=
  let t := dispositionOfGoods x
  let yes (b : Bool) := traceIf b "Applies"

  [[yes (x.seized && x.goodsEstimatedWithinCap)],
   [yes x.threeQualifiedAppraisersAndLists],
   [dateIf t.claimThrough.isSome (t.claimThrough.getD x.asOf), traceIf t.claimThrough.isSome "Publish for three weeks"],
   [valueIf t.referUSAttorney 2500, traceIf t.referUSAttorney "Transmit bond and duplicate"],
   [traceIf t.unclaimedAuction "Advertise public auction or competitive bids"]]

def forfeitureRoutesRows (x : Fin 4) : TradeRows :=


  [[checkIf (x.val == 0) "28 U. S. C. 2465"],
   [checkIf (x.val == 1) "chapter 51"],
   [checkIf (x.val == 2) "chapter 52"],
   [checkIf (x.val == 3) "chapter 53"]]

def fraudSaleRows (x : VoidSecurity) : TradeRows :=


  [[traceIf (x.coveredUnpaidTaxSale && !x.goodFaithInnocentTransfer) "Debt and security void"],
   [valueIf x.coveredUnpaidTaxSale x.paidDollars],
   [ratioIf x.coveredUnpaidTaxSale x.paidDollars 2]]

def passportActionRows (x : Proceedings.IndividualDebt) : TradeRows :=
  let yes (b : Bool) := traceIf b "Applies"
  let s := x.conditionOnThisDebt
  let z := Proceedings.status x
  let byDay (b : Bool) := dateIf (b && z.commissionerDeadlineHere.isSome) (z.commissionerDeadlineHere.getD x.day)

  List.flatten
    [[[traceIf (x.alreadyCertified || z.potentialNewCertification) "Transmit certification to Secretary of State"],
      [yes z.initialStatutoryTest],
      [valueIf true x.assessedUnpaidEnforceableFederalDollars],
      [valueIf (x.assessedUnpaidEnforceableFederalDollars > Proceedings.threshold2025) Proceedings.threshold2025],
      [yes (x.lienFiledAndAdministrativeRightsEnded || x.levyMade)],
      [yes x.lienFiledAndAdministrativeRightsEnded],
      [yes x.levyMade],
      [yes (s != .unpaid)],
      [yes (s == .timelyInstallments || s == .timelyAcceptedOffer)],
      [yes (s == .suspended6330 || s == .suspended6015)],
      [yes (s == .suspended6330)],
      [yes (s == .suspended6015)],
      [yes z.notificationToReverse],
      [byDay (s == .entirelySatisfied || s == .entirelyUnenforceable)],
      [byDay (s == .suspended6015)],
      [byDay (s == .timelyInstallments || s == .timelyAcceptedOffer)],
      [traceIf z.asSoonAsPracticable "Reverse as soon as practicable"],
      [traceIf (z.potentialNewCertification || z.notificationToReverse) "Concurrent notice and plain language rights"],
      [traceIf x.alreadyCertified "District court or Tax Court, first jurisdiction"],
      [traceIf x.certificationFoundErroneous "Court may order notification"]],
     List.replicate 4 [valueIf x.day.valid2025 Proceedings.threshold2025],
     [[checkIf true "Deputy Commissioner for Services and Enforcement or operating division commissioner"]]]

inductive PropertyForfeitureQuestion where
  | relatedProperty (facts : SeizedItem)
  | fraudulentProperty (facts : SeizedItem)
  | forfeitureAction (facts : SeizedItem)
  | perishableSale (facts : SeizedItem)
  | smallForfeiture (facts : SeizedItem)
  | forfeitureRoutes (facts : Fin 4)
  | fraudSale (facts : VoidSecurity)
  | passportAction (facts : Proceedings.IndividualDebt)
  deriving Repr, ToJson, FromJson

def propertyForfeiturePlan : PropertyForfeitureQuestion → Plan TradeEffect
  | .relatedProperty x => ⟨"US:7301",relatedPropertyRows x⟩
  | .fraudulentProperty x => ⟨"US:7303",fraudulentPropertyRows x⟩
  | .forfeitureAction x => ⟨"US:7323",forfeitureActionRows x⟩
  | .perishableSale x => ⟨"US:7324",perishableSaleRows x⟩
  | .smallForfeiture x => ⟨"US:7325",smallForfeitureRows x⟩
  | .forfeitureRoutes x => ⟨"US:7328",forfeitureRoutesRows x⟩
  | .fraudSale x => ⟨"US:7341",fraudSaleRows x⟩
  | .passportAction x => ⟨"US:7345",passportActionRows x⟩

abbrev propertyForfeitureRule := readPlan propertyForfeiturePlan
theorem propertyForfeiture_cases (k : String) (x : PropertyForfeitureQuestion) (v : Judgments TradeEffect) :
    resolve (propertyForfeitureRule k) x = some v ↔ permits (propertyForfeitureRule k) x v :=
  prescribed_effect _ _ _

def propertyForfeitureAnswer (x : PropertyForfeitureQuestion) :=
  some (match x with
    | .relatedProperty q => relatedPropertyValue q
    | .fraudulentProperty q => fraudulentPropertyValue q
    | .forfeitureAction q => forfeitureActionValue q
    | .perishableSale q => perishableSaleValue q
    | .smallForfeiture q => smallForfeitureValue q
    | .forfeitureRoutes q => forfeitureRoutesValue q
    | .fraudSale q => fraudSaleValue q
    | .passportAction q => passportActionValue q)

def propertyForfeitureCalcRule (k : String) (x : PropertyForfeitureQuestion) : Option (Resolution PropertySanction) := do
  let ok : Bool := match x with
    | .relatedProperty _ => k == "US:7301"
    | .fraudulentProperty _ => k == "US:7303"
    | .forfeitureAction _ => k == "US:7323"
    | .perishableSale _ => k == "US:7324"
    | .smallForfeiture _ => k == "US:7325"
    | .forfeitureRoutes _ => k == "US:7328"
    | .fraudSale _ => k == "US:7341"
    | .passportAction _ => k == "US:7345"
  guard ok
  let r ← propertyForfeitureAnswer x
  return .onlyWhen true r r

theorem propertyForfeitureCalc_exact (k : String) (x : PropertyForfeitureQuestion) (r : PropertySanction) :
    resolve (propertyForfeitureCalcRule k) x = some r ↔ permits (propertyForfeitureCalcRule k) x r :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
