import TaxLaw.SecuredPrincipal
import TaxLaw.ExcisesExcludedFromIncome
import TaxLaw.ParcelDeductions

namespace TaxLaw.RealtyCollectionsLaw
open Lean CodeConstructionLaw

deriving instance Repr, ToJson, FromJson for SALT.Authority, SALT.PaymentKind
deriving instance DecidableEq for SALT.PaymentKind, SALT.Tax275

def dollars (ok : Bool) (n : Int) : Entry := clause ok False (.signedDollars n)
def fraction (ok : Bool) (n d : Nat) : Entry :=
  clause (ok && d > 0) False (.fractionalDollars n d)

structure SingleLevy where
  paidOrAccruedThisYear : Bool
  dollars : Nat
  authority : SALT.Authority
  category : SALT.PaymentKind
  disallowance : SALT.Tax275
  maintenanceOrInterest : Nat
  benefitsIncreasePropertyValue : Bool
  individual : Bool
  businessOr212 : Bool
  purchaseOrSale : Option Bool
  deriving Repr,ToJson,FromJson

def afterDisallowances (x : SingleLevy) :=
  let available := x.dollars - SALT.denied x.dollars x.disallowance
  SALT.allowedOnBenefit available x.maintenanceOrInterest x.benefitsIncreasePropertyValue

theorem used_once_after_denial (x : SingleLevy) :
    afterDisallowances x + SALT.denied x.dollars x.disallowance ≤ x.dollars := by
  have bound := (CompanyGroupLaw.disallowed_and_retained (x.dollars,x.disallowance)
    (SALT.denied x.dollars x.disallowance)).mp rfl
  dsimp only at bound
  simp only [afterDisallowances, SALT.allowedOnBenefit]
  split <;> omega

structure OtherTaxEvents where
  gstFederal2601 : Nat
  gstFormer2604 : Nat
  gstPortionIncludedInGrossIncome : Nat
  section666 : Bool
  transferredAndPaidByExtendedDeadline : Bool
  companyPaidTaxOnShareholderInterest : Nat
  shareholderReimbursed : Bool
  selfEmploymentTax : Nat
  additional1401b2 : Nat
  deriving Repr,ToJson,FromJson

def allowableGST (x : OtherTaxEvents) :=
  if x.section666 then 0 else min (x.gstFederal2601+x.gstFormer2604) x.gstPortionIncludedInGrossIncome

structure DeductibleLevy where
  levy : SingleLevy
  schedules : SALT.Ledger
  limits : OptionalSales.Limits
  retailItem : SALT.Purchase
  useStorageOrConsumption : Bool
  complementsQualifyingSimilarRetailItems : Bool
  separatelyStatedAndPaidToSellerForPersonalUse : Bool
  usesAccrualOnSale : Bool
  accrual461cElection : Bool
  neverDeductibleUnderMethod : Nat
  other : OtherTaxEvents
  deriving Repr,ToJson,FromJson

def electSales : SALT.Election → Bool | .income => false | _ => true
def destination (q : DeductibleLevy) :=
  let x := q.levy
  SALT.classify x.authority x.category x.individual x.businessOr212
    (electSales q.schedules.election) x.purchaseOrSale

def taxClasses (q : DeductibleLevy) : List (List Entry) :=
  let x := q.levy
  let w := q.other
  let ok := x.paidOrAccruedThisYear
  let dst := destination q
  let current := ok && (dst == .current || dst == .subjectTo164Limit)
  let n := afterDisallowances x
  let gst := allowableGST w
  let domestic := [SALT.Authority.statePossessionSubdivisionDC,.qualifiedTribe7871].contains x.authority
  [[dollars current n,requires (current && dst == .subjectTo164Limit) "Include in the aggregate subject to the individual limit."],
   [dollars (current && x.category == .real) n],
   [dollars (current && domestic && x.category == .annualAdValoremPersonal) n],
   [dollars (current && (x.category == .income || x.category == .warExcess)) n],
   [dollars (gst>0) gst],
   [requires (current && x.businessOr212) "Deduct other eligible trade or income-production taxes.",
    requires (ok && dst == .propertyCost) "Include this tax in acquisition cost.",
    requires (ok && dst == .reduceAmountRealized) "Reduce the amount realized on disposition.",
    dollars (ok && (dst == .propertyCost || dst == .reduceAmountRealized)) n],
   [requires true "Classify the taxing authority and the kind of tax."],
   [requires (x.category == .annualAdValoremPersonal) "Annual personal-property tax measured by value."],
   [requires domestic "State, possession, subdivision or District of Columbia treatment."],
   [requires (x.authority == .foreign) "Foreign country authority."],
   [dollars (gst>0) gst],[dollars (w.gstFederal2601>0) w.gstFederal2601],
   [dollars (w.gstFormer2604>0) w.gstFormer2604],
   [clause (w.gstPortionIncludedInGrossIncome>0) w.section666 (.signedDollars gst)],
   [requires (gst>0 && w.transferredAndPaidByExtendedDeadline)
      "Deem paid the last day of the transfer year of the distributee, or the trust for a taxable termination."]]

def salesElectionRows (q : DeductibleLevy) : List (List Entry) :=
  let p := q.retailItem
  let elected := electSales q.schedules.election
  let special := p.kind != .general
  let validUse := !q.useStorageOrConsumption || q.complementsQualifyingSimilarRetailItems
  let price := SALT.sales {p with imposedOnBuyerOrStatedAndPaidByConsumer :=
    p.imposedOnBuyerOrStatedAndPaidByConsumer || q.separatelyStatedAndPaidToSellerForPersonalUse}
  let (tableDollars,additions) := match q.schedules.election with
    | .tables raw items => (some raw,(items.filter SALT.Purchase.tableSupplementPermitted).map SALT.sales)
    | _ => (none,[])
  let table := tableDollars.isSome
  [[requires true "Apply the general sales tax election for the year."],
   [requires elected "Replace state and local income tax with general sales tax."],
   [dollars elected 0],[dollars elected (SALT.split q.schedules).chosenIncomeOrSales],
   [requires p.broadRetailSingleRateOrCompensatingEquivalent "Broad single-rate retail tax or equivalent."],
   [requires special "Food, clothing, medical supplies or motor vehicle."],
   [requires special "Disregard exempt special items when testing breadth."],
   [requires special "Disregard lower special rates when testing uniformity."],
   [dollars (elected && validUse) price],
   [subjectTo q.useStorageOrConsumption (!validUse) "Treat compensating use tax as sales tax."],
   [requires q.useStorageOrConsumption "Tax on use, storage or consumption."],
   [requires (q.useStorageOrConsumption && validUse) "Similar retail item qualifies in this taxing jurisdiction."],
   [dollars (elected && validUse && p.kind == SALT.ArticleType.vehicle) price],
   [requires q.separatelyStatedAndPaidToSellerForPersonalUse "Tax is treated as imposed on and paid by the consumer."],
   [dollars table (tableDollars.getD 0+additions.sum)],
   [dollars table additions.sum],[dollars table (tableDollars.getD 0)],
   [requires table "Use Treasury's optional table."],
   [requires table "Construct the tables under the general sales tax rules."],
   [requires table "Use state-specific average consumption, filing status, dependents, AGI and rates."],
   [requires table "Apply the printed §68(b) cross-reference subject to its version note."]]

def capRows (q : DeductibleLevy) : List (List Entry) :=
  let x := q.levy
  let t := q.limits
  let y := t.yearBegins
  let limit := x.individual && y ≥ 2018
  let indexYears := limit && y ≥ 2025 && y < 2030
  let f := OptionalSales.denom t.status
  let base := (OptionalSales.baseCap y).toNat
  let scale := OptionalSales.scale.toNat
  let threshold := (OptionalSales.stepThreshold y).toNat
  let cap := (OptionalSales.exactLimit t).toNat
  let magi := OptionalSales.modified t
  let unrounded := fraction limit cap (10*scale*f.toNat)
  [[requires limit "Individual SALT rule for taxable years starting after 2017."],
   [subjectTo (limit && x.authority == .foreign && x.category == .real) x.businessOr212
     "Exclude foreign real property tax."],
   [unrounded,dollars (limit && y==2025) (RealLaw.deduct5e ⟨t.status,magi,q.schedules⟩).2],
   [requires (limit && destination q == .current) "This component is outside the personal ceiling.",
    requires true "Treat a pre-2018 payment of post-2017 state or local income tax as paid on the last day of its tax year."],
   [fraction limit base scale],[dollars (limit && y==2025) 40000],[dollars (limit && y==2026) 40400],
   [fraction (indexYears && y>2026) base scale],[dollars (limit && y>2029) 10000],
   [fraction indexYears (OptionalSales.reduction t).toNat (10*scale)],
   [fraction indexYears threshold (scale*f.toNat)],
   [dollars (limit && y==2025) 500000],[dollars (limit && y==2026) 505000],
   [fraction (indexYears && y>2026) threshold scale],
   [dollars limit (10000/f)],[dollars limit magi]]

end TaxLaw.RealtyCollectionsLaw
