import TaxLaw.ImputedNoteRules

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
open California (Date)

inductive DebtPriceSource where
  | publicPrice (firstSubstantial : Nat)
  | privatePrice (initialBuyer : Nat)
  | tradedProperty (issuerDebtTraded securitiesTraded prescribedKind : Bool) (marketValue : Nat)
  | seller (note : SaleFinancing)
  | propertyNo1274
  deriving Repr, ToJson, FromJson

inductive IssueInstrument where
  | indebtedness | debtDistribution | lifeAnnuity72 | insurer72Cash
  | insurer72Beneficiary | insurer72Plan | other
  deriving DecidableEq, Repr, ToJson, FromJson

/-- Redemption already excludes unconditionally payable fixed
    interest. For an investment unit quote the price of the whole
    package, then supply relative market values. -/
structure PricedIssue where
  kind : IssueInstrument := .indebtedness
  terms : DebtPriceSource
  issuance : Date
  maturity : Date
  publicOffer : Bool
  redemption : Nat
  allocatedFMV : Option (Nat × Nat) := none
  weightedYearsIfInstallment : Option (Nat × Nat) := none
  exempt103 : Bool := false
  exemptRegardlessOfHolder : Bool := false
  other1272Exception : Bool := false
  personalUseAtIssuance : Bool := false
  debtorCashMethod : Bool := false
  firstBuyerDisposed : Bool := false
  publicStrips : Bool := false
  pricingDatesAndExclusionsVerified : Bool
  deriving Repr, ToJson, FromJson

structure OriginalIssueAmount where
  unit : Nat
  allocated : Nat
  yearNumerator : Nat
  yearDenominator : Nat
  nominal : Nat
  original : Nat
  deriving DecidableEq, Repr, ToJson

def eligibleIssue (x : PricedIssue) :=
  x.kind == .indebtedness || x.kind == .debtDistribution

def debtPlacement (q : PricedIssue) : Option Markets.Placement := do
  match q.terms with
  | .publicPrice n =>
    guard (q.publicOffer && q.kind != .debtDistribution)
    return .publicCash n
  | .privatePrice n =>
    guard (!q.publicOffer && q.kind != .debtDistribution)
    return .privateCash n
  | .tradedProperty i s r v =>
    guard (i || s || r)
    return .establishedProperty v
  | .seller x =>
    guard (x.sale == q.issuance && x.statedRedemption == q.redemption &&
      q.allocatedFMV.isNone && x.exemption != .market && changedAssumption x)
    return .property (Markets.issue1274 (← pricingFacts x))
  | .propertyNo1274 => return .property none

def discountAtIssue (q : PricedIssue) : Option OriginalIssueAmount := do
  guard (eligibleIssue q && q.pricingDatesAndExclusionsVerified && Markets.possible q.issuance q.maturity &&
    q.maturity.stamp > q.issuance.stamp)
  let form ← debtPlacement q
  let unit := Markets.issuePrice form q.redemption
  let (value,all) := q.allocatedFMV.getD (1,1)
  guard (all>0 && value≤all)
  let share := Markets.scaled unit value all
  let full := Markets.completeYears q.issuance q.maturity
  let (years,weight) := q.weightedYearsIfInstallment.getD (full,1)
  guard (weight > 0 && years ≤ full*weight)
  let spread := q.redemption-share
  let original := Markets.discount q.redemption (spread*weight) years / weight
  return ⟨unit,share,years,weight,spread,original⟩

def issueDiscountRows (q : PricedIssue) : TradeRows :=
  let result := discountAtIssue q
  let d := result.getD ⟨0,0,0,1,0,0⟩
  let ok := result.isSome
  let tiny : Bool := ok && d.nominal>0 && d.original==0
  let form := debtPlacement q
  let publicCash := ok && (match q.terms with | .publicPrice _ => true | _ => false)
  let privateCash := ok && (match q.terms with | .privatePrice _ => true | _ => false)
  let (issuer,stocks,goods) := match q.terms with
    | .tradedProperty i s g _ => (i,s,g)
    | _ => (false,false,false)
  let traded := issuer || stocks || goods
  let special := form.any (fun p => match p with | .property (some _) => true | _ => false)
  let property := ok && !publicCash && !privateCash
  let other := property && !traded && !special
  let package := ok && q.allocatedFMV.isSome
  let (piece,all) := q.allocatedFMV.getD (0,1)
  [[valueIf ok d.original,checkIf (!ok) "Confirm redemption, original terms, offering price and eligibility"],
   [valueIf ok d.nominal],[valueIf ok q.redemption],[valueIf ok d.allocated],
   [valueIf ok q.redemption,traceIf ok "Exclude unconditional annual or more frequent fixed interest"],
   [ratioIf ok (q.redemption*d.yearNumerator) (400*d.yearDenominator)],[ratioIf ok q.redemption 400],
   [ratioIf ok d.yearNumerator d.yearDenominator],[valueIf tiny 0],
   [valueIf ok d.unit],[traceIf publicCash "Initial substantial public price excluding intermediaries"],
   [traceIf publicCash "Public offering"],[traceIf publicCash "Cash issue"],[valueIf publicCash d.unit],
   [valueIf privateCash d.unit],[traceIf (property && traded) "Established property market"],
   [traceIf issuer "Debt issue traded"],[traceIf stocks "Receives traded securities"],
   [traceIf goods "Regulatory class traded"],[valueIf (property && traded) d.unit],
   [traceIf other "Residual property exchange"],[traceIf (publicCash || privateCash || traded) "Prior pricing provision"],
   [valueIf special d.unit],[valueIf other q.redemption],
   [traceIf property "Includes services and use rights, excludes money"],
   [valueIf ok d.allocated],[valueIf (publicCash || privateCash) d.unit],
   [traceIf package "Price as one unit"],[valueIf package d.unit],[ratioIf package piece all],
   [valueIf package d.allocated]]

def debtInstrumentRows (q : PricedIssue) : TradeRows :=
  let priced := discountAtIssue q
  let debt := eligibleIssue q
  let t := q.kind
  let insurer := [IssueInstrument.insurer72Cash,.insurer72Beneficiary,.insurer72Plan].contains t
  let n := (priced.map (·.original)).getD 0
  let ok := priced.isSome
  let exempt := q.exempt103 || q.exemptRegardlessOfHolder
  let excepted := exempt || !Markets.laterYear q.issuance q.maturity || q.other1272Exception
  let report : Bool := ok && (n>0 || q.publicStrips) && !excepted
  let issuer := report && (q.publicOffer || q.publicStrips)
  let required := issuer || (report && q.firstBuyerDisposed)
  let privateCash := match q.terms with | .privatePrice _ => true | _ => false
  let personal := ok && q.personalUseAtIssuance
  let debtorOID := if personal then match q.terms with
    | .seller _ => 0
    | _ => n
    else n
  let timing := personal && q.debtorCashMethod && debtorOID>0
  [[traceIf debt "Debt instrument",checkIf (debt && !ok) "Check classification and issue price"],
   [traceIf debt "Evidence of indebtedness"],[traceIf (insurer || t == .lifeAnnuity72) "Excluded §72 annuity"],
   [traceIf (t == .lifeAnnuity72) "Life-contingent"],[traceIf insurer "Issued by qualifying insurer"],
   [traceIf (t == .insurer72Cash) "Cash or annuity exchange"],
   [traceIf (t == .insurer72Beneficiary) "Beneficiary election"],[traceIf (t == .insurer72Plan) "Qualified plan"],
   [dateIf (ok && q.publicOffer) q.issuance],[dateIf (ok && privateCash) q.issuance],
   [dateIf (ok && !privateCash && !q.publicOffer) q.issuance],
   [traceIf exempt "Exempt obligation"],[traceIf q.exempt103 "Section 103"],
   [traceIf q.exemptRegardlessOfHolder "Holder-independent exemption"],
   [traceIf (t == .debtDistribution) "Corporate debt distribution treated as property issue"],
   [traceIf personal "Personal-use obligor exempt from §§1274 and 483"],
   [traceIf timing "Special timing"],[traceIf personal "Personal borrowing"],
   [traceIf personal "Acquisition or carrying debt"],[valueIf personal debtorOID],
   [traceIf (personal && q.debtorCashMethod) "Cash-method obligor"],
   [traceIf timing "Discount deductible only when paid, subject to other limits"],
   [dateIf personal q.issuance,traceIf personal "Substantially all use outside trade and §212"],
   [traceIf required "Check required legend"],[valueIf required n],[dateIf required q.issuance],
   [traceIf required "Set forth on instrument when required"],
   [traceIf (report && !q.publicOffer && !q.firstBuyerDisposed) "No legend required yet"],
   [traceIf issuer "Furnish public issue data"],[valueIf issuer n],[dateIf issuer q.issuance],
   [traceIf issuer "Supply prescribed information"],[traceIf (issuer && q.publicStrips) "Offeror treated as issuer"],
   [traceIf excepted "Outside subsection (c)"],[traceIf required "Check §6706"],
   [checkIf (!q.pricingDatesAndExclusionsVerified) "Resolve contingencies, variable rates and callable terms"]]

def bondAndWarrant (bondPart : Nat) : PricedIssue :=
  {terms := .publicPrice 100000,issuance := ⟨2025,4,1⟩,maturity := ⟨2029,4,1⟩,
   redemption := 100000,publicOffer := true,allocatedFMV := some (bondPart,100000),
   pricingDatesAndExclusionsVerified := true}

theorem unit_fmv_and_de_minimis :
    (discountAtIssue (bondAndWarrant 99000)).map (·.original) = some 1000 ∧
    (discountAtIssue (bondAndWarrant 99001)).map (·.original) = some 0 ∧
    (discountAtIssue {bondAndWarrant 99125 with weightedYearsIfInstallment := some (7,2)}).map
      (·.original) = some 875 ∧
    discountAtIssue (bondAndWarrant 100001) = none := by decide +kernel

inductive DebtPricingCases where
  | issueDiscount (facts : PricedIssue)
  | financeProperty (facts : SaleFinancing)
  | cashMethod (facts : SaleFinancing)
  | issueRecord (facts : PricedIssue)
  deriving Repr, ToJson, FromJson

def issuePricesPlan : DebtPricingCases → Plan TradeEffect
  | .issueDiscount x => ⟨"US:1273",issueDiscountRows x⟩
  | .financeProperty x => ⟨"US:1274",principalRows x⟩
  | .cashMethod x => ⟨"US:1274A",cashNoteRows x⟩
  | .issueRecord x => ⟨"US:1275",debtInstrumentRows x⟩

abbrev issuePricesRule := readPlan issuePricesPlan
theorem issuePrices_cases (k : String) (x : DebtPricingCases) (v : Judgments TradeEffect) :
    resolve (issuePricesRule k) x = some v ↔ permits (issuePricesRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
