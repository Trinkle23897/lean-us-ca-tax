import TaxLaw.ResidenceDeductions
import TaxLaw.InventoryReturn
import TaxLaw.MarketBooks

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

structure AnnualGoods where
  taxYear : Nat
  inventoryNecessaryAndPrescribed : Bool
  countAfterClose : Bool
  everyLocationRegularConsistent : Bool
  adjustsEstimatesAndInventory : Bool
  prohibitedTaxShelter : Bool
  corporateOrPartnership : Bool
  aggregatedBusinessesAndPredecessorsVerified : Bool
  previous : List Interest.Receipts
  nonIncidentalSupplies : Bool
  afs451 : Bool
  matchesAFS : Bool
  matchesRegularBooks : Bool
  methodChange : Bool
  stateOverride : Bool
  electedState2018 : Bool
  deriving Repr, ToJson, FromJson

def receiptYearsValid (ys : List Interest.Receipts) :=
  !ys.isEmpty && ys.length ≤ 3 &&
  ys.all (fun r => r.months > 0 && r.months ≤ 12 && r.gross ≥ r.returnsAndAllowances)
def eligible471 (x : AnnualGoods) :=
  !x.prohibitedTaxShelter && Interest.small x.previous
def booksConform (x : AnnualGoods) :=
  if x.afs451 then x.matchesAFS else x.matchesRegularBooks
def appliesCA471 (x : AnnualGoods) :=
  !x.stateOverride && (x.taxYear ≥ 2019 || (x.taxYear == 2018 && x.electedState2018))

def inventoryBasisRows (x : AnnualGoods) : List EstimateLine :=
  let known := x.taxYear == 2025 && x.aggregatedBusinessesAndPredecessorsVerified &&
    receiptYearsValid x.previous
  let small := known && eligible471 x
  let safe := x.countAfterClose && x.everyLocationRegularConsistent && x.adjustsEstimatesAndInventory
  [taxUnless (known && x.inventoryNecessaryAndPrescribed) small
     "Apply the prescribed trade practice clearly reflecting income." ++
     missingEstimate (!known) "Verify aggregated receipts for all prior operating years and this year's dollar limit.",
   taxLine safe "A delayed physical check of shrinkage alone does not invalidate the method.",
   taxLine x.everyLocationRegularConsistent "Regular physical counts at each location.",
   taxLine x.adjustsEstimatesAndInventory "Correct the inventory and estimates in both directions.",
   taxUnless (known && Interest.small x.previous) x.prohibitedTaxShelter "Eligible under §448(c).",
   taxLine small "Exempt from §471(a).",
   taxLine (small && (x.nonIncidentalSupplies || booksConform x)) "Method satisfies the statutory safe harbor.",
   taxLine (small && x.nonIncidentalSupplies) "Non-incidental materials and supplies.",
   taxLine (small && booksConform x) (if x.afs451 then "Use the financial statement." else "Use regular books and records."),
   taxLine x.afs451 "Applicable §451(b)(3) financial statement.",
   taxLine (!x.corporateOrPartnership) "Apply the receipts test to each trade as prescribed, including aggregation.",
   taxLine (small && x.methodChange) "Apply §481 as a taxpayer-initiated change with consent.",
   taxLine true "Independently test direct and indirect capitalization under §263A."]

def stateInventoryRows (x : AnnualGoods) : List EstimateLine :=
  let adopt := appliesCA471 x
  [taxUnless true x.stateOverride "California applies §471 to corporations.",
   taxUnless (x.taxYear ≥ 2019) x.stateOverride "Apply the §13102(c) inventory amendments.",
   taxLine (adopt && x.methodChange) "Treat the qualifying §24721 method change as initiated with FTB consent.",
   taxLine (!x.stateOverride) "Disregard the federal §13102(e)(1) effective date.",
   taxLine (adopt && x.taxYear == 2018) "Elected early application for 2018.",
   taxUnless true x.stateOverride "Use §472 for LIFO."]

structure StockPolicy where
  inventory : Accounts.Inventory
  groupUnderModified1504 : Bool := false
  statementsCombined : Bool := false
  groupRegulatoryException : Bool := false
  ownerReportsDeparted : Bool := false
  creditReportsDeparted : Bool := false
  relatedOwnerReportsDeparted : Bool := false
  relatedCreditReportsDeparted : Bool := false
  compelledChangeEffective : Bool := false
  approvedChangeEffective : Bool := false
  deriving Repr, ToJson, FromJson

def consolidated472 (p : StockPolicy) :=
  (p.groupUnderModified1504 || p.statementsCombined) && !p.groupRegulatoryException
def creditMismatch (p : StockPolicy) :=
  p.creditReportsDeparted || (consolidated472 p && p.relatedCreditReportsDeparted)
def ownerMismatch (p : StockPolicy) :=
  p.ownerReportsDeparted || (consolidated472 p && p.relatedOwnerReportsDeparted)
def stockPolicy (p : StockPolicy) : Accounts.Inventory :=
  let conflict := creditMismatch p || ownerMismatch p
  { p.inventory with
    enteredValidly := p.inventory.enteredValidly && !(p.inventory.firstYear && conflict)
    laterChangeAuthorizedOrCompelled := p.inventory.laterChangeAuthorizedOrCompelled ||
      p.approvedChangeEffective || (conflict && p.compelledChangeEffective) }

theorem credit_reporting_first_year (p : StockPolicy)
    (start : p.inventory.firstYear) (group : consolidated472 p)
    (bad : p.relatedCreditReportsDeparted) : Accounts.inLifo (stockPolicy p) = false := by
  simp [Accounts.inLifo,stockPolicy,creditMismatch,start,group,bad]

def lifoRows (p : StockPolicy) : List EstimateLine :=
  let s := stockPolicy p
  let valid := (Accounts.reportStock s).toOption.isSome
  let useMethod := valid && Accounts.inLifo s
  let old := useMethod && !Accounts.simplified s
  let first := old && s.firstYear
  let costs := Accounts.costOfLayers s
  let adjustment := costs.2.2
  [taxLine useMethod "Use the approved LIFO application for the specified goods." ++
     missingEstimate (!valid) "Verify physical layers, prices, reporting and receipt groups.",
   numbers old s.onHand,
   baseLine old costs.1 ++ taxLine old "Value the oldest layers remaining at closing.",
   baseLine old costs.2.1 ++ taxLine old "Report the corresponding cost sold.",
   baseLine first (s.older.map Accounts.Layer.extendedCost).sum ++
     taxLine first "Average the opening cost as one layer.",
   taxUnless (s.firstYear && valid) (ownerMismatch p || creditMismatch p)
      "First-year reporting respects §§472(b)(1) and (3).",
   taxLine (ownerMismatch p) "Departure on an owner or beneficiary report.",
   taxLine (creditMismatch p) "Departure on a credit statement.",
   [clause first False (.signedDollars adjustment)] ++ taxLine first "Recognize one third in each of three years.",
   taxUnless (!s.firstYear && s.enteredValidly) s.laterChangeAuthorizedOrCompelled "Continue LIFO.",
   taxLine p.approvedChangeEffective "Authorized change.",
   taxLine (p.compelledChangeEffective && (ownerMismatch p || creditMismatch p))
     "Change compelled upon a finding of reporting nonconformity.",
   taxLine s.laterChangeAuthorizedOrCompelled "Use the prescribed alternative and change procedures.",
   taxLine useMethod "Use authorized published government indexes under regulations.",
   taxUnless (p.groupUnderModified1504 || p.statementsCombined) p.groupRegulatoryException
     "Test group reports as one taxpayer.",
   taxLine (consolidated472 p) "Financially related corporations.",
   taxLine p.groupUnderModified1504 "Substitute 50% in §1504(a) and disregard §1504(b).",
   taxLine p.statementsCombined "Entities combined or consolidated for reporting."]

def stockFacts (first : Bool) : StockPolicy :=
  {inventory:={Accounts.lifoCase first false with
    older := [⟨100,8000⟩,⟨100,12000⟩]
    purchases := [⟨50,7000⟩]
    openingBook := if first then 18500 else 20000 }}

def ordinaryGoods : AnnualGoods :=
  ⟨2025,true,true,true,true,false,true,true,
   [⟨12,30000000,0⟩,⟨12,31000000,0⟩,⟨6,16000000,0⟩],false,true,true,false,true,false,false⟩

end TaxLaw.IncomeDeductionsLaw
