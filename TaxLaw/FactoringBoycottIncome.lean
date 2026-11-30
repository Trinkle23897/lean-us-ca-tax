import TaxLaw.ForeignPaymentYears

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open International (Boycott Restricted)

structure ForeignActivityTotals where
  purchases : Nat
  sales : Nat
  payroll : Nat
  deriving Repr, ToJson, FromJson
def operationBase (p : ForeignActivityTotals) := p.purchases+p.sales+p.payroll
inductive ApprovedCondition where
  | usSanctioned | specifiedImportBan | specifiedExportBan | none
  deriving Repr, DecidableEq, ToJson, FromJson
structure GroupCooperation where
  condition : Restricted
  approved : ApprovedCondition
  coveredOperations : Bool
  onQuarterlyList : Bool
  knowsOrShouldKnow : Bool
  requested : Bool
  controls304 : Bool
  covered : ForeignActivityTotals
  allForeign : ForeignActivityTotals
  specificAmounts908and952and995 : Option (Nat × Nat × Nat)
  otherwiseAllowableCredit : Nat
  remainingCFCIncome : Nat
  remainingDISCIncome : Nat
  completelyIndependentOperations : Bool
  requestedDetermination : Bool
  willfullyOmittedReport : Bool
  groupTotalsAndSpecificAttributionConfirmed : Bool
  deriving Repr, ToJson, FromJson
def internationalFactor (q : GroupCooperation) : Markets.Fraction :=
  ⟨operationBase q.covered,operationBase q.allForeign⟩
def cooperationFacts (x : GroupCooperation) : Boycott :=
  ⟨x.coveredOperations,x.onQuarterlyList || x.knowsOrShouldKnow,x.requested,x.condition,x.approved != .none,
   x.completelyIndependentOperations,internationalFactor x,x.specificAmounts908and952and995.map Prod.fst,
   x.willfullyOmittedReport⟩
def boycottAmounts (x : GroupCooperation) : Option (Nat × Nat × Nat) := do
  let q := cooperationFacts x
  guard x.groupTotalsAndSpecificAttributionConfirmed
  if !International.participates q || x.completelyIndependentOperations then return (0,0,0)
  let c := x.covered
  let w := x.allForeign
  if let some direct := x.specificAmounts908and952and995 then
    guard (direct.1 ≤ x.otherwiseAllowableCredit && direct.2.1 ≤ x.remainingCFCIncome && direct.2.2 ≤ x.remainingDISCIncome)
    return direct
  guard ((internationalFactor x).valid && c.purchases ≤ w.purchases && c.sales ≤ w.sales && c.payroll ≤ w.payroll)
  return (International.affectedTax q x.otherwiseAllowableCredit,
          International.weight x.remainingCFCIncome (internationalFactor x),
          International.weight x.remainingDISCIncome (internationalFactor x))
def cooperationReduction (x : GroupCooperation) : List Finding :=
  let r := boycottAmounts x
  let lost := (r.getD (0,0,0)).1
  let q := internationalFactor x
  [amountIf r.isSome lost ++ reviewIf r.isNone "Verify group and specific attribution, or purchases, sales and payroll.",
   amountIf r.isSome x.otherwiseAllowableCredit,
   ratioIf (r.isSome && x.specificAmounts908and952and995.isNone) q.owned q.total,
   instructionIf (r.isSome && lost > 0) "Disapply §§275(a)(4) and 78 to the disallowed amount."]

def operations999Rows (x : GroupCooperation) : List Finding :=
  let q := cooperationFacts x
  let report := International.reportOperations q
  let joins := International.participates q
  let cond := fun k => instructionIf (x.condition == k && joins)
  let f := internationalFactor x
  let r := boycottAmounts x
  let t := r.getD (0,0,0)
  let result := amountIf r.isSome t.1 ++ amountIf r.isSome t.2.1 ++ amountIf r.isSome t.2.2
  let sanction := (International.annualReport q).2.2.2.isSome
  [instructionIf report "Report covered group operations.",
   instructionIf (report && x.onQuarterlyList) "On applicable quarterly list.",
   instructionIf (report && !x.onQuarterlyList) "Actual or constructive knowledge.",
   instructionIf report "Only U.S. shareholders report for a foreign corporation.",
   instructionIf (International.reportConduct q) "Report cooperation or request and describe the operation.",
   instructionIf true "Use applicable country lists updated at least quarterly.",
   instructionIf joins "Extend to the group and participating jurisdictions subject to demonstrated separation.",
   instructionIf x.completelyIndependentOperations "Clearly identifiable uninvolved operation.",
   instructionIf x.completelyIndependentOperations "Exclusion can apply within or across countries.",
   instructionIf joins "Covered agreement.",instructionIf (joins && x.condition != .shippingOrInsurance) "Condition of doing business.",
   cond .countryOrBusiness "Restrictions on the country or its nationals.",
   cond .domesticTradingPerson "Restrictions on U.S. trading persons.",
   cond .managementOrOwnership "Restrictions by owner or manager characteristics.",
   cond .employees "Restrictions on employees.",cond .shippingOrInsurance "Condition on carrier or insurer.",
   instructionIf (x.approved != .none) "Statutory exception.",
   instructionIf (x.approved == .usSanctioned) "U.S.-sanctioned restriction.",
   instructionIf (x.approved == .specifiedImportBan) "Qualifying import restriction.",
   instructionIf (x.approved == .specifiedExportBan) "Qualifying export restriction.",
   ratioIf (r.isSome && x.specificAmounts908and952and995.isNone) f.owned f.total ++ result ++
     reviewIf r.isNone "Check group receipts and properly attributed amounts for §§908, 952 and 995.",
   instructionIf x.specificAmounts908and952and995.isSome "Demonstrated attribution replaces the factor.",
   amountIf r.isSome f.total,instructionIf x.requestedDetermination "Secretary determines status and may defer until year end.",
   instructionIf x.controls304 "§304(c) control.",instructionIf x.controls304 "Presume owner participates if corporation does.",
   instructionIf x.controls304 "Presume corporation participates if owner does.",
   instructionIf sanction "Additional criminal maxima on willful reporting failure are $25,000, one year, or both."]

def reportedAgreement (agreed : Bool) : GroupCooperation :=
  ⟨if agreed then .shippingOrInsurance else .other,.none,true,true,true,true,false,
   ⟨40000,380000,40000⟩,⟨660000,1500000,140000⟩,none,18000,70000,90000,false,false,false,true⟩
theorem requests_and_agreements_separate :
    International.reportConduct (cooperationFacts (reportedAgreement false)) = true ∧
    boycottAmounts (reportedAgreement false) = some (0,0,0) ∧
    boycottAmounts (reportedAgreement true) = some (3600,14000,18000) := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
