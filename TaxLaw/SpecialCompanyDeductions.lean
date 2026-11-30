import TaxLaw.AlaskaTrustTransfers
import TaxLaw.ExportIncome2025

namespace TaxLaw.CorporateEarningsLaw
open Lean
open CodeConstructionLaw (Plan Judgments clause readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

def exportRows (x : ExportYear) : List Finding :=
  let ok := eligibleYear x && x.domesticEligibleCorporation
  let old := x.begins.year == 2025
  let e := exportAllowance x
  let sold := fun r : ExportReceipt => r.kind == .property
  let served := fun r : ExportReceipt => r.kind == .service
  let related := fun r : ExportReceipt => relatedCustomer r.customer
  let receipts := fun f => balanceIf ok (grossItems x f)
  let byKind := fun k => receipts (fun r => r.kind == k)
  let limited := ok && e.fdii+testedIncome x > x.taxableWithout250.toNat
  let income := amountIf ok
  [[clause ok False (.dollars (nominal250 x)),
    clause (¬eligibleYear x) False (.review "Verify tax year, substantiation, affiliated links, QBAI and allocations.")],
   [clause (ok ∧ old) False (.rationalDollars (3*e.retainedFDII) 8),
    clause ok old (.rationalDollars (3334*e.retainedFDII) 10000)],
   [clause (ok ∧ old) False (.rationalDollars (e.retainedGILTI+x.grossup78On951A) 2),
    clause ok old (.rationalDollars (2*(e.retainedGILTI+x.grossup78On951A)) 5)],
   income (testedIncome x), income x.grossup78On951A,
   instructionIf limited "Taxable income limits the foreign-derived and tested amounts.",
   income (e.fdii+testedIncome x), balanceIf ok x.taxableWithout250,
   amountIf limited (e.retainedFDII+e.retainedGILTI),
   amountIf limited (e.fdii+testedIncome x-x.taxableWithout250.toNat),
   amountIf limited (e.fdii-e.retainedFDII), amountIf limited (testedIncome x-e.retainedGILTI),
   -- (b)(1)–(2). The 2025 computation retains QBAI and the foreign ratio.
   [clause (ok ∧ old) False (.dollars (tangibleInvestment x)),
    clause (ok ∧ old) False (.dollars e.deemedIncome),clause ok False (.dollars e.fdii)],
   income (offshoreNet x),
   receipts (fun r => fromAbroad r && sold r),
   receipts (fun r => sold r && r.customer.notUSPerson),
   receipts (fun r => sold r && r.foreignUseEstablished),
   receipts (fun r => fromAbroad r && served r),
   instructionIf ok "Apply the rules for foreign use, services, ultimate recipients and related persons.",
   receipts (fun r => sold r && r.foreignUseEstablished),
   receipts (fun r => sold r && !related r && r.unrelatedFurtherUSProcessing),
   receipts (fun r => served r && !related r && r.unrelatedUSServiceIntermediary),
   receipts (fun r => sold r && related r && r.customer.notUSPerson && !sellsOffshore r),
   receipts (fun r => sold r && related r && r.ultimateUnrelatedForeignCustomer),
   receipts (fun r => related r && sellsOffshore r),
   instructionIf ok "Trace each component in the sale to a related party.",
   receipts (fun r => served r && related r && !r.relatedServiceDissimilarityEstablished),
   receipts related,
   receipts (fun r => !r.customer.modified1504Chain.isEmpty &&
     r.customer.modified1504Chain.all (fun link => DRD.held link 5001)),
   instructionIf ok "Test the group without §1504(b)(2) and (3) exclusions.",
   receipts (fun r => r.customer.noncorporateControl954d3),
   receipts (fun r => sold r && r.disposition.isNone),
   -- (b)(3). The June 2025 exclusion also covers deemed dispositions.
   income (eligibleNet x), receipts grossEligible, byKind .inclusion951a1, byKind .tested951A,
   byKind .financialServices, byKind .cfcDividend, byKind .domesticExtraction, byKind .foreignBranch,
   receipts barredSale, receipts (fun r => barredSale r && r.asset == .intangible367d),
   receipts (fun r => barredSale r && r.asset == .depreciableAmortizableOrDepletable),
   [clause ok False (.dollars (allocatedExpense x.begins.year x.allExpense)),
    clause (ok ∧ old) False (.dollars (x.allExpense.interest+x.allExpense.research))],
   byKind .domesticExtraction,
   instructionIf true "Apply Treasury rules for substantiation, property, services, annual bases and expense allocation."]

inductive SpecialAllowance where
  | trust247 (x : TrustContribution)
  | export250 (x : ExportYear)
  deriving Repr, FromJson, ToJson
def specialAllowancePlan : SpecialAllowance → Plan Effect
  | .trust247 x => ⟨"US:247",alaskaRows x⟩
  | .export250 x => ⟨"US:250",exportRows x⟩
abbrev companyAllowancesRule := readPlan specialAllowancePlan
theorem companyAllowances_cases (k : String) (q : SpecialAllowance) (v : Judgments Effect) :
    resolve (companyAllowancesRule k) q = some v ↔ permits (companyAllowancesRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
