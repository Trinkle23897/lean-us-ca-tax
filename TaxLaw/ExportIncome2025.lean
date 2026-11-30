import TaxLaw.DividendDeductionScreens

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)

-- Public Law 119-21 §§70321–70323. The disposition rule is effective
-- after June 16, 2025. The rate, QBAI and expense changes depend on the
-- start of the taxable year. Amounts follow whole-dollar Form 8993 lines.
structure Customer where
  notUSPerson : Bool := false
  modified1504Chain : List DRD.Stake := []
  noncorporateControl954d3 : Bool := false
  relatedByOtherEstablishedPath : Bool := false
  deriving Repr, FromJson, ToJson
def relatedCustomer (x : Customer) :=
  x.noncorporateControl954d3 || x.relatedByOtherEstablishedPath ||
    (!x.modified1504Chain.isEmpty && x.modified1504Chain.all (fun u => DRD.held u 5001))

inductive ReceiptKind where
  | inclusion951a1 | tested951A | financialServices | cfcDividend
  | domesticExtraction | foreignBranch | property | service | other
  deriving Repr, FromJson, ToJson, DecidableEq
inductive AssetClass where
  | ordinary | intangible367d | depreciableAmortizableOrDepletable
  deriving Repr, FromJson, ToJson, DecidableEq
structure ExportReceipt where
  kind : ReceiptKind
  asset : AssetClass := .ordinary
  grossNetOfGoods : Int
  customer : Customer := {}
  -- Include deemed dispositions and §367(d) on their actual date.
  -- A genuine license or lease can be an export without a disposition.
  disposition : Option Date := none
  secretaryException : Bool := false
  foreignUseEstablished : Bool := false
  unrelatedFurtherUSProcessing : Bool := false
  ultimateUnrelatedForeignCustomer : Bool := false
  serviceRecipientOrPropertyOutsideEstablished : Bool := false
  unrelatedUSServiceIntermediary : Bool := false
  relatedServiceDissimilarityEstablished : Bool := false
  deriving Repr, FromJson, ToJson
def barredSale (r : ExportReceipt) :=
  r.kind == .property && !r.secretaryException &&
    r.disposition.any (fun d => DRD.juneException d.stamp (r.asset != .ordinary))
def grossEligible (r : ExportReceipt) :=
  match r.kind with
  | .property => !barredSale r
  | .service | .other => true
  | _ => false
def sellsOffshore (r : ExportReceipt) :=
  r.kind == .property && r.customer.notUSPerson && r.foreignUseEstablished &&
    if relatedCustomer r.customer then r.ultimateUnrelatedForeignCustomer else !r.unrelatedFurtherUSProcessing
def servesOffshore (r : ExportReceipt) :=
  r.kind == .service && r.serviceRecipientOrPropertyOutsideEstablished &&
    if relatedCustomer r.customer then r.relatedServiceDissimilarityEstablished else !r.unrelatedUSServiceIntermediary
def fromAbroad (r : ExportReceipt) := grossEligible r && (sellsOffshore r || servesOffshore r)

structure AllocatedExpense where
  otherIncludingTaxes : Nat := 0
  interest : Nat := 0
  research : Nat := 0
  deriving Repr, FromJson, ToJson
def allocatedExpense (year : Nat) (x : AllocatedExpense) :=
  x.otherIncludingTaxes + if year ≤ 2025 then x.interest+x.research else 0
structure ExportYear where
  begins : Date
  domesticEligibleCorporation : Bool
  receipts : List ExportReceipt
  allExpense : AllocatedExpense
  foreignExpense : AllocatedExpense
  -- Four quarter-end specified bases for a full year, or the
  -- independently established short-year amount as one entry.
  tangibleBases : List Nat
  partnershipQBAI : Nat := 0
  grossup78On951A : Nat
  taxableWithout250 : Int
  groupingAllocationsAndEvidenceConfirmed : Bool
  deriving Repr, FromJson, ToJson
def grossItems (x : ExportYear) (f : ExportReceipt → Bool) :=
  ((x.receipts.filter f).map ExportReceipt.grossNetOfGoods).sum
def eligibleNet (x : ExportYear) :=
  (grossItems x grossEligible - allocatedExpense x.begins.year x.allExpense).toNat
def offshoreNet (x : ExportYear) :=
  (grossItems x fromAbroad - allocatedExpense x.begins.year x.foreignExpense).toNat
def tangibleInvestment (x : ExportYear) :=
  DRD.ratio 1 x.tangibleBases.length x.tangibleBases.sum + x.partnershipQBAI
def testedIncome (x : ExportYear) := (grossItems x (fun r => r.kind == .tested951A)).toNat
def eligibleYear (x : ExportYear) :=
  x.begins.valid && (x.begins.year == 2025 || x.begins.year == 2026) &&
  x.groupingAllocationsAndEvidenceConfirmed &&
  (x.begins.year == 2026 || x.tangibleBases.length == 4 || x.tangibleBases.length == 1) &&
  x.receipts.all (fun r => r.disposition.all (·.valid) && r.customer.modified1504Chain.all DRD.validStake) &&
  allocatedExpense x.begins.year x.foreignExpense ≤ allocatedExpense x.begins.year x.allExpense
def former250 (x : ExportYear) : DRD.IntangibleIncome :=
  ⟨eligibleNet x,offshoreNet x,tangibleInvestment x,testedIncome x,x.grossup78On951A,x.taxableWithout250⟩
def exportAllowance (x : ExportYear) : DRD.Provisional :=
  if !x.domesticEligibleCorporation then ⟨0,0,0,0,0,0⟩
  else if x.begins.year ≤ 2025 then DRD.initial250 (former250 x)
  else
    let f := min (eligibleNet x) (offshoreNet x)
    let p := DRD.limited f (testedIncome x) x.taxableWithout250.toNat
    ⟨eligibleNet x,f,p.1,p.2,DRD.ratio 3334 10000 p.1,DRD.ratio 40 100 (p.2+x.grossup78On951A)⟩
def nominal250 (x : ExportYear) :=
  let a := exportAllowance x
  a.fdiiDeduction+a.giltiDeduction
theorem preserves_2025 (x : ExportYear) (y : x.begins.year = 2025) (h : x.domesticEligibleCorporation) :
    exportAllowance x = DRD.initial250 (former250 x) ∧
    (exportAllowance x).retainedFDII + (exportAllowance x).retainedGILTI ≤ x.taxableWithout250.toNat := by
  have eq : exportAllowance x = DRD.initial250 (former250 x) := by simp [exportAllowance,y,h]
  rw [eq]
  exact ⟨rfl,DRD.intangible_limit (former250 x)⟩

def sampleExport (day : Nat) : ExportYear :=
  let asset : ExportReceipt :=
    {kind := .property, asset := .depreciableAmortizableOrDepletable,
     grossNetOfGoods := 10000, customer := {notUSPerson := true},
     disposition := some ⟨2025,6,day⟩, foreignUseEstablished := true}
  let service : ExportReceipt :=
    {kind := .service, grossNetOfGoods := 90000, serviceRecipientOrPropertyOutsideEstablished := true}
  {begins := ⟨2025,1,1⟩, domesticEligibleCorporation := true,
   receipts := [asset,service,{kind := .tested951A, grossNetOfGoods := 40000}],
   allExpense := ⟨10000,5000,5000⟩, foreignExpense := ⟨10000,5000,5000⟩,
   tangibleBases := [100000,100000,100000,100000],
   grossup78On951A := 4000, taxableWithout250 := 110000, groupingAllocationsAndEvidenceConfirmed := true}
def nextExportYear : ExportYear :=
  let x := sampleExport 17
  {x with begins := ⟨2026,1,1⟩, receipts := x.receipts.drop 1, taxableWithout250 := 120000}
theorem two_effective_dates :
    let before := sampleExport 16
    let after := sampleExport 17
    eligibleYear before ∧ eligibleYear after ∧ eligibleYear nextExportYear ∧
    eligibleNet before = 80000 ∧ eligibleNet after = 70000 ∧ eligibleNet nextExportYear = 80000 ∧
    nominal250 before = 48250 ∧ nominal250 after = 44500 ∧ nominal250 nextExportYear = 44272 :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
