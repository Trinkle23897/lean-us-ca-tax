import TaxLaw.EligibleForeignLevy

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open International (Accrual SplitTax)

structure TaxPaymentProof where
  gross : Accrual
  taxOnRefund : Nat
  interestPaidAbroadOnRefund : Nat
  relevantTaxYearEnd : California.Date
  totalForeignNet : Int
  byCountry : List Int
  requiredBondFurnishedIfAny : Bool
  deriving Repr, ToJson, FromJson
def taxesAsRefunded (x : TaxPaymentProof) :=
  {x.gross with refunded := x.gross.refunded-x.taxOnRefund}
def accrualProved (x : TaxPaymentProof) :=
  x.gross.totalsCountriesAndDetailsProved && x.taxOnRefund ≤ x.gross.refunded &&
    x.gross.refunded ≤ x.gross.amountPaid && x.relevantTaxYearEnd.valid &&
    x.byCountry.sum == x.totalForeignNet && x.requiredBondFurnishedIfAny &&
    (!(x.gross.unpaidAtTwoYearCutoff && x.gross.paymentSettled) || x.gross.subsequentlySettledAtPaymentDateFX)
def foreignPaymentRows (x : TaxPaymentProof) : List Finding :=
  let p := x.gross
  let ok := accrualProved x
  let due := International.accrualBasis p
  let changed := International.recalculate p
  let paidLate := due && p.unpaidAtTwoYearCutoff && p.subsequentlySettledAtPaymentDateFX
  let corrected := taxesAsRefunded x
  let current := International.takeTax corrected
  let refund := ok && p.refunded > 0
  [amountIf ok current ++ instructionIf due "All later credits on accrual basis. No deduction of credited taxes.",
   reviewIf (!ok) "Supply country allocation, tax and currency records, refund details and any required bond.",
   balanceIf ok x.totalForeignNet,countIf ok x.byCountry.length,instructionIf ok "Verification records established.",
   instructionIf changed "Redetermination required.",
   balanceIf (due && p.paymentSettled) ((p.amountPaid:Int)-p.priorAccrual),
   dateIf due (ISO.afterMonths x.relevantTaxYearEnd 24),amountIf refund p.refunded,
   instructionIf changed "Notify the Secretary and redetermine the affected years.",
   amountIf (ok && due && p.unpaidAtTwoYearCutoff) current,
   instructionIf paidLate "Payment after initial redetermination.",dateIf paidLate x.relevantTaxYearEnd,
   instructionIf paidLate "Use §986(a)(2)(A) payment-date translation.",
   instructionIf changed "Pay on notice and demand or allow credit/refund under §§6511 and 6402.",
   instructionIf (due && !p.paymentSettled) "A surety bond may be required.",
   amountIf refund corrected.refunded ++ amountIf refund x.interestPaidAbroadOnRefund ++
     instructionIf refund "No separate credit or deduction for tax on refund. Limit pre-refund interest to interest paid by the foreign jurisdiction."]

structure SplitOwnership where
  relatedIncomeTax : Nat
  splitterArrangement : Bool
  payorOwnsBP : Nat
  coveredOwnsBP : Nat
  relationship267or707 : Bool
  otherDesignation : Bool
  incomeTakenByCorrectPerson : Bool
  corporate245AIgnoringPfic : Bool
  passThrough : Bool
  deriving Repr, ToJson, FromJson
def splitTaxEvent (y : SplitOwnership) : SplitTax :=
  ⟨y.relatedIncomeTax,y.splitterArrangement,⟨max y.payorOwnsBP y.coveredOwnsBP,10000⟩,
   y.relationship267or707 || y.otherDesignation,y.incomeTakenByCorrectPerson⟩
def separationRows (y : SplitOwnership) : List Finding :=
  let x := splitTaxEvent y
  let ok := x.directOrIndirectUpOrDownShare.valid
  let split := ok && x.specifiedSplitArrangement && International.linked x
  let corp := split && y.corporate245AIgnoringPfic
  let withheld := International.suspended x
  let tell := instructionIf split
  [amountIf ok withheld ++ reviewIf (!ok) "Check direct and indirect vote or value percentages.",
   amountIf corp withheld,instructionIf corp "Suspend deemed-paid credit.",instructionIf corp "Suspend for §964(a) E&P.",
   amountIf corp (x.amountRelated-withheld),
   tell "Match year and payor.",instructionIf y.passThrough "Pass-through treatment.",
   instructionIf y.passThrough "Test at partner level or as prescribed for other pass-throughs.",
   amountIf (split && x.recognizedByCorrectParty) x.amountRelated ++
     tell "Preserve the separate §986(a) translation year.",
   tell "Check covered person and related income.",tell "Related income is or will be taken by a covered person.",
   amountIf ok x.amountRelated,tell "Trace income or earnings and profits to the corresponding tax.",
   instructionIf (ok && International.linked x) "Covered person.",
   ratioIf ok y.payorOwnsBP 10000,ratioIf ok y.coveredOwnsBP 10000,
   instructionIf y.relationship267or707 "Covered §267 or §707 relationship.",
   instructionIf y.otherDesignation "Covered by designation.",tell "Apply splitting guidance.",
   tell "Check exceptions.",tell "Apply hybrid instrument rules."]

def settledRefund : TaxPaymentProof :=
  ⟨⟨true,true,false,20000,20000,true,false,5000,false⟩,750,120,⟨2025,12,31⟩,80000,[80000],true⟩
def minoritySplitter (bp : Nat) : SplitOwnership :=
  ⟨4000,true,bp,0,false,false,false,false,false⟩
theorem refund_and_split_timings :
    International.takeTax (taxesAsRefunded settledRefund) = 15750 ∧
    International.suspended (splitTaxEvent (minoritySplitter 999)) = 0 ∧
    International.suspended (splitTaxEvent (minoritySplitter 1000)) = 4000 ∧
    International.suspended (splitTaxEvent {minoritySplitter 1000 with incomeTakenByCorrectPerson := true}) = 0 := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
