import TaxLaw.CheckCaliforniaPropertyRoll

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck

structure TenderTime where
  bill : PropertyCharge
  daysAfterFirstDue : Int
  currentRollDefaultDeclared : Bool
  firstAlreadyPaid : Bool
  firstPaidWithSecond : Bool
  priorRealPropertyDelinquency : Bool
  supervisorsAnnualDiscountedSecondCents : Option Nat
  deriving Repr, ToJson, FromJson

structure TenderRights where
  expressEntireTaxWindow : Bool
  expressFirstSeparateWindow : Bool
  priorPaymentConditionForSecondSatisfied : Bool
  mustAcceptOtherwiseProperCurrentTaxesDespiteOlderDelinquency : Bool
  acceptanceImpairsOlderDefaultLienSale : Bool
  deriving Repr, DecidableEq, ToJson

def tenderRun (alt : Bool) (x : TenderTime) : Outcome TenderRights :=
  let regular := realty x.bill.kind
  let openNow := x.daysAfterFirstDue ≥ 0 && !x.currentRollDefaultDeclared
  ordinaryWhen (alternative x.bill.roll == alt && x.bill.securedRoll && (alt || regular))
    ⟨if alt then x.daysAfterFirstDue == 0 else openNow,alt && openNow,x.firstAlreadyPaid,
       x.priorRealPropertyDelinquency,false⟩

def tenderLaw (alt : Bool) (x : TenderTime) : Outcome TenderRights → Prop :=
  effectLaw (x.bill.securedRoll ∧ (alt ↔ supervisorsOrdered x.bill.roll) ∧
    (alt ∨ x.bill.kind ∈ [PropertyClass.realEstate,.possessoryInterest])) fun e =>
    (e.expressEntireTaxWindow ↔ (alt ∧ x.daysAfterFirstDue = 0) ∨
       (¬alt ∧ ¬x.currentRollDefaultDeclared ∧ 0 ≤ x.daysAfterFirstDue)) ∧
    (e.expressFirstSeparateWindow ↔ ¬x.currentRollDefaultDeclared ∧ 0 ≤ x.daysAfterFirstDue ∧ alt) ∧
    e.priorPaymentConditionForSecondSatisfied = x.firstAlreadyPaid ∧
    e.mustAcceptOtherwiseProperCurrentTaxesDespiteOlderDelinquency = x.priorRealPropertyDelinquency ∧
    ¬e.acceptanceImpairsOlderDefaultLienSale

theorem tender_agrees (alt : Bool) (x : TenderTime) (y : Outcome TenderRights) :
    tenderRun alt x = y ↔ tenderLaw alt x y := by
  apply effect_agrees
  · simp [realty,← alternative_agrees]; grind
  · rintro ⟨a,b,c,d,e⟩
    rw [TenderRights.mk.injEq,bool_equivalence _ a,bool_equivalence _ b]
    cases alt <;> simp <;> grind

def tenderExample (alt : Bool) : TenderTime :=
  ⟨parcelBill alt,0,false,true,false,true,some 4850⟩

def tender (alt : Bool) : Rule :=
  rule (tenderLaw alt) (tenderRun alt) (tender_agrees alt) (tenderExample alt)

def discountedRun (x : TenderTime) : Outcome Nat :=
  if x.bill.securedRoll && realty x.bill.kind && x.daysAfterFirstDue ≤ 0 &&
     (x.firstAlreadyPaid || x.firstPaidWithSecond) then
    match x.supervisorsAnnualDiscountedSecondCents with
    | some price => .ordinary price
    | none => .outside
  else .outside

def discountedLaw (x : TenderTime) (y : Outcome Nat) : Prop :=
  let early := x.daysAfterFirstDue ≤ 0 ∧ (x.bill.kind = .realEstate ∨ x.bill.kind = .possessoryInterest) ∧
    x.bill.securedRoll ∧ (x.firstPaidWithSecond ∨ x.firstAlreadyPaid)
  match y with
  | .ordinary amountToAccept => early ∧ x.supervisorsAnnualDiscountedSecondCents = some amountToAccept
  | .outside => ¬early ∨ x.supervisorsAnnualDiscountedSecondCents = none
  | _ => False

theorem discounted_agrees (x : TenderTime) (y : Outcome Nat) : discountedRun x = y ↔ discountedLaw x y := by
  cases h : x.supervisorsAnnualDiscountedSecondCents <;> cases y <;>
    simp [discountedRun,discountedLaw,h,realty] <;> grind

def discounted : Rule := rule discountedLaw discountedRun discounted_agrees (tenderExample false)

structure PaymentReceipt where
  fiscalYear : SecuredYear
  installment : Nat
  propertyDescription : String
  amountPaidCents : Nat
  paidCash : Bool
  payerRequestedAtPayment : Bool
  deriving Repr, ToJson, FromJson

inductive ReceiptRequirement where
  | givePayerFreeReceipt (paidCents fiscalYearStart installment : Nat) (property : String)
  deriving Repr, DecidableEq, ToJson

def receiptRun (x : PaymentReceipt) : Outcome ReceiptRequirement :=
  ordinaryWhen (x.amountPaidCents > 0 && (x.paidCash || x.payerRequestedAtPayment))
    (.givePayerFreeReceipt x.amountPaidCents x.fiscalYear.start x.installment x.propertyDescription)

def receiptLaw (x : PaymentReceipt) : Outcome ReceiptRequirement → Prop :=
  effectLaw ((x.payerRequestedAtPayment ∨ x.paidCash) ∧ x.amountPaidCents ≠ 0) fun
    | .givePayerFreeReceipt amount fiscal installment description =>
      fiscal = x.fiscalYear.start ∧ installment = x.installment ∧ description = x.propertyDescription ∧
        amount = x.amountPaidCents

theorem receipt_agrees (x : PaymentReceipt) (y : Outcome ReceiptRequirement) :
    receiptRun x = y ↔ receiptLaw x y := by
  apply effect_agrees
  · simp; grind
  · rintro ⟨a,b,c,d⟩; simp; grind

def receipt : Rule := rule receiptLaw receiptRun receipt_agrees ⟨.starting2025,1,"Parcel A",50001,true,false⟩

theorem late_first_payment_is_distinct :
    tenderRun true {tenderExample true with daysAfterFirstDue := 1, firstAlreadyPaid := false} =
      .ordinary ⟨false,true,false,true,false⟩ ∧
    discountedRun {tenderExample true with daysAfterFirstDue := 1} = .outside ∧
    discountedRun {tenderExample true with firstAlreadyPaid := false} = .outside ∧
    discountedRun (tenderExample true) = .ordinary 4850 := by decide +kernel

end TaxLaw.CheckCalifornia
