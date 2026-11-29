import TaxLaw.Whole
import TaxLaw.Secured

namespace TaxLaw.LocalReading
open Evidence

/-! Necessary statutory tests, before any other rule grants relief.
    These are limited models of selected complete RTC texts. -/
inductive Kind
  | ownership | credentials (useTax : Bool) | form (useTax : Bool) | taxedSale
  | penalty (second : Bool)

def sectionId : Kind → String
  | .ownership => "60"
  | .credentials useTax => if useTax then "6242" else "6092"
  | .form useTax => if useTax then "6243" else "6093"
  | .taxedSale => "6401"
  | .penalty second => if second then "2618" else "2617"

def wording : Kind → String
  | .ownership =>
    "A “change in ownership” means a transfer of a present interest in real property, including the beneficial use thereof, the value of which is substantially equal to the value of the fee interest."
  | .credentials useTax =>
    "The certificate relieves the " ++
    (if useTax then "person selling the property from the duty of collecting the use tax" else "seller from liability for sales tax") ++
    " only if taken in good faith from a person who is engaged in the business of selling tangible personal property and who holds the permit provided for " ++
    (if useTax then "by Article 2 (commencing with Section 6066) of Chapter 2 of this part."
    else "in Article 2 (commencing with Section 6066) of this chapter.")
  | .form _ =>
    "The certificate shall be signed by and bear the name and address of the purchaser, shall indicate the number of the permit issued to the purchaser, and shall indicate the general character of the tangible personal property sold by the purchaser in the regular course of business. The certificate shall be substantially in such form as the board may prescribe."
  | .taxedSale =>
    "The storage, use, or other consumption in this state of property, the gross receipts from the sale of which the purchaser establishes to the satisfaction of the board were included in the measure of the sales tax, is exempted from the use tax; provided, however, that this exemption does not extend to the possession of, or the exercise of any right or power over, tangible personal property by a lessee under a lease."
  | .penalty second =>
    (if second then "The second half of taxes on real property, if unpaid, is" else "All taxes due November 1, if unpaid, are") ++
    " delinquent at 5 p.m., or the close of business, whichever is later, on " ++
    (if second then "April" else "December") ++ " " ++ toString (Secured.dateOfDelinquency second).day ++
    ", and thereafter a delinquent penalty of 10 percent attaches to " ++ (if second then "it." else "them.")

structure Printed where
  kind : Kind
  version : Anchor
  edition : String
  operativeBody : List (String × String)
  key : version.key = "CA:" ++ sectionId kind ++ "@" ++ edition
  sameText : operativeBody = [(version.key ++ "/0",wording kind)]

def feeTransfer (t : Realty.Transfer) :=
  t.presentInterest && t.beneficialUse && t.substantiallyFee

theorem changed (t : Realty.Transfer) :
    Rules.Clauses (feeTransfer t) (t.exception ≠ .none) false true false (Realty.presumptive t) := by
  have := Realty.transfer_conditions t
  unfold feeTransfer Rules.Clauses
  grind

def necessary (form : Bool) (x : Retail.Certificate) :=
  if form then x.signedNameAddressPermitNumber && x.describesOrdinaryGoods && x.substantiallyInRequiredForm
  else x.takenInGoodFaith && x.buyerSellsTangibleGoods && x.buyerHoldsPermit

def met (form : Bool) (c : Retail.Certificate) := c.forResale && necessary form c

theorem certificate_test (form : Bool) (c : Retail.Certificate) :
    Rules.Clauses c.forResale (necessary form c = false) false true false (met form c) := by
  unfold Rules.Clauses met; grind

theorem both_required (date : California.Date) (c : Retail.Certificate) :
    Retail.treatment date (.resale c) = .ok .forResale ↔ met true c ∧ met false c := by
  unfold Retail.treatment
  simp [Retail.resaleProof,met,necessary]
  grind

structure Use where
  consumedHere : Bool
  salesReceiptsEstablishedToBoard : Bool
  lesseePossessionOrExercise : Bool

def exemptUse (x : Use) : Bool :=
  x.consumedHere && x.salesReceiptsEstablishedToBoard && !x.lesseePossessionOrExercise

theorem lessee_exception (u : Use) :
    Rules.Clauses (u.consumedHere ∧ u.salesReceiptsEstablishedToBoard)
      u.lesseePossessionOrExercise false true false (exemptUse u) := by
  unfold Rules.Clauses exemptUse; grind

structure Installment where
  amount : Nat
  p : Secured.Term
  day : California.Date

def timely (t : Installment) :=
  Secured.timely ⟨t.day,Secured.closing t.p.effectiveClosingMinute⟩ t.p.received

def assessed (second : Bool) (t : Installment) : Bool :=
  Secured.adjusted second t.p.nonBusinessDates == some t.day && t.amount > 0

def beforeWaiver (second : Bool) (t : Installment) :=
  if assessed second t then Secured.gross t.amount 0 (!timely t) false else 0

theorem gross_penalty (second : Bool) (t : Installment) :
    Rules.Clauses (assessed second t) (timely t) 0 (California.ppm t.amount 100000)
      0 (beforeWaiver second t) := by
  unfold Rules.Clauses beforeWaiver Secured.gross California.Property.delinquencyCents assessed
  grind

theorem ordinary_deadlines (m : Nat) :
    Secured.dueDate false = ⟨2025,11,1⟩ ∧ Secured.dueDate true = ⟨2026,2,1⟩ ∧
      Secured.dateOfDelinquency false = ⟨2025,12,10⟩ ∧ Secured.dateOfDelinquency true = ⟨2026,4,10⟩ ∧
      Secured.closing m = max 1020 m := ⟨rfl,rfl,rfl,rfl,rfl⟩

structure Reading where
  spec : Whole.Specification
  run : spec.Case → spec.Effect
  correct : ∀ x, Rules.Clauses (spec.applies x) (spec.exception x) (spec.outside x)
    (spec.ordinary x) (spec.special x) (run x)

def credentialModel (form : Bool) : Reading :=
  ⟨⟨Retail.Certificate,Bool,(fun x => x.forResale),(fun x => necessary form x = false),
    (fun _ => false),(fun _ => true),(fun _ => false)⟩,met form,certificate_test form⟩

def model : Kind → Reading
  | .ownership => ⟨⟨Realty.Transfer,Bool,(fun t => feeTransfer t),(fun t => t.exception ≠ .none),
      (fun _ => false),(fun _ => true),(fun _ => false)⟩,Realty.presumptive,changed⟩
  | .credentials _ => credentialModel false
  | .form _ => credentialModel true
  | .taxedSale => ⟨⟨Use,Bool,(fun x => x.consumedHere ∧ x.salesReceiptsEstablishedToBoard),
      (fun x => x.lesseePossessionOrExercise),(fun _ => false),(fun _ => true),
      (fun _ => false)⟩,exemptUse,lessee_exception⟩
  | .penalty second => ⟨⟨Installment,Nat,(fun x => assessed second x),(fun x => timely x),
      (fun _ => 0),(fun x => California.ppm x.amount 100000),(fun _ => 0)⟩,
      beforeWaiver second,gross_penalty second⟩

def draft (p : Printed) : Whole.Draft :=
  ⟨p.version,2025,(model p.kind).spec,(model p.kind).run,(model p.kind).correct⟩

end TaxLaw.LocalReading
