import TaxLaw.AnnualNotice
import TaxLaw.DuplicateReturns
import TaxLaw.ReturnDates
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.RealEstateLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)
open ReturnsData

structure CaliforniaCopy where
  residentOrPartYearPayee : Bool
  californiaTransaction : Bool
  paymentOfExemptInterest : Bool
  deriving Repr, ToJson, FromJson

def requiresCaliforniaCopy (sectionNumber : String) (c : CaliforniaCopy) (required : Bool) :=
  incorporated ⟨sectionNumber,required,false,false,c.paymentOfExemptInterest,
    c.residentOrPartYearPayee || c.californiaTransaction,true⟩

theorem copy_has_nexus (s : String) (q : CaliforniaCopy) (fed : Bool)
    (h : requiresCaliforniaCopy s q fed) :
    fed ∧ (q.residentOrPartYearPayee ∨ q.californiaTransaction) := by
  have k := must_first _ h
  simpa only [Bool.or_eq_true] using k

structure FilingCalendar where
  borrowerCopy : Date
  irsElectronic : Date
  irsPaperIfPermitted : Date
  deriving Repr, ToJson, DecidableEq

def filingCalendar (closed : List Date) : Option FilingCalendar := do
  guard (closed.all Date.valid)
  let statement ← Returns.following (january 2025) closed
  let electronic ← Returns.following ⟨2026,3,31⟩ closed
  let paper ← Returns.following ⟨2026,2,28⟩ closed
  return ⟨statement,electronic,paper⟩

-- Amounts belong to a single payer, loan and recipient in 2025.
inductive LoanInterest where
 | secured (reportableInterest reportablePoints : Nat) (pointsDirect : Bool)
 | cooperative (received proportionateInterest dividendAdjustment : Nat)
 deriving Repr, ToJson, FromJson

structure InterestBoxes where
  interestCents : Nat
  pointsCents : Nat
  paidDirectly : Bool
  deriving Repr, ToJson, DecidableEq

def interestBoxes : LoanInterest → InterestBoxes
 | .secured i p direct => ⟨i,p,direct⟩
 | .cooperative r share adj => ⟨min r share - adj,0,false⟩

structure AnnualMortgage where
  individualOfRecord : Bool
  domesticRecipientOrReceivedHere : Bool
  businessReceipt : Bool
  government : Bool
  requiredRecipientUnderCollectionRules : Bool
  qualifyingMortgage : Bool
  receipts : LoanInterest
  premiumsCents : Nat
  ca : CaliforniaCopy
  closed : List Date
  deriving Repr, ToJson, FromJson

def withinMortgage (q : AnnualMortgage) :=
  q.individualOfRecord && q.domesticRecipientOrReceivedHere &&
    q.requiredRecipientUnderCollectionRules &&
    match q.receipts with
    | .cooperative .. => true
    | .secured .. => q.qualifyingMortgage && (q.businessReceipt || q.government)

def required1098 (q : AnnualMortgage) :=
  let received := match q.receipts with
    | .secured interest points _ => interest+points
    | .cooperative payments share _ => min payments share
  withinMortgage q && received ≥ 60000

inductive MortgageNotice where
 | noMandatory1098
 | file1098 (due : FilingCalendar) (boxes : InterestBoxes)
     (byDesignatedOfficer ftbCopy : Bool)
 deriving Repr, ToJson, DecidableEq

def mortgageNotice (k : String) (q : AnnualMortgage) : Option (Resolution MortgageNotice) := do
  guard (k=="US:6050H" || k=="18631")
  if !required1098 q then
    return .onlyWhen false .noMandatory1098 .noMandatory1098
  let due ← filingCalendar q.closed
  return .onlyWhen true .noMandatory1098
     (.file1098 due (interestBoxes q.receipts) q.government
        (requiresCaliforniaCopy "6050H" q.ca true))

theorem premiums_alone_in_2025 (q : AnnualMortgage) (n : Nat) :
    required1098 {q with premiumsCents:=n}=required1098 q := rfl

theorem responsible_lender (q : AnnualMortgage) (i p : Nat) (direct : Bool)
    (h : q.receipts = .secured i p direct) :
    required1098 q ↔
    (q.individualOfRecord ∧ q.domesticRecipientOrReceivedHere ∧
     q.requiredRecipientUnderCollectionRules ∧ q.qualifyingMortgage ∧
     (q.businessReceipt ∨ q.government) ∧ 60000 ≤ i+p) := by
  simp [required1098,withinMortgage,h,and_assoc]

theorem separate_accounts (q : AnnualMortgage) (others : List AnnualMortgage) :
    ((q::others).map required1098).head? = some (required1098 q) := rfl

def mortgageExample (p : Nat) : AnnualMortgage :=
  ⟨true,true,false,true,true,true,.secured 30000 p true,90000,⟨false,true,false⟩,[]⟩

theorem points_cross_threshold :
    required1098 (mortgageExample 30000)=true ∧
    required1098 (mortgageExample 29999)=false ∧
    ([mortgageExample 0,mortgageExample 0].map required1098)=[false,false] := by decide +kernel

theorem lender_notice (k : String) (x : AnnualMortgage) (v : MortgageNotice) :
    resolve (mortgageNotice k) x=some v ↔ permits (mortgageNotice k) x v :=
  prescribed_effect (mortgageNotice k) x v
end TaxLaw.RealEstateLaw
