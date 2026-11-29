import TaxLaw.CreditBeforeRefund
import TaxLaw.CarrierPrepay
namespace TaxLaw.LiteralLaw
open Lean
open California (Date)
inductive InterestLaw where
  | sales | general (otherAgency commaOverpayment commaAfterCredit : Bool)
  | thereof | timber
  deriving DecidableEq,ToJson,FromJson,Repr
def InterestLaw.who : InterestLaw → Agency
  | .timber | .general true .. => .department
  | _ => .board
def InterestLaw.text (v : InterestLaw) : List String :=
  let part := match v with
    | .sales => "per annum established for overpayments pursuant to Section 6591.5"
    | .timber => "per month, or fraction thereof, as defined in Section 6591.5,"
    | .thereof => "per annum established pursuant to Section 6591.5"
    | .general _ over _ => "per annum established " ++ (if over then "for overpayments " else "") ++
        "pursuant to Section 6591.5,"
  let comma := match v with | .general _ _ true => "," | _ => ""
  ["In any judgment, interest shall be allowed at the modified adjusted rate " ++ part ++
   " upon the amount found to have been illegally collected from the date of payment " ++
   (if v == .thereof then "thereof" else "of the amount") ++
   " to the date of allowance of credit on account of the judgment" ++ comma ++
   " or to a date preceding the date of the refund warrant by not more than 30 days, the date to be determined by the " ++
   (if v == .timber then "California Department of Tax and Fee Administration" else v.who.text) ++ "."]
-- Divide a mixed judgment by payment date and between credit and
-- refund. The text does not determine the agency's chosen cutoff.
inductive Disposition where
  | credited (allowed : Date)
  | refund (warrant throughDate : Date) (chosenBy : Agency)
  deriving Repr,ToJson,FromJson
structure InterestPiece where
  judgment : Bool
  foundIllegalCents : Nat
  paid : Date
  disposition : Disposition
  deriving Repr,ToJson,FromJson
def Disposition.last : Disposition → Date
  | .credited c => c
  | .refund _ c _ => c
def Disposition.permitted (d : Disposition) (w : Agency) : Bool :=
  match d with
  | .credited _ => true
  | .refund warrant c byWhom => warrant.valid && byWhom == w &&
      c.stamp < warrant.stamp && warrant.stamp ≤ (California.Statute.plusDays 30 c).stamp
def Bounds (v : InterestLaw) (x : InterestPiece) :=
  x.paid.valid ∧ x.disposition.last.valid ∧ x.paid.stamp ≤ x.disposition.last.stamp ∧
    (∀ w d a, x.disposition = .refund w d a → w.valid ∧ a = v.who ∧
       d.stamp < w.stamp ∧ w.stamp ≤ (California.Statute.plusDays 30 d).stamp)
def periodOK (v : InterestLaw) (x : InterestPiece) :=
  x.paid.valid && x.disposition.last.valid && x.paid.stamp ≤ x.disposition.last.stamp &&
     x.disposition.permitted v.who
theorem only_correct_endpoint (v : InterestLaw) (x : InterestPiece) : periodOK v x ↔ Bounds v x := by
  cases h : x.disposition <;> simp [Bounds,periodOK,h,Disposition.permitted,and_assoc]

inductive InterestRight where
  | noJudgment
  | simple65915d (principalCents : Nat) (fromDay throughDay : Date) (monthlyOrFraction : Bool)
  deriving DecidableEq,ToJson,Repr
def rateFor (v : InterestLaw) (x : InterestPiece) : Option InterestRight :=
  if !x.judgment then some .noJudgment
  else if periodOK v x then
    some (.simple65915d x.foundIllegalCents x.paid x.disposition.last (v == .timber)) else none
def InterestTerms (v : InterestLaw) (x : InterestPiece) : InterestRight → Prop
  | .noJudgment => ¬x.judgment
  | .simple65915d p a b m => x.judgment ∧ Bounds v x ∧
     p = x.foundIllegalCents ∧ a = x.paid ∧ b = x.disposition.last ∧ (m ↔ v = .timber)
theorem basis_and_period (v : InterestLaw) (x : InterestPiece) (r : InterestRight) :
    rateFor v x = some r ↔ InterestTerms v x r := by
  cases r <;> simp only [InterestTerms,←only_correct_endpoint,rateFor]
  all_goals split <;> (try split) <;> grind
def interestReading (v : InterestLaw) : Reading InterestPiece InterestRight :=
  ⟨v.text,rateFor v,InterestTerms v,basis_and_period v⟩
end TaxLaw.LiteralLaw
