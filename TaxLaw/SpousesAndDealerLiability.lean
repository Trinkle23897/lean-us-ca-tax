import TaxLaw.SellerDefense
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
open Merchants
deriving instance Repr, ToJson, FromJson for Spouse

inductive CausedBy where
  | claimant | other | undivided | unresolved
  deriving Repr, DecidableEq, ToJson, FromJson

inductive Discrepancy where
  | missingReturnOrOmittedReceipt (claimantService otherSpouseService : Bool)
  | incorrectCreditOrDeduction (enteredAtDirectionOf : CausedBy)
  | unpaidReportedLiability (attributedIgnoringCommunityProperty : CausedBy)
  | otherUnpaidOrDeficiency
  deriving Repr, ToJson, FromJson

def allocateFault : Discrepancy → CausedBy
  | .missingReturnOrOmittedReceipt false false => .undivided
  | .missingReturnOrOmittedReceipt true false => .claimant
  | .missingReturnOrOmittedReceipt false true => .other
  | .missingReturnOrOmittedReceipt true true => .unresolved
  | .incorrectCreditOrDeduction p | .unpaidReportedLiability p => p
  | .otherUnpaidOrDeficiency => .claimant

structure SpouseClaim where
  determinationFinalOrNonpaymentDue : Date
  firstContact : Option Date
  filed : Date
  judgmentFinal : Bool
  item : Discrepancy
  knewOrPrudentPersonWould : Bool
  inequitableAfterConsideringBenefits : Bool
  taxAndRelatedAdditions : Nat
  deriving Repr, ToJson, FromJson

inductive SpousalRemedy where
  | noneHere
  | discretionaryUpTo (amount : Nat)
  | mandatory (amount : Nat)
  | apportionCommunityItems
  deriving Repr, ToJson, DecidableEq

def spouseInput (x : SpouseClaim) : Spouse :=
  ⟨x.determinationFinalOrNonpaymentDue,x.firstContact,x.filed,x.judgmentFinal,
   match x.item with | .otherUnpaidOrDeficiency => false | _ => true,
   allocateFault x.item == .other,x.knewOrPrudentPersonWould,
   x.inequitableAfterConsideringBenefits,x.taxAndRelatedAdditions⟩

def remedyFor (k : String) (x : SpouseClaim) : Option (Resolution SpousalRemedy) := do
  guard (k=="6456" && x.determinationFinalOrNonpaymentDue.valid && x.filed.valid &&
         !x.firstContact.any (fun d => !d.valid || d.stamp>x.filed.stamp))
  let q := spouseInput x
  let eligible := !q.resJudicata && q.filed.stamp≤(spouseLast q).stamp &&
    q.inequitableConsideringBenefitAndAllFacts
  guard (!eligible || allocateFault x.item  !=  .unresolved)
  let fallback := if allocateFault x.item == .undivided then SpousalRemedy.apportionCommunityItems
                  else .discretionaryUpTo q.taxAndAdditionsAttributable
  return ⟨eligible,!(q.coveredUnderstatementOrReportedUnpaid && q.attributableToOtherUnder6456be &&
                  !q.knewOrPrudentPersonWould),
          .noneHere,.mandatory q.taxAndAdditionsAttributable,fallback⟩

def spouseClaim (day : Nat) : SpouseClaim :=
  ⟨⟨2019,4,30⟩,some ⟨2024,6,3⟩,⟨2025,6,day⟩,false,
   .incorrectCreditOrDeduction .other,false,true,750000⟩

theorem later_first_contact :
  resolve (remedyFor "6456") (spouseClaim 3)=some (.mandatory 750000) ∧
  resolve (remedyFor "6456") (spouseClaim 4)=some .noneHere ∧
  resolve (remedyFor "6456") {spouseClaim 3 with knewOrPrudentPersonWould:=true}=
     some (.discretionaryUpTo 750000) ∧
  resolve (remedyFor "6456")
    {spouseClaim 3 with item:=.missingReturnOrOmittedReceipt false false}=
     some .apportionCommunityItems := by decide +kernel

theorem innocent_spouse (k : String) (x : SpouseClaim) (v : SpousalRemedy) :
    resolve (remedyFor k) x=some v ↔ permits (remedyFor k) x v :=
  prescribed_effect (remedyFor k) x v
end TaxLaw.ReturnsAndCollectionLaw
