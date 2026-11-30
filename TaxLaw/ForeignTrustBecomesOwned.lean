import TaxLaw.ExemptionComponents
import TaxLaw.SpecialTrusts
import TaxLaw.Options
import TaxLaw.TrustPowers

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open TrustIncome
open California (Date)
deriving instance Repr, ToJson, FromJson for Adverse

inductive TrustPayee679 where
  | none | cfc | foreignPartnershipWithUSPartner | foreignTrustWithUSBeneficiary
  deriving Repr, BEq, ToJson, FromJson

inductive Obligor679 where
  | independent | trust | grantorOwnerOrBeneficiary | related
  deriving Repr, BEq, ToJson, FromJson

/-- One attributable portion and one direct beneficiary. Use independent
    facts for indirect beneficiaries and the Secretary's finding. -/
structure History679 where
  terms : Foreign
  originalTransfer : Date
  becomesResident7701 : Option Date := none
  domesticBecomesForeignWhileUSOwnerAlive : Option Date := none
  firstUSDateOfDirectBeneficiary : Option Date := none
  obligation : Obligor679 := .independent
  guaranteedObligation : Bool := false
  regulationsRequireOmission : Bool := false
  principalRepaid : Nat := 0
  directDuringLife : Bool := false
  contingentUSInterest : Bool := false
  usOnTermination : Bool := false
  indirect : TrustPayee679 := .none
  discretionaryRecipient : Bool := false
  identifiedNonUSClass : Bool := false
  sideArrangementForUSBenefit : Bool := false
  loanOrUseByUSPerson : Bool := false
  paidMarketValueReasonablyPromptly : Bool := false
  submittedToIRS : Bool := false
  demonstratedNoUSBenefits : Bool := false
  deriving Repr, ToJson, FromJson

namespace History679
def move (x : History679) :=
  x.becomesResident7701.filter (fun d =>
    x.originalTransfer.stamp≤d.stamp && d.stamp≤(ISO.afterMonths x.originalTransfer 60).stamp)
def date (x : History679) := (x.domesticBecomesForeignWhileUSOwnerAlive.orElse (fun _ => x.move)).getD x.originalTransfer
def late (x : History679) :=
  x.firstUSDateOfDirectBeneficiary.any (fun d => (ISO.afterMonths x.date 60).stamp<d.stamp)
def use (x : History679) := x.loanOrUseByUSPerson && !x.paidMarketValueReasonablyPromptly
def deemed (x : History679) :=
  x.terms.unrebuttedAdministrativeFinding && !(x.submittedToIRS && x.demonstratedNoUSBenefits)
def fact (x : History679) : Foreign :=
  {x.terms with
    treatedUSTransferToForeign := x.terms.treatedUSTransferToForeign || x.move.isSome ||
      x.domesticBecomesForeignWhileUSOwnerAlive.isSome
    noUSUseOrAccumulationOrTerminationBenefit := (x.late || !(x.directDuringLife || x.contingentUSInterest ||
       x.usOnTermination)) && x.terms.noUSUseOrAccumulationOrTerminationBenefit
    discretionSideArrangementIndirectOrBorrowedUse := x.terms.discretionSideArrangementIndirectOrBorrowedUse ||
      (x.discretionaryRecipient && !x.identifiedNonUSClass) || x.indirect != .none ||
        x.sideArrangementForUSBenefit || x.use
    unrebuttedAdministrativeFinding := x.deemed }
def valid (x : History679) :=
  x.originalTransfer.valid && x.date.valid && x.date.stamp≥x.originalTransfer.stamp &&
    x.becomesResident7701.all (·.valid) && x.firstUSDateOfDirectBeneficiary.all (·.valid) &&
    x.terms.entirePortionAndExceptionsVerified
def owns (x : History679) := x.valid && transferor x.fact
def lines (x : History679) : List EstimateLine :=
  let q := x.fact
  let relevant := x.valid && q.treatedUSTransferToForeign && q.trustNotEstate && !q.excludedCompensationTrust
  let owner := x.owns
  let t := metTest
  let barNote := relevant && x.obligation != .independent && x.regulationsRequireOmission
  let migrate := x.domesticBecomesForeignWhileUSOwnerAlive.isSome
  let changed := owner && q.usBeneficiaryNewThisYear
  [taxLine owner "Transferor owns the attributable portion." ++
      missingEstimate (!x.valid) "Establish transfer, residency date, attributable portion and excluded trusts.",
   t (q.transferAtDeath || q.fullConsiderationAfterNoteRestrictions),t q.transferAtDeath,t q.fullConsiderationAfterNoteRestrictions,
   t barNote,t (barNote && !x.guaranteedObligation),t (barNote && x.guaranteedObligation),baseLine barNote x.principalRepaid,
   t (x.obligation != .independent),t (x.obligation== .trust),t (x.obligation== .grantorOwnerOrBeneficiary),
   t (x.obligation== .related),quarterDate x.move.isSome x.date,
   taxLine (x.move.isSome || migrate) "Use pre-event accumulated income only to identify the attributable portion.",
   quarterDate x.move.isSome x.date,t migrate,t migrate,t migrate,quarterDate migrate x.date,
   t changed,t owner,t changed,baseLine changed (catchUp q),t (relevant && usBeneficiary q),
   t (!x.directDuringLife && !x.contingentUSInterest),t (!x.usOnTermination),t x.contingentUSInterest,
   t (x.indirect != .none),t (x.indirect== .cfc),t (x.indirect== .foreignPartnershipWithUSPartner),
   t (x.indirect== .foreignTrustWithUSBeneficiary),t x.late,t (x.discretionaryRecipient && !x.identifiedNonUSClass),
   t x.identifiedNonUSClass,t x.identifiedNonUSClass,t x.sideArrangementForUSBenefit,t x.use,
   t (relevant && x.deemed),t x.submittedToIRS,t x.demonstratedNoUSBenefits,
   taxLine relevant "Apply transfer and indirect-benefit regulations."]
end History679

def becameAmerican (day : Nat) : History679 :=
  { terms:=⟨true,true,28000,55000,false,false,false,true,false,false,true,4200,false,false,true⟩,
    originalTransfer:=⟨2020,6,1⟩, firstUSDateOfDirectBeneficiary:=some ⟨2025,6,day⟩, contingentUSInterest:=true }

theorem indirect_benefit_survives_five_year_limit :
    (becameAmerican 1).owns=true ∧ catchUp (becameAmerican 1).fact=4200 ∧
    (becameAmerican 2).owns=false ∧
    ({becameAmerican 2 with loanOrUseByUSPerson:=true} : History679).owns=true ∧
    ({becameAmerican 2 with loanOrUseByUSPerson:=true,paidMarketValueReasonablyPromptly:=true} : History679).owns=false :=
  by decide +kernel

end TaxLaw.IncomeDeductionsLaw
