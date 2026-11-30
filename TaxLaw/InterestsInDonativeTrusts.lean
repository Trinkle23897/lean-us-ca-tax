import TaxLaw.PropertyReductionAndRecapture
import TaxLaw.CorporateGiftsAndRemainders

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open Charity

structure TrustDeduction where
  prohibited508dOr4948 : Bool := false
  inTrust : Bool := false
  allInterestsDeductible : Bool := false
  remainder : Bool := false
  crtOrPooled : Bool := false
  guaranteedAnnuityOrAnnualPercentage : Bool := false
  grantorOwnedInterest : Bool := false
  ceasedOwnership : Bool := false
  deductionTaken : Nat := 0
  trustTaxableIncomeAtTransferValue : Nat := 0
  outsideTrust : Partial := ⟨true,false,false,false,0,0⟩
  realRemainder : Option AnnualTaxLaw.TermInterest := none
  debt : Liability := ⟨false,0,0,0,0⟩
  advocacy : AnnualTaxLaw.Advocacy := ⟨false,false,false,false,false⟩
  reformed2055e3 : Bool := false
  exclusivelyReligiousNoncommercialBenefit : Bool := false
  deriving Repr,ToJson,FromJson

def trustGiftAccepted (q : TrustDeduction) :=
  trustInterest q.allInterestsDeductible q.remainder q.crtOrPooled
    q.guaranteedAnnuityOrAnnualPercentage q.grantorOwnedInterest

def interestRestrictions (g : Gift) (q : TrustDeduction) (vehicleOver500 : Bool) : List EstimateLine :=
  let applies := q.inTrust && !q.allInterestsDeductible
  let other := applies && !q.remainder
  let deducted := other && q.deductionTaken>0
  let (further,recovered) := trustChange deducted q.ceasedOwnership q.deductionTaken q.trustTaxableIncomeAtTransferValue
  let part := !q.inTrust && !q.outsideTrust.whole
  let p := q.outsideTrust
  let v := q.realRemainder.map AnnualTaxLaw.discountedTerm
  let debt := q.debt
  let interest := debt.assumedOrSubject
  let b := AnnualTaxLaw.disallowedAdvocacy q.advocacy
  let proof := g.federal
  let needs := !vehicleOver500 && fair g.item≥250
  let evidence := fun (a : Bool) => taxLine (needs && a)
  [taxLine q.prohibited508dOr4948 "Deny by 508(d) or 4948(c)(4)",
   taxUnless (applies && q.remainder) q.crtOrPooled "Deny remainder in trust",
   taxUnless other (trustGiftAccepted q) "Deny nonremainder trust interest" ++
      baseLine (deducted && q.ceasedOwnership) recovered,
   taxLine (!further) "Bar subsequent deduction for trust gifts regarding same interest",
   taxLine (q.inTrust && q.allInterestsDeductible) "Trust limitation inapplicable",
   baseLine part (partialAmount p),taxLine (part && exceptionalPart p) "Outside trust limitation waived",
   taxLine (part && p.residenceOrFarmRemainder) "Farm or residence remainder",
   taxLine (part && p.undividedPortion) "Undivided part of entire interest",
   taxLine (part && p.qualifiedConservation) "Qualified conservation",
   fractionLine v.isSome (v.getD (0,1)).1 (v.getD (0,1)).2,
   baseLine interest (reduceDebt debt),baseLine interest debt.interestAfterGift,
   baseLine interest debt.bondFinancingBefore,baseLine interest debt.bondInterestBeforeNotTaxable,
   taxLine b.1 "Deny lobbying outlay",taxLine q.reformed2055e3 "Allow qualified reformation",
   taxLine q.reformed2055e3 "Use section 2055(e)(3) rules",
   taxUnless needs (generalReceipt proof) "Receipt required or deduction denied",
   evidence (generalReceipt proof) "Acknowledgment satisfies contents and timing",
   evidence proof.cashOrPropertyDescription "Cash amount or property description",
   evidence proof.goodsAndServicesDisclosure "State whether consideration supplied",
   evidence proof.estimateOrReligiousStatementIfRequired "Value or intangible religious statement",
   evidence q.exclusivelyReligiousNoncommercialBenefit "Intangible religious benefit",
   evidence (timely proof) "Obtained by earlier deadline",quarterDate needs proof.filed,
   quarterDate needs proof.dueIncludingExtension,taxLine needs "Secretary prescribes acknowledgment rules",
   taxLine b.2 "Deny under 170 and 162(a) for prohibited lobbying workaround"]

structure PersonalBenefitPolicy where
  premiumsByCharity : Nat := 0
  linkedPriorCharityPayments : Bool := false
  expectationOrUnderstanding : Bool := false
  actualOutsidePremiums : Nat := 0
  insuranceAnnuityEndowment : Bool := false
  donorOrFamilyOrNominatedNoncharity : Bool := false
  familyGrandparentsEitherSpouseDescendantsOrSpouses : Bool := false
  solelyIndirectCharitableGiftAnnuity : Bool := false
  solely664IncomeInterest : Bool := false
  ownsAllIncidents : Bool := false
  getsAllPayments : Bool := false
  matchesTimingAndAmounts : Bool := false
  obligationUnderStateNamingLaw : Bool := false
  lawInForceFebruary1999 : Bool := false
  eachBeneficiaryResident : Bool := false
  onlyNamedOriginalRecipients : Bool := false
  deriving Repr,ToJson,FromJson

def statutoryAnnuityRights (v : PersonalBenefitPolicy) :=
  v.obligationUnderStateNamingLaw && v.lawInForceFebruary1999 &&
  v.eachBeneficiaryResident && v.onlyNamedOriginalRecipients

def annuityProtected (v : PersonalBenefitPolicy) :=
  v.solelyIndirectCharitableGiftAnnuity && v.matchesTimingAndAmounts &&
    ((v.ownsAllIncidents && v.getsAllPayments) || statutoryAnnuityRights v)

def policyTreatment (v : PersonalBenefitPolicy) : AnnualTaxLaw.PremiumTransfer :=
  ⟨v.insuranceAnnuityEndowment && (v.donorOrFamilyOrNominatedNoncharity ||
     v.familyGrandparentsEitherSpouseDescendantsOrSpouses),annuityProtected v,
   v.solely664IncomeInterest && v.ownsAllIncidents && v.getsAllPayments,
   v.linkedPriorCharityPayments || v.premiumsByCharity>0 || v.expectationOrUnderstanding,
   v.premiumsByCharity + (if v.expectationOrUnderstanding then v.actualOutsidePremiums else 0)⟩

def premiumDisallowance (x : PersonalBenefitPolicy) : List EstimateLine :=
  let v := policyTreatment x
  let personal := beneficiary v.personalBeneficiary v.exemptMatchingAnnuity v.exemptCRTDistribution
  let (deny,tax) := AnnualTaxLaw.premiumTax false v
  let claim := x.solelyIndirectCharitableGiftAnnuity
  let state := claim && x.obligationUnderStateNamingLaw
  let right := claim && statutoryAnnuityRights x
  let due := tax>0
  [taxLine deny "Deny charitable deductions including estate and gift deductions",
   taxLine (personal && (x.linkedPriorCharityPayments || x.premiumsByCharity>0)) "Charity paid linked premium",
   taxLine (personal && x.expectationOrUnderstanding) "Linked premium expected",
   taxLine personal "Personal-benefit contract",taxLine x.solely664IncomeInterest "Substitute remainder trust",
   taxLine v.exemptMatchingAnnuity "Exclude annuity beneficiaries",
   taxLine (claim && (right || x.ownsAllIncidents)) "Organization owns incidents",
   taxLine (claim && (right || x.getsAllPayments)) "Organization receives all payments",
   taxLine (claim && x.matchesTimingAndAmounts) "Substantially matching payment schedule",
   taxLine v.exemptCRTDistribution "Exclude CRT income interest",
   taxLine (x.solely664IncomeInterest && x.ownsAllIncidents) "Trust owns incidents",
   taxLine (x.solely664IncomeInterest && x.getsAllPayments) "Trust gets all payments",
   baseLine deny tax,baseLine (deny && x.expectationOrUnderstanding) x.actualOutsidePremiums,
   taxLine due "Annual organization return",baseLine due v.premiumsSubjectToExcise,
   taxLine due "Provide required further information",taxLine due "Apply section 6033 penalties and prescribed filing rules",
   taxLine due "Chapter 42 tax apart from its subchapter B",
   taxLine right "Deem ownership and payment rights satisfied",
   taxLine (state && x.lawInForceFebruary1999) "Law in force February 8, 1999",
   taxLine (state && x.eachBeneficiaryResident) "Each beneficiary resident at entry",
   taxLine (state && x.onlyNamedOriginalRecipients) "Only original recipients",
   taxLine x.familyGrandparentsEitherSpouseDescendantsOrSpouses "Family beneficiary",
   taxLine x.insuranceAnnuityEndowment "Secretary to prescribe regulations"]

theorem promised_unpaid_premium :
    let t := policyTreatment {insuranceAnnuityEndowment:=true,donorOrFamilyOrNominatedNoncharity:=true,
                               expectationOrUnderstanding:=true}
    AnnualTaxLaw.premiumTax false t = (true,0) ∧
    AnnualTaxLaw.premiumTax false {t with premiumsSubjectToExcise:=210} = (true,210) ∧
    AnnualTaxLaw.premiumTax true {t with premiumsSubjectToExcise:=210} = (true,0) := by decide

end TaxLaw.IncomeDeductionsLaw
