import TaxLaw.WhenWithdrawalsBegin
namespace TaxLaw.RetirementLaw
open Lean
open California (Date)

/-- One owner, after entity classification under §§501(m),664.
    Bound the sum *elected* for all split-interest gifts. An entity
    with an ineligible interest or outside funding fails the test. -/
inductive CharityContract where
  | annuityTrust | unitrust | giftAnnuity (firstFixedPayment : Date) (percentBP : Nat)
  deriving DecidableEq, Repr, ToJson, FromJson

structure OneTimeGift where
  recipient : CharityContract
  born : Date
  fundingDate : Date
  directFromEligibleIRA : Bool
  otherwiseTaxableQCDsSoleFunding : Bool
  deductionForEntireCharitableInterest170 : Bool
  nonassignableOwnerOrSpouseOnly : Bool
  electionInPastYear : Bool
  claimedThisYear : Nat
  deriving Repr, ToJson, FromJson

inductive LaterPayments where
 | ordinaryToBeneficiary | noInvestmentInContract
 deriving DecidableEq, Repr, ToJson

def timelyFixed : OneTimeGift → Bool
  | q => match q.recipient with
    | .giftAnnuity t b => t.stamp ≤ (ISO.afterMonths q.fundingDate 12).stamp && 500 ≤ b
    | _ => true

def charityDates (q : OneTimeGift) :=
  q.born.valid && q.fundingDate.valid2025 && (ISO.afterMonths q.born 846).valid &&
  q.born.stamp ≤ q.fundingDate.stamp &&
    match q.recipient with
    | .giftAnnuity t _ => t.valid && q.fundingDate.stamp ≤ t.stamp
    | _ => true

def fitsOneTime (q : OneTimeGift) :=
  (ISO.afterMonths q.born 846).stamp ≤ q.fundingDate.stamp &&
  q.directFromEligibleIRA && q.otherwiseTaxableQCDsSoleFunding &&
  q.deductionForEntireCharitableInterest170 && q.nonassignableOwnerOrSpouseOnly &&
  !q.electionInPastYear && 0 < q.claimedThisYear && q.claimedThisYear ≤ 54000 && timelyFixed q

def electionForCharity (q : OneTimeGift) : Option (Option LaterPayments) :=
  if !charityDates q then none
  else if !fitsOneTime q then some none
  else match q.recipient with
    | .giftAnnuity .. => some (some .noInvestmentInContract)
    | _ => some (some .ordinaryToBeneficiary)

def RequiredForElection (q : OneTimeGift) :=
  q.directFromEligibleIRA ∧ (ISO.afterMonths q.born 846).stamp ≤ q.fundingDate.stamp ∧
  q.otherwiseTaxableQCDsSoleFunding ∧ q.deductionForEntireCharitableInterest170 ∧
  q.nonassignableOwnerOrSpouseOnly ∧ ¬q.electionInPastYear ∧ 1 ≤ q.claimedThisYear ∧ q.claimedThisYear ≤ 54000 ∧
  ∀ t b, q.recipient=.giftAnnuity t b → 500 ≤ b ∧ t.stamp ≤ (ISO.afterMonths q.fundingDate 12).stamp

theorem eligibility_before_remainder (q : OneTimeGift) (v : Option LaterPayments) :
    electionForCharity q = some v ↔ charityDates q ∧
      ((¬RequiredForElection q ∧ v=none) ∨ (RequiredForElection q ∧
       (((q.recipient=.annuityTrust ∨ q.recipient=.unitrust) ∧ v=some .ordinaryToBeneficiary) ∨
        ((∃ t b, q.recipient=.giftAnnuity t b) ∧ v=some .noInvestmentInContract)))) := by
  have e : fitsOneTime q ↔ RequiredForElection q := by
    cases h:q.recipient <;> simp [fitsOneTime,timelyFixed,RequiredForElection,h] <;> grind
  rw [←e]
  cases h:q.recipient <;> simp [electionForCharity,h] <;> grind

/-- §408(d)(8)(A). Given the qualified taxable amounts, the
    $54,000 split-interest amount shares the $108,000 total cap. -/
structure QCDLimit where
  otherQCDs : Nat
  qualifiedElectedAmounts : Nat
  total219SinceAge : Nat
  reductionsPreviouslyUsed : Nat
  deriving Repr, ToJson, FromJson

def reducedQCD (p : QCDLimit) : Option (Nat × Nat) :=
  if p.qualifiedElectedAmounts > 54000 || p.total219SinceAge < p.reductionsPreviouslyUsed then none
  else
    let first := min 108000 (p.otherQCDs+p.qualifiedElectedAmounts)
    let balance := p.total219SinceAge-p.reductionsPreviouslyUsed
    some (first-balance,balance-first)

theorem split_counts_inside_cap (p : QCDLimit) (v : Nat × Nat) :
    reducedQCD p = some v ↔
    p.qualifiedElectedAmounts ≤ 54000 ∧ p.reductionsPreviouslyUsed ≤ p.total219SinceAge ∧
      v.1 ≤ 108000 ∧ (v.1 = 0 ∨ v.2 = 0) ∧
      v.1+p.total219SinceAge =
        v.2+min 108000 (p.qualifiedElectedAmounts+p.otherQCDs)+p.reductionsPreviouslyUsed := by
  cases v; simp [reducedQCD];omega

def charityPayments (rate : Nat) : OneTimeGift :=
  ⟨.giftAnnuity ⟨2026,1,31⟩ rate,⟨1950,2,1⟩,⟨2025,1,31⟩,true,true,true,true,false,54000⟩
end TaxLaw.RetirementLaw
