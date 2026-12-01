import TaxLaw.CheckCaliforniaFundTransfers
import TaxLaw.CheckCaliforniaCalendarPowers

namespace TaxLaw.CheckCalifornia
open Lean StatutoryCheck Checkoff

inductive GiftForm where
  | personal | nonresident540NR | fiduciary541 | other
  deriving Repr, DecidableEq, ToJson, FromJson

structure GiftSigner where
  gifts : List Gift
  ageAtYearEnd : Nat
  exemptionAllowedToAnother : Bool
  seniorExemptionClaimed : Bool
  deriving Repr, ToJson, FromJson

/-- Amounts in whole dollars. Another personal signer denotes a joint return. -/
structure GiftReturn where
  form : GiftForm
  filingYear : Nat
  original : Bool
  first : GiftSigner
  jointSigner : Option GiftSigner
  reportedSeniorCredit : Nat
  line38TenThousandths : Nat
  paymentsIncludingWithReturn : Nat
  reportedAndOtherAccountCredits : Nat
  taxLiability : Nat
  /-- Amount actually tendered as an unassigned contribution. -/
  givenWithoutDesignee : Nat
  directActualFTBCollectionAndAdministrationCosts : Nat
  creditedOnSinglePartlyFundedGift : Option Nat
  contributionComputationError : Bool
  parksPassReceived : Bool
  deriving Repr, ToJson, FromJson

def signers (x : GiftReturn) : List GiftSigner := x.first :: x.jointSigner.toList
def rawGifts (x : GiftReturn) : List Gift := (signers x).flatMap GiftSigner.gifts
def giftCash (x : GiftReturn) : Nat :=
  x.paymentsIncludingWithReturn + x.reportedAndOtherAccountCredits - x.taxLiability

def seniorGiver (s : GiftSigner) : Bool :=
  let amount := aggregateFor .seniors s.gifts
  amount == 0 || (s.ageAtYearEnd ≥ 65 && !s.exemptionAllowedToAnother && s.seniorExemptionClaimed && amount ≤ 153)

def seniorLineLimit (x : GiftReturn) : Nat :=
  let count := ((signers x).filter fun s => 0 < aggregateFor .seniors s.gifts).length
  let limit := count * 153
  if x.form == .nonresident540NR then (limit * min 10000 x.line38TenThousandths + 5000) / 10000 else limit

def giftLine (x : GiftReturn) (f : Fund) : Bool :=
  x.form != .other && x.filingYear ≥ 2025 &&
  (x.form != .fiduciary541 || (f != .seniors && f != .parks)) &&
  (x.filingYear ≥ 2026 || (f != .pediatric && f != .parkinson))

def listsLine (x : GiftReturn) (f : Fund) : Prop :=
  2025 ≤ x.filingYear ∧ x.form ≠ .other ∧
  (x.form = .fiduciary541 → f ≠ .seniors ∧ f ≠ .parks) ∧
  (f = .pediatric ∨ f = .parkinson → 2026 ≤ x.filingYear)

theorem giftLine_agrees (x : GiftReturn) (f : Fund) : giftLine x f = true ↔ listsLine x f := by
  simp [giftLine,listsLine]
  grind

def admitFund (x : GiftReturn) (f : Fund) : Bool :=
  let seniors := aggregateFor .seniors (rawGifts x)
  x.original && giftLine x f && giftCash x > 0 &&
    (f != .seniors || ((signers x).all seniorGiver &&
      validSenior seniors (seniorLineLimit x) x.reportedSeniorCredit (giftCash x)))

def admittedFund (x : GiftReturn) (f : Fund) : Prop :=
  listsLine x f ∧ x.original ∧ x.taxLiability < x.paymentsIncludingWithReturn + x.reportedAndOtherAccountCredits ∧
  (f = .seniors →
    (∀ s ∈ signers x, 0 < aggregateFor .seniors s.gifts →
       s.seniorExemptionClaimed ∧ ¬s.exemptionAllowedToAnother ∧ 65 ≤ s.ageAtYearEnd ∧ aggregateFor .seniors s.gifts ≤ 153) ∧
    aggregateFor f (rawGifts x) ≤ x.reportedSeniorCredit ∧
    aggregateFor f (rawGifts x) ≤ seniorLineLimit x ∧
    x.taxLiability + aggregateFor f (rawGifts x) ≤ x.paymentsIncludingWithReturn + x.reportedAndOtherAccountCredits)

theorem seniorGiver_agrees (s : GiftSigner) : seniorGiver s = true ↔
    (0 < aggregateFor .seniors s.gifts →
     s.seniorExemptionClaimed ∧ ¬s.exemptionAllowedToAnother ∧ 65 ≤ s.ageAtYearEnd ∧ aggregateFor .seniors s.gifts ≤ 153) := by
  simp [seniorGiver]
  grind

theorem admitFund_agrees (x : GiftReturn) (f : Fund) : admitFund x f = true ↔ admittedFund x f := by
  simp [admitFund,admittedFund,validSenior,seniorGiver_agrees,giftLine_agrees,giftCash]
  grind

def retainedGifts (x : GiftReturn) : List Gift := (rawGifts x).filter (admitFund x ·.selected)

theorem retained_iff (x : GiftReturn) (g : Gift) :
    g ∈ retainedGifts x ↔ g ∈ rawGifts x ∧ admittedFund x g.selected := by
  simp [retainedGifts,admitFund_agrees]

structure GiftTotals where
  thisFund : Nat
  allFunds : Nat
  cash : Nat

def designated (x : GiftReturn) (f : Fund) : GiftTotals :=
  let gs := retainedGifts x
  ⟨aggregateFor f gs,total gs,giftCash x - x.givenWithoutDesignee⟩

def singleShort (q : GiftTotals) : Bool := q.thisFund == q.allFunds && q.cash < q.allFunds

def chargedShare (q : GiftTotals) (posted : Option Nat) : Nat × Nat :=
  if q.allFunds ≤ q.cash then (q.thisFund,1)
  else if singleShort q then (posted.getD 0,1)
  else (q.thisFund * q.cash,q.allFunds)

def shareTerms (q : GiftTotals) (posted : Option Nat) (s : Nat × Nat) : Prop :=
  (q.allFunds ≤ q.cash ∧ s.2 = 1 ∧ s.1 = q.thisFund) ∨
  (q.cash < q.allFunds ∧
     ((q.thisFund = q.allFunds ∧ s.2 = 1 ∧ s.1 = posted.getD 0) ∨
      (q.thisFund ≠ q.allFunds ∧ s.2 = q.allFunds ∧ s.1 = q.cash * q.thisFund)))

theorem chargedShare_agrees (q : GiftTotals) (v : Option Nat) (s : Nat × Nat) :
    chargedShare q v = s ↔ shareTerms q v s := by
  rcases s with ⟨a,b⟩
  simp [chargedShare,shareTerms,singleShort,Nat.mul_comm q.cash]
  grind

def giftInstructions : Fund → String
  | .seniors => "You may contribute $1 or more in whole dollars. Designate part or all of your eligible senior exemption credit."
  | .dementia => "You may contribute $1 or more in whole dollars. Research the cure and treatment of Alzheimer’s disease."
  | .endangered => "You may contribute $1 or more in whole dollars. Obtain designations for the preservation program under Fish and Game §1770."
  | .breast => "You may contribute $1 or more in whole dollars. Research the cure, screening and treatment of breast cancer."
  | .firefighters => "You may contribute $1 or more in whole dollars. Construct and maintain the firefighter memorial on State Capitol grounds."
  | .food => "You may contribute $1 or more in whole dollars. Support the Emergency Food Assistance Program."
  | .officers => "You may contribute $1 or more in whole dollars. Build and maintain the Sacramento memorial and support the Foundation’s activities for families of slain peace officers."
  | .cancer => "You may contribute $1 or more in whole dollars. Research causes, detection and prevention. Expand community education and prevention and awareness activities for disproportionately at-risk or afflicted communities."
  | .supplies => "You may contribute $1 or more in whole dollars. Provide school supplies for homeless children."
  | .parks => "You may contribute $1 or more in whole dollars. Pay issuance costs and protect and preserve state parks. A contribution of $195 or more entitles you to one DPR pass per return, valid for one year from issuance for unlimited day use at parks listed online for annual vehicle passes."
  | .coast => "You may contribute $1 or more in whole dollars. Fund grants and programs protecting, preserving or enhancing coastal resources and promoting coastal and marine education in underserved communities."
  | .animals => "You may contribute $1 or more in whole dollars. Prevent and eliminate cat and dog homelessness, including spay and neuter programs."
  | .advocacy => "You may contribute $1 or more in whole dollars. Conduct sessions and ongoing activities of the Senior Legislature on behalf of older persons."
  | .wildlife => "You may contribute $1 or more in whole dollars. Rehabilitate injured, sick or orphaned native wildlife and support wildlife conservation education."
  | .mental => "You may contribute $1 or more in whole dollars. Fund Crisis Intervention Team training of peace officers in safe engagement and assistance for persons living with mental illness."
  | .als => "You may contribute $1 or more in whole dollars. Support clinicians, scientists and academic and industry organizations collaborating on ALS cure, screening and treatment."
  | .pediatric => "You may contribute $1 or more in whole dollars. Support research on the cure, screening and treatment of pediatric cancers."
  | .parkinson => "You may contribute $1 or more in whole dollars. Support the Richard Paul Hemann program under Health and Safety §§103870 et seq."

structure Donation where
  requiredFormCaption : String
  instructionsForWholeDollarsFromOne : String
  irrevocableDesignationDollars : Nat
  contributionNumerator : Nat
  deductionBaseUnderArticle6Numerator : Nat
  denominator : Nat
  entitledToOneParksPass : Bool
  ftbSupplyNameAddressAndInformationToDPR : Bool
  undesignatedNetToGeneralFundDollars : Nat
  deriving Repr, DecidableEq, ToJson

def netGeneralGift (x : GiftReturn) : Nat :=
  if x.original then
    min x.givenWithoutDesignee (giftCash x) - x.directActualFTBCollectionAndAdministrationCosts
  else 0

def issueDonation (f : Fund) (x : GiftReturn) (q : GiftTotals) (s : Nat × Nat) : Donation :=
  let pass := f == .parks && passCost * s.2 ≤ s.1
  let deduct := if f == .parks && x.parksPassReceived then s.1 - passCost * s.2 else s.1
  ⟨checkoffCaption f,giftInstructions f,q.thisFund,s.1,deduct,s.2,pass,
     pass && !x.contributionComputationError,netGeneralGift x⟩

def donorFacts :=
  "Use the original 2025 return and postings. Its designations are irrevocable. Verify status after 2026, signers, unassigned cash, and the FTB posting for a single short-funded gift."

def donorRun (f : Fund) (x : GiftReturn) : Outcome Donation :=
  let q := designated x f
  let ready := x.original && x.filingYear ≤ 2026 && (x.form != .fiduciary541 || x.jointSigner.isNone) &&
    x.givenWithoutDesignee ≤ giftCash x &&
    (!singleShort q || x.creditedOnSinglePartlyFundedGift.any (· ≤ q.cash))
  recordWhen (giftLine x f && (x.form != .fiduciary541 || f == .officers)) ready donorFacts
    (issueDonation f x q (chargedShare q x.creditedOnSinglePartlyFundedGift))

def dueDonation (f : Fund) (x : GiftReturn) (q : GiftTotals) (s : Nat × Nat) (a : Donation) : Prop :=
  a.requiredFormCaption = checkoffCaption f ∧ a.instructionsForWholeDollarsFromOne = giftInstructions f ∧
  a.irrevocableDesignationDollars = q.thisFund ∧ a.denominator = s.2 ∧ a.contributionNumerator = s.1 ∧
  (a.entitledToOneParksPass ↔ f = .parks ∧ 195 * s.2 ≤ s.1) ∧
  (a.ftbSupplyNameAddressAndInformationToDPR ↔ a.entitledToOneParksPass ∧ ¬x.contributionComputationError) ∧
  a.deductionBaseUnderArticle6Numerator = s.1 - (if f = .parks ∧ x.parksPassReceived then 195 * s.2 else 0) ∧
  a.undesignatedNetToGeneralFundDollars =
    if x.original then
       min (giftCash x) x.givenWithoutDesignee - x.directActualFTBCollectionAndAdministrationCosts else 0

def donorLaw (f : Fund) (x : GiftReturn) : Outcome Donation → Prop :=
  let q := designated x f
  recordLaw (listsLine x f ∧ (x.form = .fiduciary541 → f = .officers))
    (x.original ∧ x.filingYear ≤ 2026 ∧ (x.form = .fiduciary541 → x.jointSigner = none) ∧
     giftCash x ≥ x.givenWithoutDesignee ∧
     (q.cash < q.thisFund → q.allFunds = q.thisFund →
        ∃ v, x.creditedOnSinglePartlyFundedGift = some v ∧ v ≤ q.cash)) donorFacts fun a =>
    ∃ s, shareTerms q x.creditedOnSinglePartlyFundedGift s ∧ dueDonation f x q s a

theorem donation_agrees (f : Fund) (x : GiftReturn) (q : GiftTotals) (s : Nat × Nat) (a : Donation) :
    issueDonation f x q s = a ↔ dueDonation f x q s a := by
  rcases a with ⟨name,inst,amt,num,ded,den,pass,send,net⟩
  unfold issueDonation dueDonation
  simp only []
  rw [Donation.mk.injEq, bool_equivalence _ pass, bool_equivalence _ send]
  simp [passCost,netGeneralGift,Nat.min_comm x.givenWithoutDesignee]
  grind

theorem donor_agrees (f : Fund) (x : GiftReturn) (y : Outcome Donation) :
    donorRun f x = y ↔ donorLaw f x y := by
  unfold donorRun donorLaw
  simp only []
  apply record_agrees
  · simp [giftLine_agrees]; grind
  · cases h : x.creditedOnSinglePartlyFundedGift <;> simp [singleShort] <;> grind
  · intro a
    simp [←chargedShare_agrees,donation_agrees]

def exampleCheckoff (f : Fund) : GiftReturn :=
  let gift := if f == .seniors then 153 else 200
  ⟨.personal,2026,true,⟨[⟨f,gift⟩],68,false,true⟩,none,153,10000,1000,153,950,0,0,none,false,f == .parks⟩

def donateOnReturn (f : Fund) : Rule :=
  rule (donorLaw f) (donorRun f) (donor_agrees f) (exampleCheckoff f)

theorem parks_value_and_deduction :
    donorRun .parks (exampleCheckoff .parks) =
      .ordinary ⟨checkoffCaption .parks,giftInstructions .parks,200,200,5,1,true,true,0⟩ ∧
    donorRun .parks { exampleCheckoff .parks with form := .fiduciary541 } = .outside ∧
    donorRun .parks { exampleCheckoff .parks with taxLiability := 1000 } = .needs donorFacts := by decide +kernel

theorem senior_funding_and_joint_rounding :
    admitFund (exampleCheckoff .seniors) .seniors = true ∧
    admitFund { exampleCheckoff .seniors with taxLiability := 1001 } .seniors = false ∧
    seniorLineLimit { exampleCheckoff .seniors with
      form := .nonresident540NR, line38TenThousandths := 5000
      jointSigner := some (exampleCheckoff .seniors).first } = 153 := by decide +kernel

theorem prorated_parks_entitlement :
    donorRun .parks { exampleCheckoff .parks with
      first := ⟨[⟨.parks,200⟩,⟨.food,100⟩],50,false,false⟩
      reportedSeniorCredit := 0, reportedAndOtherAccountCredits := 0, taxLiability := 799
      parksPassReceived := false } =
      .ordinary ⟨checkoffCaption .parks,giftInstructions .parks,200,40200,40200,300,false,false,0⟩ := by decide +kernel

theorem amendment_and_undeclared_share :
    let x := exampleCheckoff .wildlife
    donorRun .wildlife {x with original := false} = .needs donorFacts ∧
    donorRun .animals {exampleCheckoff .animals with form := .fiduciary541} = .outside ∧
    donorRun .wildlife {x with
      first := ⟨[⟨.wildlife,20⟩],68,false,true⟩, taxLiability := 1053
      givenWithoutDesignee := 30, directActualFTBCollectionAndAdministrationCosts := 5} =
      .ordinary ⟨checkoffCaption .wildlife,giftInstructions .wildlife,20,20,20,1,false,false,25⟩ :=
    by decide +kernel

end TaxLaw.CheckCalifornia
