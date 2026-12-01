import TaxLaw.ReviewEvidence
import TaxLaw.ConservationAtDeath
import TaxLaw.ExchangeOfClaims
import TaxLaw.SecuredInterest

namespace TaxLaw.ValuationEvidence
open Lean CodeConstructionLaw ReviewEvidence
open Succession (Easement eligibleLand percentLand landDiscount)
open IncomeDeductionsLaw (printedUPercentage)

/-- Schedule U, lines 11–14. Truncation through three decimals
    preserves the ceiling on the percentage-point shortfall. -/
def truncated (n d : Nat) := 40 - 2*((300 - 1000*n/d + 9)/10)

theorem keep_statutory_fraction (n d : Nat) :
    truncated n d = 40 - 2*(30 - 100*n/d) := by
  have divide : (1000*n/d)/10 = (100*n)/d := by
    rw [Nat.div_div_eq_div_mul]
    have expand : 1000*n = (100*n)*10 := by omega
    rw [expand, Nat.mul_div_mul_right _ _ (by decide : 0 < 10)]
  unfold truncated
  omega

def percentages (p : Easement) : List (Norm Effect) :=
  let e := eligibleLand p
  let d := p.netUnrestrictedAtContribution
  let ok := e && d > 0
  let law := percentLand p
  let shown := printedUPercentage p
  [clause (e && d == 0) False (.missing "Positive unrestricted value net of retained development rights."),
   clause ok False (.units "statutory percentage points" law),
   clause ok False (.units "percentage points using nearest-thousandth line 11" shown),
   clause (ok && shown != law) False (.conflict "Nearest-thousandth presentation changes the statutory ceiling."),
   clause ok False (.units "statutory exclusion in dollars for this parcel alone" (min 500000 (landDiscount p)))]

def timber : Easement :=
  let x := IncomeDeductionsLaw.landSample 299999
  IncomeDeductionsLaw.estateEasement x x.parcel

theorem near_thirty :
    percentLand timber = 38 ∧ printedUPercentage timber = 40 ∧
    truncated timber.easementAtContribution timber.netUnrestrictedAtContribution = 38 ∧
    landDiscount timber = 304000 := by decide +kernel

/-- OLRC's editorial note points to §265(b)(6)(A)(ii). The
    computation distinguishes that reading and an unmodified-debt
    comparison. All four amounts below are quarter-dollars. -/
structure Rural where
  portion : ProtectedLaw.Attributable265
  institutionSubjectTo265b : Bool
  directlyDisallowedUnder265a : Bool
  deriving Repr, ToJson, FromJson

def editorialBasis (p : ProtectedLaw.Attributable265) := p.basis-p.debtAmount
def unmodifiedBasis (p : ProtectedLaw.Attributable265) := p.basis-4*p.debtAmount

def carrying (x : Rural) : List (Norm Effect) :=
  let p := x.portion
  let institution := p.qualifiedPortion && x.institutionSubjectTo265b
  let both := institution && x.directlyDisallowedUnder265a
  [clause (p.qualifiedPortion && x.directlyDisallowedUnder265a) False (.ratio p.carryingInterest 4),
   clause institution False (.ratio p.basis 4),
   clause both False (.duty "Remove directly disallowed interest from the §265(b) computation."),
   clause both False (.reference "US:265/b/6/A/ii"),
   clause both False (.ratio (editorialBasis p) 4),
   clause both p.crossReferenceB6AiiConfirmed (.ratio (unmodifiedBasis p) 4),
   clause (both && !p.crossReferenceB6AiiConfirmed && editorialBasis p != unmodifiedBasis p) False
     (.conflict "The editorial correction of the extra (a) changes the residual exempt basis.")]

theorem debt_covers_basis (p : ProtectedLaw.Attributable265) (enough : p.basis ≤ p.debtAmount) :
    editorialBasis p = 0 ∧ unmodifiedBasis p = 0 := by
  unfold editorialBasis unmodifiedBasis
  omega

/-- Government bonds issued after 1954 and before July 2, 1982.
    Pub. L. 113-295 §221(a)(86) states the discount rule in (c)(1).
    Pub. L. 115-141 div. U §401(c)(1)(H) limits the later deletion
    to instruments issued on or after July 2, 1982. Reg. §1.1037-1
    computes the old discount at surrender and subtracts earlier ordinary
    gain. Scope is the later recognition attributable to the old bond. -/
structure Bond where
  exchange : Disposition.Obligation
  originalIssueDate : California.Date
  formerRuleApplicableAfterSavingsAndPriorInclusions : Bool
  originalIssueDiscountDollars : Nat
  intentionToCallBeforeMaturity : Bool
  completeMonthsHeldToExchange : Nat
  completeMonthsIssueToMaturity : Nat
  ordinaryRecognizedOnExchangeDollars : Nat
  laterRecognizedGainDollars : Nat
  deriving Repr, ToJson, FromJson

def historicIssue (d : California.Date) := d.valid && d.stamp > 19541231 && d.stamp < 19820702

def oldOrdinary (x : Bond) (b : Disposition.Book) (savingsCap : Option Nat) : Nat × Nat :=
  let d := x.completeMonthsIssueToMaturity
  let months := if x.intentionToCallBeforeMaturity then d else x.completeMonthsHeldToExchange
  let atExchange := min (x.originalIssueDiscountDollars*months)
      (d*min b.realized.toNat (savingsCap.getD b.realized.toNat))
  let remaining := atExchange - d*x.ordinaryRecognizedOnExchangeDollars
  (min remaining (d*min x.laterRecognizedGainDollars b.deferred.toNat), d)

def exchanged (x : Bond) : List (Norm Effect) :=
  match ExchangeGainLaw.government x.exchange with
  | none => [clause True False (.conflict "Check inconsistent transferability facts.")]
  | some none => [clause False False (.reference "US:1037/b/1")]
  | some (some (b,price,cap)) =>
    let relevant := b.deferred > 0 && x.laterRecognizedGainDollars > 0
    let historic := historicIssue x.originalIssueDate
    let inputs := x.formerRuleApplicableAfterSavingsAndPriorInclusions &&
      x.completeMonthsIssueToMaturity > 0 && x.completeMonthsHeldToExchange ≤ x.completeMonthsIssueToMaturity &&
      x.ordinaryRecognizedOnExchangeDollars ≤ b.recognized.toNat
    let (n,d) := oldOrdinary x b cap
    [clause price.isSome False (.units "replacement issue price in dollars" (price.getD 0)),
     clause cap.isSome False (.units "ordinary income ceiling on surrendered obligation in dollars" (cap.getD 0)),
     clause (relevant && !x.originalIssueDate.valid) False (.missing "Old issue date."),
     clause (relevant && x.originalIssueDate.valid && !historic) False
       (.reference "US:1271"),
     clause (relevant && historic && !inputs) False (.missing "Applicable former law, months, prior inclusions and ordinary boot."),
     clause (relevant && inputs) (!historic) (.ratio n d)]

def oldBond : Bond :=
  ⟨⟨true,⟨800,100,650⟩,true,false,500,400,300⟩,⟨1982,7,1⟩,true,200,false,120,240,70,150⟩

theorem transition_cutoff :
    historicIssue ⟨1982,7,1⟩ ∧ !historicIssue ⟨1982,7,2⟩ ∧
    ((exchanged oldBond).map judge)[5]? = some (.enacted (.ratio 7200 240)) :=
  by decide +kernel

end TaxLaw.ValuationEvidence
