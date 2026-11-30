import TaxLaw.CompanyBusinessTests

namespace TaxLaw.CorporateEarningsLaw
open Lean
open California (Date)

-- Reg. §§1.267A-5(a)(14), 1.954-1(f). A branch or disregarded
-- entity counts as a corporation. Supply ownership with §958
-- adjustments and without downward §318(a)(3) attribution.
structure Control954 where
  votes : Nat
  allVotes : Nat
  value : Nat
  allValue : Nat
  deriving Repr, FromJson, ToJson
def validControl954 (c : Control954) := c.allValue > 0 && c.value ≤ c.allValue && c.votes ≤ c.allVotes
def controls954 (c : Control954) := 2*c.value > c.allValue || 2*c.votes > c.allVotes
inductive Relationship954 where
  | none
  | controlsOrControlled (one : Control954)
  | samePersons (payer recipient : Control954)
  deriving Repr, FromJson, ToJson
def related954 : Relationship954 → Bool
  | .none => false
  | .controlsOrControlled c => controls954 c
  | .samePersons p c => controls954 p && controls954 c
def controlFacts954 : Relationship954 → Bool
  | .none => true
  | .controlsOrControlled c => validControl954 c
  | .samePersons p c => validControl954 p && validControl954 c
inductive SpecifiedPayer where
  | domestic | taxableBranch | cfc (largestUSHolder958BP : Nat) | outside
  deriving Repr, DecidableEq, FromJson, ToJson
def payer267A : SpecifiedPayer → Bool
  | .domestic | .taxableBranch => true
  | .cfc size => 1000 ≤ size && size ≤ 10000
  | .outside => false
def validPayer267A : SpecifiedPayer → Bool
  | .cfc size => size ≤ 10000
  | _ => true

inductive CoveredExpense where
  | interest | royalty | structuredInterest | outside
  deriving DecidableEq, Repr, FromJson, ToJson
structure MismatchParty where
  connection : Relationship954
  mismatchByDesign : Bool := false
  foreseeable : Bool := false
  sharesBenefit : Bool := false
  deriving Repr, FromJson, ToJson
def structuredParty (p : MismatchParty) := p.mismatchByDesign && p.foreseeable && p.sharesBenefit
def connectedMismatch (p : MismatchParty) := related954 p.connection || structuredParty p

inductive MismatchArrangement where
  | instrument (differentTreatment royaltyInExchangeForProperty : Bool)
  | ignored (assignedDualInclusionOffset : Nat)
  | deemedBranch (exemptAtHome : Bool)
  | reverse (taxedByLocalBranch : Nat)
  | branchConflict
  | repo (connectedAmountIncluded : Nat)
  | imputedUSOnly
  | other
  deriving Repr, FromJson, ToJson
structure ForeignInclusion where
  -- Before the payment-specific preference. Ignore generally
  -- applicable deductions, withholding credits and defensive rules.
  counted : Nat
  offset : Nat := 0
  specificRateBP : Nat := 10000
  normalRateBP : Nat := 10000
  expectedYearEnd : Option Date := none
  imposesTax : Bool := true
  -- Corresponding amount that would be included if the
  -- particular hybrid or branch distinction were removed.
  withMatchingTreatment : Nat
  participationRelief : Bool := false
  multipleOrNoResidence : Bool := false
  deriving Repr, FromJson, ToJson
def delayed267A (yearEnd : Date) (t : ForeignInclusion) :=
  t.imposesTax && t.expectedYearEnd.any (fun d => (ISO.afterMonths yearEnd 36).stamp < d.stamp)
def foreignOffset (t : ForeignInclusion) : Rat :=
  (t.counted : Rat)-(t.counted-t.offset : Nat)*(min t.normalRateBP t.specificRateBP : Rat)/t.normalRateBP
def foreignInclusion267A (yearEnd : Date) (total : Nat) (t : ForeignInclusion)
    (antiAvoidance : Bool := false) : Rat :=
  if !t.imposesTax || delayed267A yearEnd t then 0 else
    let lost := foreignOffset t
    if 10*lost ≥ 9*(total:Rat) then 0
    else if !antiAvoidance && 10*lost ≤ total then t.counted
    else t.counted-lost
structure HybridReductions where
  residentOrBranch : Nat := 0
  section951 : Nat := 0
  section1293 : Nat := 0
  testedSubjectTo250 : Nat := 0
  testedFull : Nat := 0
  deriving Repr, FromJson, ToJson
def netUSInclusion267A (r : HybridReductions) : Rat :=
  (r.residentOrBranch+r.section951+r.section1293+r.testedFull : Nat) + (r.testedSubjectTo250:Rat)/2

-- One aggregate claim against a hybrid deduction. The accounting
-- pool is net of prior-priority claims and actual reimbursements.
-- Split payments for multiple deductions or disjoint recipient
-- interests. Pro rate competing claims at the same priority.
structure ImportedOffset where
  incurredBy : MismatchParty
  availableDeduction : Nat
  afterSuperiorClaims : Nat
  equalPriorityOtherClaims : Nat := 0
  linksNetOfOtherPayments : List Nat := []
  everyIntermediaryConnected : Bool := false
  factualPlan : Bool := false
  deriving Repr, FromJson, ToJson
def imported267A (c : ImportedOffset) (payee : MismatchParty) (eligible : Rat) : Rat :=
  if !connectedMismatch c.incurredBy ||
      (!c.linksNetOfOtherPayments.isEmpty && !(connectedMismatch payee && c.everyIntermediaryConnected))
    then 0 else
    let claim := c.linksNetOfOtherPayments.foldl (fun n (cap : Nat) => min n (cap:Rat)) eligible
    let pool := claim+c.equalPriorityOtherClaims
    if pool == 0 then 0 else min (c.afterSuperiorClaims : Rat) pool * claim / pool
structure HybridPayment where
  id : Nat
  kind : CoveredExpense
  amount : Nat
  party : MismatchParty
  relation : MismatchArrangement
  transparentUS : Bool := false
  transparentForeign : Bool := false
  inclusion : ForeignInclusion
  reductions : HybridReductions := {}
  -- Reg. §1.267A-3(a)(4). U.S. interest is foreign principal
  -- or basis recovery. Other principal is included abroad within
  -- the same 36-month window. Net of any earlier uses.
  qualifyingPrincipalOffset : Nat := 0
  imported : Option ImportedOffset := none
  principalAvoidancePurpose : Bool := false
  purposeToLimitSubpartF : Bool := false
  additionalTaxResidentInclusion : Nat := 0
  -- Only qualifying gain or loss under Reg. §1.988-2(b)(4),(c).
  currencyGain988 : Int := 0
  deriving Repr, FromJson, ToJson
def ignored267A (x : HybridPayment) : Nat :=
  match x.relation with
  | .ignored _ => if connectedMismatch x.party then x.amount else 0
  | _ => 0
def dualAssigned (x : HybridPayment) :=
  match x.relation with | .ignored n => n | _ => 0
def arrangement267A (endDay : Date) (x : HybridPayment) : Rat :=
  let i := x.inclusion
  let lost := max 0 ((i.withMatchingTreatment:Rat)-foreignInclusion267A endDay x.amount i)
  match x.relation with
  | .deemedBranch excluded => if excluded then x.amount else 0
  | path =>
    if !connectedMismatch x.party then 0 else
      match path with
      | .instrument different property =>
        if (different || delayed267A endDay i) && !(property && x.kind == .royalty)
          then max 0 (lost-x.qualifyingPrincipalOffset) else 0
      | .ignored dual => (x.amount-dual:Nat)
      | .reverse branchTaxed => max 0 (lost-branchTaxed)
      | .branchConflict | .imputedUSOnly => lost
      | .repo recognized => max 0 (lost-recognized)
      | _ => 0
structure HybridAmounts where
  disqualifiedHybrid : Rat
  imported : Rat
  antiAvoidance : Rat
  denied : Rat
  deriving Repr, DecidableEq
def tentative267A (endDay : Date) (x : HybridPayment) : HybridAmounts :=
  if x.kind == .outside then ⟨0,0,0,0⟩ else
  let included := netUSInclusion267A x.reductions
  let direct := max 0 (arrangement267A endDay x-included)
  let available := max 0 ((x.amount:Rat)-direct-included)
  let full := foreignInclusion267A endDay x.amount x.inclusion
  let imported := (x.imported.map (fun c => imported267A c x.party (min available full))).getD 0
  let offset := foreignInclusion267A endDay x.amount x.inclusion true + x.additionalTaxResidentInclusion
  let anti := if x.principalAvoidancePurpose then max 0 ((x.amount:Rat)-offset) else 0
  -- Within a tested slice any overlapping anti-avoidance no-inclusion
  -- and direct denial are nested. Imported amounts require inclusion.
  ⟨direct,imported,anti,min x.amount (max direct anti + imported)⟩
end TaxLaw.CorporateEarningsLaw
