import TaxLaw.ReviewCorporateStateEvents
import TaxLaw.AmountReplaced

namespace TaxLaw.MitigationSale
open Lean CodeConstructionLaw ReviewEvidence
open ReviewCorporate (GovernmentPurchase specialGovernmentConversion deemedCaliforniaEvent)
open Disposition (MoneyEvent ReplacementResult moneyTerms)

/-- §1033(h)(2) via RTC §24949.5(a) can deem the use similar
    independently of the ordinary service-or-use test. -/
structure Land extends Rebuilding.Land where
  inFederallyDeclaredDisasterArea : Bool
  convertedBecauseOfThatDisaster : Bool
  replacementOfTangibleBusinessType : Bool
  deriving Repr, ToJson, FromJson

/-- Optional 2025 cash sale of a C corporation's California business land
    under a qualifying mitigation program, without an independent taking
    or threat. Only a direct replacement is contemplated. The two verified
    extension dates must reflect any applicable deadline relief. -/
structure Sale where
  transfer : GovernmentPurchase
  land : Option Land
  deriving Repr, ToJson, FromJson

def eligible (q : GovernmentPurchase) (s : Land) :=
  q.taxYearBegins == California.Date.mk 2025 1 1 &&
  (match q.program with | .hazard .. => true | _ => false) &&
  specialGovernmentConversion q == some true && Rebuilding.allowedLand s.toLand &&
  s.firstThreat.isNone && s.stock.isNone

/-- Recompute the window, including the test for a related seller's
    acquisition from an unrelated party. The mitigation designation alone
    does not establish a taking for the three-year period. -/
def event (ca : Bool) (s : Land) : MoneyEvent :=
  let e := {Rebuilding.takingLand ca s.toLand with
    reason := .governmentStaffordOrFloodMitigation
    disasterInvestmentOrBusiness := s.inFederallyDeclaredDisasterArea && s.convertedBecauseOfThatDisaster}
  let w := Disposition.conversionWindow ca e
  let b := {Rebuilding.vehicle s.toLand with tangibleBusinessType := s.replacementOfTangibleBusinessType}
  let other := s.sellerAcquiredFromUnrelated.any (fun d => w.1 ≤ d.stamp && d.stamp ≤ w.2)
  ⟨e, s.gross, s.gross - s.oldAdjustedBasis, if ca then s.caElected else s.usElected,
    [{b with parties := {b.parties with portionBoughtFromUnrelatedDuringPeriod := other}}]⟩

def gain (ca : Bool) (s : Land) : ReplacementResult :=
  moneyTerms ca (event ca s)

theorem gain_balance (ca : Bool) (s : Land) :
    let v := gain ca s
    v.recognized + v.deferred = s.gross - s.oldAdjustedBasis ∧
    v.deferred ≤ v.acceptedCosts.sum ∧
    ((event ca s).elected = false → v.recognized = s.gross - s.oldAdjustedBasis) :=
  Disposition.conversion_balance ca (event ca s) (Nat.sub_le ..)

/-- For one direct purchase, cost and cost less unrecognized gain
    agree exactly when there is no deferral. -/
theorem basis_gap (ca : Bool) (s : Land) :
    let d := (gain ca s).deferred
    s.cost1012 - (s.cost1012 - d) = d ∧
    (s.cost1012 - d = s.cost1012 ↔ d = 0) := by
  have limited := (gain_balance ca s).2.1
  have costs : (gain ca s).acceptedCosts.sum ≤ s.cost1012 := by
    simp only [gain, moneyTerms, event, Rebuilding.vehicle, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero]
    have upper (accept : Bool) : (if accept then s.cost1012 else 0) ≤ s.cost1012 := by
      cases accept <;> simp
    exact upper _
  dsimp only
  omega

def filing (s : Land) : CorpContact.Filing :=
  let f := s.firmExcludingEvent
  {f with company := {f.company with
    federalAdjustment := f.company.federalAdjustment + (gain false s).recognized,
    stateAdjustmentBeforeSourcing := f.company.stateAdjustmentBeforeSourcing + (gain true s).recognized}}

def both (q : GovernmentPurchase) (s : Land) : Option CorpContact.Result :=
  if eligible q s then (CorpContact.file (filing s)).toOption else none

theorem both_returns (q : GovernmentPurchase) (s : Land) (r : CorpContact.Result)
    (ok : both q s = some r) :
    let c := s.firmExcludingEvent.company
    eligible q s ∧
    r.us.beforeLoss + r.stateDeductionUS = c.operatingProfit + c.federalAdjustment +
      c.nonbusinessHere + c.nonbusinessElsewhere + (gain false s).recognized ∧
    (filing s).company.stateAdjustmentBeforeSourcing =
      c.stateAdjustmentBeforeSourcing + (gain true s).recognized ∧
    r.combined = r.ca.tax + r.us.netTax := by
  unfold both at ok
  split at ok <;> try contradiction
  rename_i active
  have found : CorpContact.file (filing s) = .ok r := by
    cases h : CorpContact.file (filing s) <;> simp_all [Except.toOption]
  have settled := (CorpContact.received _ _ found).2.2.2
  exact ⟨active, by simp only [filing] at settled; omega, rfl, settled.2⟩

def terms (x : Sale) : List (Norm Effect) :=
  let initial := deemedCaliforniaEvent x.transfer
  match x.land with
  | none => initial
  | some s =>
    let ok := eligible x.transfer s
    let us := gain false s
    let ca := gain true s
    initial ++
      [clause True False (.finding "Within the 2025 corporate land worksheet" ok),
       clause ok False (.units "federal recognized gain in dollars" us.recognized),
       clause ok False (.units "federal deferred gain in dollars" us.deferred),
       clause ok False (.units "California recognized gain in dollars" ca.recognized),
       clause ok False (.units "California deferred gain in dollars" ca.deferred),
       clause ok False (.units "federal basis in dollars" (s.cost1012 - us.deferred : Nat)),
       clause ok (ca.deferred > 0) (.units "California cost basis in dollars" s.cost1012),
       clause (ok && ca.deferred > 0) False
         (.units "candidate dollars if RTC §24947 reduces §24944 basis" (s.cost1012 - ca.deferred : Nat)),
       clause (ok && ca.deferred > 0) False
         (.units "candidate dollars if RTC §24912 cost controls" s.cost1012),
       clause (ok && ca.deferred > 0) False
         (.conflict "§24944(a)(2) refers to §24947, but §24947(c) names the pre-1953 case in §24943(b). Neither candidate is used in these current-year returns.")] ++
      match both x.transfer s with
      | none => [clause ok False (.missing "A valid C corporation return for the current settlement.")]
      | some r =>
        [clause ok False (.units "federal corporate net tax in dollars" r.us.netTax),
         clause ok False (.units "California corporate tax in dollars" r.ca.tax),
         clause ok False (.units "combined corporate tax in dollars" r.combined)]

def timely : Land := ⟨Rebuilding.ranch false false, false, false, true⟩
def later : Land := {timely with bought := ⟨2028,1,10⟩}
def stateSale := ReviewCorporate.statePurchase .state
def worksheet : Rule := rule terms (Sale.mk stateSale (some timely))

theorem two_year_window :
    (gain false timely).recognized = 20000 ∧
    (gain true timely).deferred = 80000 ∧
    (gain true later).recognized = 100000 ∧
    (gain false {timely with sellerRelated267Or707 := true}).deferred = 0 ∧
    both (ReviewCorporate.statePurchase .other) timely = none := by decide +kernel

theorem disaster_and_use (ca : Bool) :
    let area := {timely with similarServiceUse := false, inFederallyDeclaredDisasterArea := true}
    let disaster := {area with convertedBecauseOfThatDisaster := true}
    (gain ca area).deferred = 0 ∧
    (gain ca disaster).deferred = 80000 ∧
    (gain ca {disaster with replacementOfTangibleBusinessType := false}).deferred = 0 ∧
    (gain ca {disaster with bought := later.bought}).deferred = 0 := by
  cases ca <;> decide +kernel

set_option maxRecDepth 40000 in
theorem independent_extensions :
    let amounts := fun (s : Land) =>
      (both stateSale s).map fun r => (r.us.netTax,r.ca.tax,r.combined)
    amounts timely = some (22972,10608,33580) ∧
    amounts later = some (38287,17680,55967) ∧
    amounts {later with latestApprovedFTB := some ⟨2028,1,31⟩} =
      some (39772,10608,50380) := by decide +kernel

end TaxLaw.MitigationSale
