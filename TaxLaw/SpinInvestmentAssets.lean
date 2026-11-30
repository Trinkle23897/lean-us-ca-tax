import TaxLaw.SpinOwnershipRequirements

namespace TaxLaw.CorporateEarningsLaw
open Lean

inductive SpinPositionKind where
  | cash | corporateInterest | partnerInterest | debt | derivative | foreignCurrency | similar | operating
  deriving Repr, FromJson, ToJson, DecidableEq
inductive FinancialUse where
  | lending954 | bank581or7701 | licensedInsurance | other
  deriving Repr, FromJson, ToJson, DecidableEq
structure SpinPosition where
  kind : SpinPositionKind
  fairValue : Nat
  activeRegularUse : FinancialUse := .other
  substantiallyAllIncomeUnrelated : Bool := false
  dealerSecurityMarked475 : Bool := false
  countByAntiAvoidanceRule : Bool := false
  deriving Repr, FromJson, ToJson
def financeException (x : SpinPosition) :=
  x.activeRegularUse != .other && x.substantiallyAllIncomeUnrelated
def countsAsInvestment355 (x : SpinPosition) :=
  x.countByAntiAvoidanceRule || (x.kind != .operating && !financeException x && !x.dealerSecurityMarked475)
def investmentFMV (positions : List SpinPosition) :=
  ((positions.filter countsAsInvestment355).map (·.fairValue)).sum
inductive Investee where
  | corporation (powerIgnoring1504a4 : JointPower)
  | partnership (attributedBusinessIgnoringFiveYears : Bool)
  deriving Repr, FromJson, ToJson, DecidableEq
def affiliate355 : Investee → Bool
  | .corporation p => p.voteBP ≥ 2000 && p.valueBP ≥ 2000
  | .partnership b => b
def corporateInvestee : Investee → Bool
  | .corporation _ => true
  | _ => false
def replaceable355 (i : Investee) (x : SpinPosition) :=
  x.kind == .debt ||
    (if corporateInvestee i then x.kind == .corporateInterest || x.kind == .derivative
     else x.kind == .partnerInterest)
structure SpinAffiliate where
  investee : Investee
  instrumentsItIssued : List SpinPosition
  shareOfUnderlyingBP : Nat
  underlyingAssets : List SpinPosition
  deriving Repr, FromJson, ToJson
def outerPositions (s : SpinAffiliate) :=
  if affiliate355 s.investee then
    s.instrumentsItIssued.filter (fun a => !replaceable355 s.investee a || a.countByAntiAvoidanceRule)
  else s.instrumentsItIssued
def underlying355 (s : SpinAffiliate) :=
  if affiliate355 s.investee then s.shareOfUnderlyingBP * investmentFMV s.underlyingAssets else 0
def affiliateAssets355 (s : SpinAffiliate) :=
  10000 * investmentFMV (outerPositions s) + underlying355 s
def validAffiliate355 (s : SpinAffiliate) :=
  s.shareOfUnderlyingBP ≤ 10000 && match s.investee with
    | .corporation p => powerSize p ≤ 10000
    | .partnership _ => true

-- One issuer immediately after the series of transactions. The
-- denominator is the independently established value of all assets
-- after eliminations. Supply one investee record per entity and
-- consolidate deeper layers without counting any interest twice.
structure SpinPortfolio where
  direct : List SpinPosition
  affiliates : List SpinAffiliate
  allAssetsValue : Nat
  ownershipBeforeAndAfter318 : List (JointPower × JointPower)
  regulatoryExclusion355g : Bool := false
  deriving Repr, FromJson, ToJson
def investmentBasisPoints (p : SpinPortfolio) :=
  10000 * investmentFMV p.direct + (p.affiliates.map affiliateAssets355).sum
def newController (p : SpinPortfolio) :=
  p.ownershipBeforeAndAfter318.any (fun pair => powerSize pair.1 < 5000 && powerSize pair.2 ≥ 5000)
def validSpinPortfolio (p : SpinPortfolio) :=
  p.affiliates.all validAffiliate355 && p.allAssetsValue > 0 &&
    investmentBasisPoints p ≤ p.allAssetsValue*10000 &&
    p.ownershipBeforeAndAfter318.all (fun pair => max (powerSize pair.1) (powerSize pair.2) ≤ 10000)
def disqualifiedInvestment (p : SpinPortfolio) : Bool :=
  3*investmentBasisPoints p ≥ 20000*p.allAssetsValue
def investmentBar355 (p : SpinPortfolio) :=
  disqualifiedInvestment p && newController p && !p.regulatoryExclusion355g
def maximumInvestment (ps : List SpinPortfolio) : Nat × Nat :=
  ps.foldl (fun (highest : Nat × Nat) p =>
    let n := investmentBasisPoints p
    let d := 10000*p.allAssetsValue
    if newController p && !p.regulatoryExclusion355g && n*highest.2 > highest.1*d then
      (n,d) else highest) (0,1)

def investmentCompanySpin (bp : Nat) : SpinPortfolio :=
  let direct := [{kind := SpinPositionKind.cash,fairValue := 180}]
  let company : SpinAffiliate :=
    ⟨.corporation ⟨2000,bp⟩,[{kind := .corporateInterest,fairValue := 120}],2000,
     [{kind := .debt,fairValue := 100},{kind := .operating,fairValue := 500}]⟩
  ⟨direct,[company],300,[(⟨0,4999⟩,⟨0,5000⟩)],false⟩
theorem two_distinct_control_tests :
    investmentBasisPoints (investmentCompanySpin 1999) = 300*10000 ∧
    investmentBasisPoints (investmentCompanySpin 2000) = 200*10000 ∧
    investmentBar355 (investmentCompanySpin 2000) ∧
    ¬investmentBar355 {investmentCompanySpin 2000 with allAssetsValue := 301} ∧
    ¬investmentBar355 {investmentCompanySpin 2000 with ownershipBeforeAndAfter318 := [(⟨5000,0⟩,⟨0,5000⟩)]} :=
  by decide +kernel

def investmentRows355 (issuers : List SpinPortfolio) (valid : Bool) : List Finding :=
  let affiliates := issuers.flatMap (·.affiliates)
  let weighted := issuers.flatMap (fun p =>
    (p.direct.map (fun x => (x,10000))) ++ p.affiliates.flatMap (fun t =>
      ((outerPositions t).map (fun x => (x,10000))) ++
      if affiliate355 t.investee then t.underlyingAssets.map (fun x => (x,t.shareOfUnderlyingBP)) else []))
  let byKind := fun k => shareIf valid ((weighted.map
    (fun (a,s) => if countsAsInvestment355 a && a.kind == k then a.fairValue*s else 0)).sum) 10000
  let finance := fun k => instructionIf (valid && weighted.any
    (fun x => financeException x.1 && x.1.activeRegularUse == k))
  let corps := affiliates.filter (fun t => affiliate355 t.investee && corporateInvestee t.investee)
  let firms := affiliates.filter (fun t => affiliate355 t.investee && !corporateInvestee t.investee)
  let ineligible := valid && issuers.any investmentBar355
  let tell := instructionIf valid
  [instructionIf ineligible "Disallow §355 and related §356.",
   instructionIf (valid && issuers.any disqualifiedInvestment) "A corporation meets the investment threshold.",
   instructionIf ineligible "A holder newly reaches half in that disqualified corporation.",
   tell "Measure value after the transaction.",tell "Test each corporation separately.",
   instructionIf (valid && issuers.any disqualifiedInvestment) "At least two thirds of total asset value.",
   instructionIf false "The first-year three-fourths threshold predates 2025.",
   tell "Classify investment assets.",
   byKind .cash,byKind .corporateInterest,byKind .partnerInterest,byKind .debt,
   byKind .derivative,byKind .foreignCurrency,byKind .similar,
   instructionIf (valid && weighted.any (fun x => financeException x.1)) "Exclude qualifying active and regular financial use.",
   finance .lending954 "Lending or finance.",finance .bank581or7701 "Bank or equivalent institution.",
   finance .licensedInsurance "Licensed or regulated insurance.",
   instructionIf (valid && weighted.any (fun x => financeException x.1)) "Substantially all income comes from unrelated persons.",
   instructionIf (valid && weighted.any (fun x => x.1.dealerSecurityMarked475)) "Exclude the marked §475 dealer position.",
   instructionIf (valid && !corps.isEmpty) "Exclude covered instruments issued by the controlled entity.",
   shareIf valid ((corps.map underlying355).sum) 10000,
   instructionIf (valid && !corps.isEmpty) "Both corporate tests reach 20%, ignoring §1504(a)(4) stock.",
   instructionIf (valid && !firms.isEmpty) "Exclude active partnership interests and obligations.",
   shareIf valid ((firms.map underlying355).sum) 10000,
   tell "Check holder ownership before and after.",tell "Half by voting power or value.",tell "Apply §318.",
   tell "Include a series of transactions.",tell "Apply the anti-avoidance regulations.",
   tell "Examine covered transactions.",tell "Account for related persons and indirect arrangements.",
   instructionIf (valid && weighted.any (fun x => x.1.countByAntiAvoidanceRule)) "Include property substituted for investments.",
   instructionIf (valid && issuers.any (·.regulatoryExclusion355g)) "Apply the established distribution exclusion under the regulations.",
   tell "Apply required ownership modifications."]
end TaxLaw.CorporateEarningsLaw
