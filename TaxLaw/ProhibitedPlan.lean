import TaxLaw.GrantConditions

namespace TaxLaw.TaxExempt
open SourceReading Lean

inductive PlanKind where
  | qualified401 (also4975g2Or3 : Bool)
  | exempt501c17or18
  | neither
  deriving DecidableEq, Repr, FromJson, ToJson

def qualified401 : PlanKind → Bool
  | .qualified401 _ => true
  | _ => false
def federallyTested : PlanKind → Bool
  | .qualified401 b => b
  | .exempt501c17or18 => true
  | .neither => false

inductive Related where
  | creatorOfTrust | substantialContributor | specifiedFamily
  | controlled (votingBP valueBP : Nat)
  | unrelated
  deriving Repr, FromJson, ToJson

def related : Related → Bool
  | .controlled votes value => votes ≥ 5000 || value ≥ 5000
  | .unrelated => false
  | _ => true

inductive Price where
  | registeredMarket (prevailingPrice : Nat)
  | otherMarket (establishedIndependentOffer : Nat)
  | underwritten (filedPrice : Nat) (substantialIndependentAtSamePrice : Bool)
  | directlyIssued (substantialIndependentPrice : Nat)
  deriving Repr, FromJson, ToJson

def acceptablePrice (paid : Nat) : Price → Bool
  | .registeredMarket amount => paid == amount
  | .otherMarket ceiling | .directlyIssued ceiling => decide (paid ≤ ceiling)
  | .underwritten filed same => paid ≤ filed && same

structure Note where
  source : Price
  price : Nat
  issueOutstanding : Nat
  heldByTrust : Nat
  independentHoldings : Nat
  trustAssets : Nat
  heldRelatedObligations : Nat
  deriving Repr, FromJson, ToJson

def deemedSecurity (s : Note) :=
  acceptablePrice s.price s.source && s.issueOutstanding > 0 && s.trustAssets > 0 &&
    4*s.heldByTrust ≤ s.issueOutstanding &&
    s.issueOutstanding ≤ 2*s.independentHoldings && 4*s.heldRelatedObligations ≤ s.trustAssets

structure Approval where
  brandNewOrRenewed : Bool -- otherwise a continuation of an employer demand loan
  employerAssets : Nat
  federallyBarredAsSecurity : Nat
  independentTrustees : Nat
  approvedInWriting : Nat
  previousRefusal : Bool
  unsecuredDisregardingDeemedSecurity : Nat
  trustAssets : Nat
  deriving Repr, FromJson, ToJson
def employerException (q : Approval) :=
  !q.brandNewOrRenewed ||
    (2*q.federallyBarredAsSecurity > q.employerAssets &&
      2*q.approvedInWriting > q.independentTrustees && !q.previousRefusal &&
      4*q.unsecuredDisregardingDeemedSecurity ≤ q.trustAssets)

inductive Action where
  | lend (reasonableRate secured : Bool) (certificate : Option Note) (toEmployer : Option Approval)
  | pay (remuneration reasonableForServices : Nat)
  | preferentialService
  | substantialPurchase (paid adequate : Nat)
  | substantialSale (received adequate : Nat)
  | diversion (substantial : Bool)
  deriving Repr, FromJson, ToJson

def suspectWith (allowCertificate allowEmployer : Bool) : Action → Bool
  | .lend interest secured certificate approval =>
    !interest || !(secured || (allowCertificate && certificate.any deemedSecurity) ||
       (allowEmployer && approval.any employerException))
  | .pay paid reasonable | .substantialPurchase paid reasonable => decide (paid > reasonable)
  | .substantialSale received adequate => decide (received < adequate)
  | .preferentialService => true
  | .diversion b => b

def suspect (plan : PlanKind) := suspectWith (plan != .neither) (qualified401 plan)

theorem security_does_not_waive_interest (plan : PlanKind) (real : Bool)
    (note : Option Note) (employer : Option Approval) :
    suspect plan (.lend false real note employer) = true := rfl

structure Record where
  noticeTaxYear : Option Nat
  reinstatementClaimYear : Option Nat
  satisfiedNoKnowingRecurrence : Bool
  deriving Repr, FromJson, ToJson
structure Transaction where
  qualifyingEntity : PlanKind
  party : Related
  event : Action
  taxYearOfDeal : Nat
  substantialAndIntendedToDivert : Bool
  irs : Record
  state : Record
  fullCalendarYearsTransactionAndExternalExemptionReviewed : Bool
  deriving Repr, FromJson, ToJson

def scope (ca : Bool) (x : Transaction) :=
  if ca then qualified401 x.qualifyingEntity && 1960 < x.taxYearOfDeal
  else federallyTested x.qualifyingEntity

def barred (x : Transaction) := related x.party && suspect x.qualifyingEntity x.event
def firstDenial (p : Transaction) (r : Record) : Option Nat :=
  if p.substantialAndIntendedToDivert then some p.taxYearOfDeal
  else r.noticeTaxYear.map (·+1)
def firstReinstated (r : Record) : Option Nat := do
  let notice ← r.noticeTaxYear
  let filed ← r.reinstatementClaimYear
  if notice < filed && r.satisfiedNoKnowingRecurrence then some (filed+1) else none

def deniedAt (year : Nat) (q : Transaction) (r : Record) :=
  barred q && (firstDenial q r).any (· ≤ year) && !(firstReinstated r).any (· ≤ year)
def sanctioned (ca : Bool) (q : Transaction) :=
  scope ca q && deniedAt 2025 q (if ca then q.state else q.irs)
def ok401 (p : Transaction) := qualified401 p.qualifyingEntity
def allowed401 (p : Transaction) := ok401 p && !sanctioned true p
def denialRule (ca : Bool) :=
  checked (scope ca) (sanctioned ca) (fun _ => false) (fun _ => true)
    (sanctioned ca) (fun x _ => by cases sanctioned ca x <;> rfl)

def prohibitedPlan : Article "US:503" := ⟨denialRule false⟩
def qualifies : Article "CA:17631" := ⟨direct ok401 allowed401⟩
def unrelatedPlan : Article "CA:17632" := ⟨direct allowed401 (fun _ => "tax unrelated, retain exempt status")⟩
def caDenial : Article "CA:17635" := ⟨denialRule true⟩
def caScope : Article "CA:17636" := ⟨direct (fun _ => true) qualified401⟩
def caTransaction : Article "CA:17637" := ⟨direct ok401 barred⟩
def reinstatement : Article "CA:17638" := ⟨direct ok401 (fun p => firstReinstated p.state)⟩
def certificatePricing : Article "CA:17639" := ⟨direct (fun _ => true) deemedSecurity⟩
def employerNote : Article "CA:17640" :=
  ⟨direct (fun q : Bool × Approval => q.1) (fun q => employerException q.2)⟩
structure FundDisclosure where
  operatesCommonTrustFund : Bool
  annualSwornReturn : Bool
  statesSpecificIncomeAndDeductions : Bool
  identifiesEachEstateOrTrustAndAmountOfShare : Bool
def trustDeclaration : Article "CA:17677" :=
  ⟨direct FundDisclosure.operatesCommonTrustFund (fun s => s.annualSwornReturn &&
    s.statesSpecificIncomeAndDeductions && s.identifiesEachEstateOrTrustAndAmountOfShare)⟩

theorem ordinary_notice_year (q : Transaction) (r : Record)
    (notice : r.noticeTaxYear = some 2025) (normal : !q.substantialAndIntendedToDivert) :
    deniedAt 2025 q r = false := by simp_all [deniedAt,firstDenial]

theorem accepted_claim (r : Record) (n c : Nat) (notice : r.noticeTaxYear = some n)
    (filed : r.reinstatementClaimYear = some c) (before : n < c)
    (accepted : r.satisfiedNoKnowingRecurrence) :
    firstReinstated r = some (c+1) := by simp [firstReinstated,filed,notice,before,accepted]

structure Findings where
  tested : Bool
  prohibited : Bool
  fromYear : Option Nat
  reinstatedFrom : Option Nat
  denied2025 : Bool
  deriving Repr, ToJson, DecidableEq
def finding (ca : Bool) (p : Transaction) :=
  let valid := scope ca p
  let adverse := valid && barred p
  let r := if ca then p.state else p.irs
  Findings.mk valid adverse (if adverse then firstDenial p r else none)
    (if adverse then firstReinstated r else none) (sanctioned ca p)

structure Cross where
  federal : Findings
  california : Findings
  deriving Repr, ToJson, DecidableEq

def examine (q : Transaction) : Except String Cross := do
  if !q.fullCalendarYearsTransactionAndExternalExemptionReviewed || q.taxYearOfDeal > 2025 ||
      [q.irs,q.state].any (fun r => r.noticeTaxYear.any (· < q.taxYearOfDeal)) then
    throw "Confirm applicable plan, other exemption limits, price, trustees, approvals, calendar dates and any substantial diversion"
  if let .lend _ _ c e := q.event then
    if c.any (fun a => a.heldByTrust+a.independentHoldings > a.issueOutstanding ||
         a.heldRelatedObligations > a.trustAssets) ||
       e.any (fun u => u.federallyBarredAsSecurity > u.employerAssets ||
         u.approvedInWriting > u.independentTrustees) then throw "Inconsistent security or employer amounts"
  return ⟨finding false q,finding true q⟩

def acquired (holding : Nat) (interest := true) (earlier := false) : Transaction :=
  let note : Note := ⟨.directlyIssued 100,100,100000,holding,50000,2500000,600000⟩
  let a : Record := ⟨some 2023,some (if earlier then 2024 else 2025),true⟩
  ⟨.qualified401 false,.controlled 5000 0,.lend interest false (some note) none,
    2023,false,a,a,true⟩

theorem separately_tested :
    !sanctioned true (acquired 25000) ∧ sanctioned true (acquired 25001) ∧
    !sanctioned false (acquired 25001) ∧ !sanctioned true (acquired 25001 true true) :=
    by decide +kernel

end TaxLaw.TaxExempt
