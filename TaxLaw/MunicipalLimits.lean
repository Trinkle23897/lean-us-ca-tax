import TaxLaw.MortgageRecapture

namespace TaxLaw.Issue
open Lean SourceReading
open Alt (Purpose)

/-- Dollars. Ordinary state (not a possession). Issuer cap
    determined under applicable allocation method; carry net of
    expiration and restriction to the elected purpose. -/
def ceiling (population : Nat) := max (130*population) 388780000

structure Volume where
  population : Nat
  allocatedThisYear : Nat
  usedOrReducedThisYear : Nat
  eligibleCarry : Nat
  amount146 : Nat
  meetsGeographicLimit : Bool
  deriving Repr, ToJson, FromJson

def available (v : Volume) := v.allocatedThisYear-v.usedOrReducedThisYear+v.eligibleCarry

def countsFourths (p : Purpose) (category : Nat) (owned146 : Bool) : Nat :=
  match p with
  | .veteranMortgage | .charity501c3 => 0
  | .exemptFacility _ =>
    if [1,2,12,13,14,15].contains category || (owned146 && [6,11,16].contains category) then 0
    else if [11,16,17].contains category then 1 else 4
  | _ => 4

def cap (v : Volume) (fourths : Nat) := fourths == 0 ||
    (v.meetsGeographicLimit && v.allocatedThisYear ≤ ceiling v.population &&
     v.usedOrReducedThisYear ≤ v.allocatedThisYear && fourths*v.amount146 ≤ 4*available v)

def volumeRule : Article "US:146" := ⟨direct (fun _ => true)
  (fun i : Volume × Purpose × Nat × Bool => cap i.1 (countsFourths i.2.1 i.2.2.1 i.2.2.2))⟩

theorem government_carbon (b : Nat) : countsFourths (.exemptFacility b) 17 true = 1 ∧
    countsFourths (.exemptFacility b) 16 true = 0 := by simp [countsFourths]

structure Term where
  months : Nat
  weight : Nat
  deriving Repr, ToJson, FromJson

def weighted (a : List Term) := (a.map (fun t => t.months*t.weight)).sum
def weights (a : List Term) := (a.map Term.weight).sum

def maturity (bonds assets : List Term) :=
  weights assets > 0 && weights bonds > 0 &&
    5*weighted bonds*weights assets ≤ 6*weighted assets*weights bonds

structure Building where
  financedExisting : Nat
  qualifyingRehabInTime : Nat
  otherStructure : Bool
  deriving Repr, ToJson, FromJson

def rehabilitated (b : Building) :=
  decide ((if b.otherStructure then 100 else 15)*b.financedExisting ≤ 100*b.qualifyingRehabInTime)

structure General where
  substantialUserOrRelated : Bool
  issuePriceTerms : List Term
  nonLandAssetTerms : List Term
  maturityException : Bool
  financedLand : Nat
  landLifeWeight : Nat
  countedAcquisitionLand : Nat
  nonexceptedFarmland : Bool
  existingPersonalPropertyNotExcepted : Bool
  existingBuildings : List Building
  otherProhibitedFacilities : Bool
  healthClub : Bool
  issuerAndHostPublicApproval : Bool
  costsFinanced : Nat
  deriving Repr, ToJson, FromJson

def ages (g : General) (net : Nat) := if 4*g.financedLand < net then g.nonLandAssetTerms
  else ⟨360,g.landLifeWeight⟩ :: g.nonLandAssetTerms

def shared (g : General) (p : Purpose) (category proceeds net : Nat) :=
  let charity := p == .charity501c3
  let loan := p == .mortgage || p == .veteranMortgage
  let waived := loan || p == .studentLoan
  let costBP := if loan && proceeds ≤ 20000000 then 350 else 200
  (waived || g.maturityException || maturity g.issuePriceTerms (ages g net)) &&
    (waived || charity ||
      (!g.substantialUserOrRelated && (category == 13 ||
        (4*g.countedAcquisitionLand < net && !g.nonexceptedFarmland)) &&
       !g.existingPersonalPropertyNotExcepted && g.existingBuildings.all rehabilitated)) &&
    !g.otherProhibitedFacilities && (charity || !g.healthClub) && g.issuerAndHostPublicApproval &&
      10000*g.costsFinanced ≤ costBP*proceeds

def requirements : Article "US:147" := ⟨direct (fun _ => true)
  (fun i : General × Purpose × Nat × Nat × Nat => shared i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2)⟩

theorem approval (x : General) (p : Purpose) (c gross net : Nat)
    (missing : x.issuerAndHostPublicApproval = false) : shared x p c gross net = false := by
  simp [shared,missing]

structure Arbitrage where
  reserveFund : Nat
  higherReserveApproved : Bool
  /-- After temporary period, reserve, replacement, present value
      and other special rules. Include intentional later use. -/
  usedOrExpectedHigherYieldNotExcepted : Nat
  paymentCompliantOrExcepted : Bool
  deriving Repr, ToJson, FromJson

def arbitrage (x : Arbitrage) (gross : Nat) (veteran : Bool) :=
  (!x.higherReserveApproved && 10*x.reserveFund > gross) ||
  20*x.usedOrExpectedHigherYieldNotExcepted > gross || x.usedOrExpectedHigherYieldNotExcepted > 100000 ||
  (!veteran && !x.paymentCompliantOrExcepted)

def arbitrageBonds : Article "US:148" := ⟨direct (fun _ => true)
  (fun i : Arbitrage × Nat × Bool => arbitrage i.1 i.2.1 i.2.2)⟩

theorem excess_yield (x : Arbitrage) (gross : Nat) (v : Bool)
    (high : x.usedOrExpectedHigherYieldNotExcepted > 100000) : arbitrage x gross v = true := by
  simp [arbitrage,high]

structure Compliance where
  publicType : Bool
  maturesAfterYear : Bool
  registeredForm : Bool
  federalGuaranteeNotExcepted : Bool
  daysUntilRefundedRedemption : Option Nat
  reportingMetAfterRelief : Bool
  disallowedPooledOrHedge : Bool
  deriving Repr, ToJson, FromJson

def general149 (x : Compliance) :=
  (!x.publicType || !x.maturesAfterYear || x.registeredForm) &&
    !x.federalGuaranteeNotExcepted && !x.daysUntilRefundedRedemption.any (· > 90) &&
    x.reportingMetAfterRelief && !x.disallowedPooledOrHedge

def disqualifications : Article "US:149" := ⟨direct (fun _ => true) general149⟩

theorem too_early (c : Compliance) (k : Nat) (n : k > 90) :
    general149 {c with daysUntilRefundedRedemption := some k} = false := by
  simp [general149,n]

inductive Change where
  | mortgage (atLeastOneYearContinuously hardshipRelieved : Bool)
  | residentialProject (fails142dFromYearStart : Bool)
  | formerCharity (businessUseContinuedCharityOwnership : Bool) (gross fairRental : Nat)
  | useOrOwnership (exemptionUseOrOwnershipLost : Bool)
  | smallIssue (noLongerQualifies : Bool)

/-- Restrict facts and amounts to required exempt use, affected
    portion and accrual period. Noninterest payments capped. -/
def changed (paid financingInterest : Nat) (x : Change) : Nat × Option Nat :=
  let cap := min paid financingInterest
  match x with
  | .mortgage true false | .residentialProject true | .useOrOwnership true | .smallIssue true =>
    (cap, none)
  | .formerCharity true gross fair => (cap, some (max gross fair))
  | _ => (0,none)

def differentUse : Article "US:150" := ⟨direct (fun _ => true)
  (fun i : Nat × Nat × Change => changed i.1 i.2.1 i.2.2)⟩

theorem hardship (paid cost : Nat) :
    changed paid cost (.mortgage true true) = (0,none) := rfl

end TaxLaw.Issue
