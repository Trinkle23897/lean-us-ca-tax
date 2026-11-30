import TaxLaw.MarketEntries
import TaxLaw.TribalCode

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure TribePurpose where
  stateUse : Tribal.Inquiry
  interest : Option Tribal.Holding
  deriving Repr, ToJson, FromJson

structure FishingTribe where
  equityWithSpousesBps : Nat
  relatedGross : Nat
  engagedQualified : Bool
  deriving Repr, ToJson, FromJson

structure CatchPool where
  grossReceipts : Nat
  income : Nat
  linkedIncome : Nat
  wages : Nat
  linkedWages : Nat
  ownersByTribe : List FishingTribe
  rightsAsOf19880317 : Bool
  relatedActivity : Bool
  substantiallyMemberHarvest : Bool
  member : Bool
  entityOrDistribution : Bool
  receivingDistribution : Bool
  processingOrTransport : Bool
  managementQualified : Bool
  regulatoryException : Bool
  paysByMemberOrQualifiedEntity : Bool
  deMinimisOtherIncome : Bool
  deMinimisOtherWages : Bool
  deriving Repr, ToJson, FromJson

def portfolioTaxes (x : Personal.Output) : Int × Int :=
  (x.federal.line.netTax,x.california.netTax)
def fishingRight (x : CatchPool) :=
  x.rightsAsOf19880317 && x.relatedActivity && x.substantiallyMemberHarvest
def allTribeEquity (x : CatchPool) :=
  x.ownersByTribe.all (·.engagedQualified) &&
    (x.ownersByTribe.map (·.equityWithSpousesBps)).sum == 10000
def majorTribeReceipts (x : CatchPool) :=
  ((x.ownersByTribe.filter (fun t => t.engagedQualified && t.equityWithSpousesBps ≥ 1000)).map (·.relatedGross)).sum
def qualifiedCatch (x : CatchPool) :=
  fishingRight x && allTribeEquity x && x.managementQualified &&
    (x.ownersByTribe.map (·.relatedGross)).sum ≤ x.grossReceipts &&
    (!x.processingOrTransport || x.regulatoryException || 10*majorTribeReceipts x ≥ 9*x.grossReceipts)
def catchExemptions (x : CatchPool) : Nat × Nat :=
  let income := if fishingRight x && (if x.entityOrDistribution then
    qualifiedCatch x && (!x.receivingDistribution || x.member) else x.member && !x.receivingDistribution)
    then if x.entityOrDistribution && x.deMinimisOtherIncome then x.income else min x.linkedIncome x.income else 0
  let wages := if fishingRight x && x.member && x.paysByMemberOrQualifiedEntity then
    if x.deMinimisOtherWages then x.wages else min x.linkedWages x.wages else 0
  (income,wages)

def tribalAccount (x : TribePurpose) : Option (Tribal.Record × Int × Int) := do
  let b ← x.interest
  guard (x.stateUse.purpose == .bond103 && x.stateUse.issuer == b.bond.government)
  let y ← (Tribal.file b).toOption
  return (y.bond,portfolioTaxes y.owner)
def tribalEarned : TribePurpose :=
  let f := Tribal.ted false false
  ⟨⟨f.bond.government,.bond103,true,.noncustomary⟩,some f⟩
def tribalFishery (bps : Nat) : CatchPool :=
  ⟨10000,4200,4100,2100,1800,[⟨bps,8900,true⟩,⟨10000-bps,100,true⟩],
    true,true,true,true,true,true,true,true,false,true,true,false⟩
inductive TribalAccountResult where
  | specified (state : Tribal.Action) (year : Option (Tribal.Record × Int × Int))
  | exemptions (qualified : Bool) (amount : Nat × Nat)
  deriving Repr,DecidableEq,ToJson

def tribalHoldingValue (x : TribePurpose) : TribalAccountResult :=
  .specified (Tribal.inquiry x.stateUse) (tribalAccount x)

def tribalFishingValue (x : CatchPool) : TribalAccountResult :=
  .exemptions (qualifiedCatch x) (catchExemptions x)

theorem fisheries_equity_cutoff :
    catchExemptions (tribalFishery 999) = (0,1800) ∧
    catchExemptions (tribalFishery 1000) = (4200,1800) := by decide +kernel
def tribalHoldingRows (x : TribePurpose) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let q := x.stateUse
  let s := Tribal.inquiry q
  let equiv := s == .treatAsStateForThisPurpose
  let applies (t : Tribal.Reference) := ok (equiv && t == q.purpose)
  let f := (x.interest.getD (Tribal.ted false false)).bond
  let bonds := x.interest.isSome && s == .applySpecialBondRules && q.issuer == f.government
  let result := (tribalAccount x).map Prod.fst
  let factory := bonds && f.factory.isSome
  let u := f.factory.getD Tribal.facility
  let part (i : Nat) := ok (factory && (Tribal.parts f.government f.obligation u).contains (i,some true))
  let small := bonds && Tribal.treatedSmall f
  let award := if bonds then f.development else none
  let develop := bonds && Tribal.route f == .development
  let issued := Tribal.original f.obligation
  let tests := if small then f.priorTests.map (Tribal.employment issued) else []

  List.flatten
    [[[ok equiv],
      [ok (equiv && [Tribal.Reference.contribution170,.estate2055,.estate2106a2,.gift2522].contains q.purpose)],
      [applies .contribution170],
      [ok (equiv && (q.purpose == .estate2055 || q.purpose == .estate2106a2))],
      [applies .gift2522],
      [ok (equiv && Tribal.excise q.purpose)],
      [applies .chapter31],
      [applies .chapter32],
      [applies .chapter33B],
      [applies .chapter36D],
      [applies .taxes164],
      [ok bonds, val result.isSome ((result.map (·.exemptUS)).getD 0)],
      [applies .university511a2B],
      [ok (equiv && [Tribal.Reference.health105e,.annuity403b1Aii,.discount454b2].contains q.purpose)],
      [applies .health105e],
      [applies .annuity403b1Aii],
      [applies .discount454b2],
      [ok (equiv && (q.purpose == .chapter41 || q.purpose == .chapter42A))],
      [applies .chapter41],
      [applies .chapter42A],
      [ok (equiv && Tribal.excise q.purpose)],
      [ok (bonds && Tribal.publicUse f)],
      [ok (bonds && !develop && Alt.isPrivate f.obligation.uses)]],
     List.replicate 5 [ok small],
     [[part 28],
      [part 29],
      [part 30],
      [val factory (Tribal.landed u)],
      [val factory (Tribal.landed u)],
      [part 33],
      [part 34],
      [part 35],
      [val factory (Tribal.landed u)],
      [ok (small && Tribal.treatedPrivate f)],
      [ok (tests.contains Tribal.EndResult.meets)],
      [ok (tests.contains Tribal.EndResult.ceasesAfterDecember31)],
      [ok (tests.contains Tribal.EndResult.cured)],
      [countIf small (Tribal.first issued)],
      [ok factory],
      [val factory (Tribal.landed u)],
      [ok factory],
      [val factory (Tribal.net f.obligation.uses.proceeds u)],
      [ok (match q.issuer with | .subdivision a d => a == some true && d == some true | _ => false)],
      [ok (Tribal.essential q.task)],
      [ok (award.any (fun a => Tribal.available a.amountAuthority))],
      [val award.isSome 2000000000]],
     List.replicate 5 [ok develop],
     [[ok (award.isSome && Alt.exempt103 (Tribal.hypothetical f.obligation f.applicable147))],
      [ok (award.any (·.validIssuanceAndDesignationByGovernment))],
      [ok (award.any Tribal.barred)],
      [ok (award.any (fun a => a.anyProceedsForBuildingHousingGamingIIorIII || a.anyProceedsForOtherGamingProperty))],
      [ok (award.any (·.anyFacilityOutside168j6Reservation))],
      [ok (award.any (fun a => Tribal.available a.amountAuthority))]]]

def tribalFishingRows (x : CatchPool) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let q := qualifiedCatch x
  let p := catchExemptions x

  [[val true p.1],
   [val x.member p.1],
   [val (x.entityOrDistribution && q) p.1],
   [ok (fishingRight x)],
   [val true p.2],
   [ok (fishingRight x)],
   [ok (fishingRight x)],
   [ok x.rightsAsOf19880317],
   [ok q],
   [ok (fishingRight x)],
   [ok (allTribeEquity x)],
   [val x.processingOrTransport (majorTribeReceipts x)],
   [ok x.managementQualified],
   [val x.processingOrTransport (majorTribeReceipts x)],
   [ok (x.ownersByTribe.any (·.engagedQualified))],
   [val (q && x.member && x.receivingDistribution) p.1],
   [ok (x.deMinimisOtherIncome || x.deMinimisOtherWages)],
   [val (q && x.entityOrDistribution && x.deMinimisOtherIncome) p.1],
   [val x.deMinimisOtherWages p.2],
   [ok (x.deMinimisOtherIncome || x.deMinimisOtherWages)]]

inductive TribalGovernmentsQuestion where
  | tribalHolding (facts : TribePurpose)
  | tribalFishing (facts : CatchPool)
  deriving Repr, ToJson, FromJson

def tribalGovernmentsPlan : TribalGovernmentsQuestion → Plan TradeEffect
  | .tribalHolding x => ⟨"US:7871",tribalHoldingRows x⟩
  | .tribalFishing x => ⟨"US:7873",tribalFishingRows x⟩

abbrev tribalGovernmentsRule := readPlan tribalGovernmentsPlan
theorem tribalGovernments_cases (k : String) (x : TribalGovernmentsQuestion) (v : Judgments TradeEffect) :
    resolve (tribalGovernmentsRule k) x = some v ↔ permits (tribalGovernmentsRule k) x v :=
  prescribed_effect _ _ _

def tribalGovernmentsAnswer (x : TribalGovernmentsQuestion) :=
  some (match x with
    | .tribalHolding q => tribalHoldingValue q
    | .tribalFishing q => tribalFishingValue q)

def tribalGovernmentsCalcRule (k : String) (x : TribalGovernmentsQuestion) : Option (Resolution TribalAccountResult) := do
  let ok : Bool := match x with
    | .tribalHolding _ => k == "US:7871"
    | .tribalFishing _ => k == "US:7873"
  guard ok
  let r ← tribalGovernmentsAnswer x
  return .onlyWhen true r r

theorem tribalGovernmentsCalc_exact (k : String) (x : TribalGovernmentsQuestion) (r : TribalAccountResult) :
    resolve (tribalGovernmentsCalcRule k) x = some r ↔ permits (tribalGovernmentsCalcRule k) x r :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
