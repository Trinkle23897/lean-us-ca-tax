import TaxLaw.FiduciaryRules
import TaxLaw.FederalRateYears

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open FiduciaryLaw (JointElection mergeChoice NextDistribution testPayment)
open California (Date)

def trustCalendar (x : FiduciaryLaw.CalendarFacts) : List EstimateLine :=
  [taxUnless x.isTrustForSubtitleA (x.exempt501a || x.nonexemptCharitable4947a1)
     "Taxable year must be the calendar year.",
   taxLine (x.isTrustForSubtitleA && !FiduciaryLaw.mandated x) "Exempt or §4947(a)(1) trust."]

/-- The same election establishes the identity of the taxpayer in both
    jurisdictions. Derive the eligibility and election fields of the
    interval test from Form 8855, without taking them as extra inputs. -/
structure EstateWithTrust where
  choice : JointElection
  form706Required : Bool
  death : Date
  finalDetermination : Option Date
  fullyDistributed : Option Date
  day : Date
  deriving Repr, ToJson, FromJson

def joinedWindow (x : EstateWithTrust) : Option TrustIncome.RelatedEstate := do
  let e ← mergeChoice x.choice
  if x.death.stamp > x.choice.firstReturnDueIncludingExtensions.stamp ||
      x.choice.filed8855.any (·.stamp < x.death.stamp) then none
  else
    let t : TrustIncome.RelatedEstate :=
      ⟨x.choice.ownedAtDeathByGrantorPower676Ignoring672e,e.federal,x.form706Required,
       x.death,x.finalDetermination,x.fullyDistributed,x.day⟩
    if TrustIncome.chronological t then some t else none

def endOfElectionRows (x : EstateWithTrust) : List EstimateLine :=
  let q := joinedWindow x
  let e := x.choice
  let yes := q.any (·.timelyBothOrSoleTrustee8855)
  let date := q.bind TrustIncome.statutory
  let limit := q.bind TrustIncome.cutoff
  [taxLine (q.any TrustIncome.electionLive) "Treat this portion as part of the estate." ++
      missingEstimate q.isNone "Check death, timely filing, determination and distribution dates.",
   taxLine q.isSome "Use §645 definitions.",
   taxLine (q.isSome && e.ownedAtDeathByGrantorPower676Ignoring672e) "Qualified revocable trust.",
   quarterDate (yes && date.isSome) (date.getD x.day) ++ numbers (yes && limit.isSome) (limit.getD 0) ++
      quarterDate (yes && x.fullyDistributed.isSome) (x.fullyDistributed.getD x.day),
   quarterDate (yes && !x.form706Required) (ISO.afterMonths x.death 24),
   quarterDate (yes && x.form706Required && date.isSome) (date.getD x.day) ++
      taxLine (yes && x.form706Required && date.isNone) "Final determination pending.",
   quarterDate q.isSome e.firstReturnDueIncludingExtensions ++
      taxLine yes "The timely estate election is irrevocable."]

def sameElectionRows (x : EstateWithTrust) : List EstimateLine :=
  let q := joinedWindow x
  let yes := q.any (·.timelyBothOrSoleTrustee8855)
  [taxLine q.isSome "California follows the federal §645 election." ++
     missingEstimate q.isNone "Check the election and dates.",
   taxLine yes "Federal election binds. No separate California election." ++
     taxLine (q.any TrustIncome.electionLive) "Tax as part of the estate during the election period.",
   taxLine (q.isSome && !yes && x.choice.ownedAtDeathByGrantorPower676Ignoring672e)
     "Tax separately. No state-only election."]

def newEstateFile : EstateWithTrust :=
  ⟨FiduciaryLaw.executorFree,false,⟨2024,12,11⟩,none,none,⟨2025,11,7⟩⟩

structure TrustAllocations where
  -- The special bequest, the 65-day payment and the set of independent
  -- shares concern different questions. Do not include an excluded gift
  -- in the payment pool on which the limitation is computed.
  bequest : TrustIncome.Gift
  payment : NextDistribution
  shares : FiduciaryLaw.SharesForDNI
  deriving Repr, ToJson, FromJson

def trustAllocations65 (x : TrustAllocations) : List EstimateLine :=
  let g := x.bequest
  let p := x.payment
  let window := TrustIncome.elected p.nextDay p.properPaymentOrCredit
  let moved := testPayment p
  [taxLine (TrustIncome.noDistribution g) "Exclude from both distribution tiers.",
   taxUnless (g.fixedAmountOrAsset && g.installments > 0 && g.installments ≤ 3)
     g.onlyFromIncome "Bequest of a specific sum or property.",
   taxLine g.qualifying642c "Exclude charitable amount before §§508(d), 681 and 4948(c)(4) restrictions.",
   taxLine g.previouslyIncluded "Exclude an amount credited or required and previously included.",
   baseLine (window && moved.isSome) ((moved.map (·.maximum)).getD 0) ++
     baseLine (window && moved.isSome) ((moved.map (·.federalToPrior)).getD 0) ++
     missingEstimate moved.isNone "Check 65-day period, designated amount and prior payments.",
   taxLine (moved.isSome && window && p.timelyFederalElection) "Apply the election on the last day of the preceding year.",
   taxLine (FiduciaryLaw.independentForBoth x.shares).1 "Treat separate shares separately only in determining DNI."]

def stateAllocations65 (x : TrustAllocations) : List EstimateLine :=
  let p := x.payment
  let moved := testPayment p
  let window := TrustIncome.elected p.nextDay p.properPaymentOrCredit
  let shares := (FiduciaryLaw.independentForBoth x.shares).1
  [taxLine true "Apply IRC §663 with both state modifications.",
   numbers window p.nextDay ++ missingEstimate moved.isNone "Check payment, election and federal ceiling.",
   baseLine (window && moved.isSome && p.timelyFederalElection) ((moved.map (·.californiaToPrior)).getD 0),
   taxLine (window && !p.timelyFederalElection) "Retain in payment year. No state-only election.",
   taxLine true "Follow the federal separate-share determination for DNI.",
   taxLine shares "Apply separate-share treatment. No separate state election.",
   taxLine (!shares) "State-only separate-share election unavailable."]

def designatedOn (d : Nat) : TrustAllocations :=
  ⟨⟨true,false,3,false,false⟩,{FiduciaryLaw.regulatoryElection with nextDay:=d},⟨2,true,true⟩⟩

theorem both_share_the_limit (x : TrustAllocations) (v : FiduciaryLaw.Choice65)
    (h : testPayment x.payment = some v) :
    v.federalToPrior ≤ v.maximum ∧ v.federalToPrior = v.californiaToPrior ∧
    v.californiaToPrior + v.remainsNextYear = x.payment.nextPaid := by
  obtain ⟨_,_,a,_,_,b,c,_⟩ := (FiduciaryLaw.limit_for_both_years ..).mp h
  exact ⟨a,b,c⟩

theorem payment_window_edge :
    ((testPayment (designatedOn 65).payment).map (·.californiaToPrior)) = some 400 ∧
    testPayment (designatedOn 66).payment = none := by decide

def californiaTrustS (q : Nat × Nat) : List EstimateLine :=
  let v := FiduciaryLaw.sectionS q
  [baseLine true v.1,baseLine true v.2.1]

def californiaTrustCredit (x : FiduciaryLaw.ExemptionFacts) : List EstimateLine :=
  let v := FiduciaryLaw.reductionsOnBoth x
  let eligible := v.isSome && !x.finalDistribution
  let trust := match x.entity with | .trust .. => true | _ => false
  let disabled : Bool := match x.entity with | .trust _ true => true | _ => false
  let used := (v.map (·.stateAllowed)).getD 0
  [baseLine (eligible && x.entity == .estate) used ++
    missingEstimate v.isNone "Reconcile tax and amounts excluded from the credit base.",
   [clause (eligible && trust) disabled (.dollars used)],
   baseLine (eligible && disabled) (FiduciaryLaw.creditForAGI 0),
   baseLine (eligible && disabled) used,
   taxLine (eligible && disabled) "Disability provision applies starting in 2004.",
   taxLine (v.isSome && TrustIncome.separate x.entity) "Replaces the personal exemption credit." ++
     baseLine (v.isSome && x.finalDistribution) 0]

def dissolutionRows (x : FiduciaryLaw.TrustSupport) : List EstimateLine :=
  let ca := FiduciaryLaw.underFormer682 true x
  let cut := !Alimony.old x.instrument true x.day
  [baseLine (ca.any (·.priorVersionGoverns)) ((ca.map (·.recipientAsBeneficiary)).getD 0) ++
    missingEstimate ca.isNone "Confirm separation instrument, dates and eligible stream.",
   taxLine (ca.isSome && cut) "Outside the state former §682 treatment."]

inductive TrustResidents where
  | estate (decedentHere : Bool) (sourcedHere sourcedElsewhere : Nat)
  | equalInterests (facts : FiduciaryLaw.Fiduciaries)
  | establishedWeights (situs : TrustIncome.Situs)
  deriving Repr, ToJson, FromJson

def trustPortion (x : TrustResidents) : Option Nat :=
  match x with
  | .estate here a b => some (a + if here then b else 0)
  | .equalInterests s => (FiduciaryLaw.fromCounts s).map (·.totalHere)
  | .establishedWeights s => (FiduciaryLaw.statePart s).map (·.totalHere)

def stateTrustResidents (x : TrustResidents) : List EstimateLine :=
  let v := trustPortion x
  let seats := match x with | .equalInterests s => s.seats | _ => []
  let administeredHere := seats.filter fun s => match s with | .corporate here => here | _ => false
  [baseLine v.isSome (v.getD 0) ++ missingEstimate v.isNone "Verify source, fiduciary residences and noncontingent interests.",
   numbers (v.isSome && !seats.isEmpty) administeredHere.length]

def contingentTrustRows (x : FiduciaryLaw.Accrued) : List EstimateLine :=
  let v := FiduciaryLaw.assessArrear x
  let ratable := v.any (·.precludes665through668)
  let money := (v.map (·.amount)).getD 0
  let years := (v.map (·.years)).getD 0
  [baseLine (v.isSome && !ratable) money,
   baseLine ratable money,
   taxLine v.isSome "Recognize receipt or constructive receipt. Accumulation in principal preserves the character as income.",
   numbers ratable years ++ [clause ratable False (.fractionalDollars money years)] ++
     taxLine ratable "Sum the additional tax after recomputing each designated year.",
   taxUnless (x.residentDuringAccumulation && x.leftAndReturnedWithinStatutoryMonths)
     x.contraryResidenceEstablished "Presume residence at distribution.",
   taxLine true "FTB prescribes implementing regulations."]

end TaxLaw.IncomeDeductionsLaw
