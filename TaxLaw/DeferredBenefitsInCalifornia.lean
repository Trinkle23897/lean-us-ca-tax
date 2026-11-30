import TaxLaw.FederalRateYears
import TaxLaw.EducationRollover
import TaxLaw.StateCatchUpAmendment
import TaxLaw.LegacyPlanBasis
import TaxLaw.RateOnDeferredPay

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open RetirementLaw (Portage SecureAct AtLimit Unreturned BeneficiaryReturn BrokenPlan)

structure RetirementPeriod where
  year : Nat
  partIorIII : Bool
  otherStateProvision : Bool
  eligibleElectiveDeferral : Nat
  maximumUnderJan2010Law : Nat
  conformsBothUndistributed : Bool
  rollover529 : Option (Pension.School × Nat)
  deriving Repr,ToJson,FromJson

def deferralAllowed (p : RetirementPeriod) :=
  if p.year<2025 then min p.eligibleElectiveDeferral p.maximumUnderJan2010Law
  else p.eligibleElectiveDeferral

def deferredBasisState (p : RetirementPeriod) :=
  if p.year≥2002 then p.eligibleElectiveDeferral-deferralAllowed p else 0

theorem after2002_deferral_or_basis (p : RetirementPeriod) (since : 2002 ≤ p.year) :
    deferralAllowed p + deferredBasisState p = p.eligibleElectiveDeferral ∧
    (p.year≥2025 → deferredBasisState p = 0) := by
  simp only [deferredBasisState,deferralAllowed,ite_eq_left since]
  split <;> omega

def retirementAdjustments (p : RetirementPeriod) : List EstimateLine :=
  let a := !p.otherStateProvision
  let cost := deferredBasisState p
  let s := p.rollover529.bind fun r => if p.year==r.1.paid.year then ExclusionLaw.converted true r else none
  [taxUnless true (!a) "Apply subchapter D",taxLine (a && p.partIorIII) "Current federal application without specified-date limit",
   baseLine (a && p.year<2025) (deferralAllowed p),baseLine (a && p.year≥2002) cost,
   taxLine (a && cost>0) "Recover additional basis under section 17085",
   taxLine (a && p.year≥2002 && p.conformsBothUndistributed) "Defer income until distributed",
   taxLine s.isSome "No direct tuition-to-Roth exclusion under 408A(e)(1)(C)" ++
     missingEstimate (s.isNone && p.rollover529.isSome) "Check annual room, holder, basis and 529 dates",
   baseLine s.isSome ((s.map (·.ordinaryEarnings)).getD 0),baseLine s.isSome 0]

def portability641 (q : Portage) : List EstimateLine :=
  let a := RetirementLaw.effectiveRule false q
  let named := fun (n : Nat) => taxLine (a==some true && q.target==.internalRevenue n) "Amendments adopted"
  [quarterDate (a==some true) q.eventDay,named 72,named 219,named 401,named 402,named 403,named 408,named 415,named 457,
   taxLine (a==some true && (q.target==.reform1122h 3 || q.target==.reform1122h 5)) "Adopt transition changes"]

def portability647 (q : Portage) : List EstimateLine :=
  let a := RetirementLaw.effectiveRule true q
  let named := fun (n : Nat) => taxLine (a==some true && q.target==.internalRevenue n) "Amendments adopted"
  [quarterDate (a==some true) q.eventDay,named 403,named 457]

structure CatchupChange where
  text : SecureAct
  plan : AtLimit
  indexIRA : RetirementLaw.IndexIRA
  formerlyTaxableContributions : List (Option Nat)
  deriving Repr,ToJson,FromJson

def californiaIRAChanges (q : CatchupChange) : List EstimateLine :=
  let s := RetirementLaw.enactChange q.text
  let n := RetirementLaw.indexIRA q.indexIRA
  let year := q.indexIRA.year
  let amount := RetirementLaw.extra25 q.plan
  let report := RetirementLaw.estimate109 q.formerlyTaxableContributions
  let ok := s != .other
  [taxLine ok "Apply named Division T amendments",
   baseLine (s==.iraIndex108 && n.isSome) (n.getD 0),
   baseLine (s==.higher109 && year==2025) amount,
   baseLine (s==.simple117 && year==2025 && RetirementLaw.usesSimple q.plan.plan) amount,
   taxLine ok "Section 41 legislative findings", taxLine ok "Reduce basis mismatches",
   numbers true report.taxpayerCount ++ baseLine true report.dollarValue,
   quarterDate true report.reportBy ++ numbers true report.missingObservations]

def stateCatchup (age : Nat) : CatchupChange :=
  ⟨⟨.ten,109,.catch414v2,false⟩,RetirementLaw.ageCap age,⟨2025,age,(4,10),(0,1)⟩,
    [some 450,none,some 0,some 220]⟩

def stateAndFederalTrust (q : Unreturned × BeneficiaryReturn) :=
  let b := RetirementLaw.extraBalance .trust q.1
  if q.1.federallyIncludible == q.2.plans.us.boxes.taxableWithoutNUA &&
       b.any (fun x => x.included == q.2.plans.state.boxes.taxableWithoutNUA) then
    (RetirementLaw.wageAndPension q.2).toOption else none

def trustPaymentLines (q : Unreturned × BeneficiaryReturn) : List EstimateLine :=
  let r := stateAndFederalTrust q
  let ok := r.isSome
  let m := q.2.plans
  let same := RetirementLaw.sameAveraging (m.us.election,m.state.election)
  let ordinary := (r.map fun t => t.assessed.2.parts.ordinaryBeforeEstate).getD 0
  let election := m.state.election
  let capital := election==.capitalOnly || election==.both
  [taxLine ok "Modified state treatment under section 402" ++
     missingEstimate (!ok) "Review legacy basis, eligibility, averaging methods and annual return",
   taxLine ok "Apply federal years and transitional rules",
   baseLine true (RetirementLaw.originalCost .trust q.1),
   baseLine ok ((r.map fun x => x.assessed.2.separateTax).getD 0) ++
     taxLine ok "Beneficiary annual federal and California net taxes" ++
     [clause ok False (.signedDollars ((r.map fun x => x.owner.federal.line.netTax).getD 0)),
      clause ok False (.signedDollars ((r.map fun x => x.owner.california.netTax).getD 0))],
   taxLine ok "Apply modified 1122(h) rules",baseLine (ok && capital) ordinary,
   [clause (ok && capital) False (.rate 55 1000)] ++
     baseLine (ok && capital) ((r.map fun t => t.assessed.2.capitalTax).getD 0),
   taxLine (ok && RetirementLaw.averaging election) "Apply state averaging under 17041",
   taxLine same "Averaging methods match" ++ taxLine (!same) "Mismatch barred",
   taxLine ok "Apply amended 1124(a)",taxLine ok "Apply added 1124(c)"]

structure IncomeOnOldIRA where
  taxYear : Nat
  conforming1975Plan : Bool
  conformingSEP : Bool
  conformingSince1982 : Bool
  earningsOf1975 : Nat
  nondeductibleSEPEarnings : Nat
  earningsOf1982OrLater : Nat
  notDistributed : Bool
  lots : Unreturned
  reportRequired408iOrL : Bool
  deriving Repr,ToJson,FromJson

def basisFromIRA (q : IncomeOnOldIRA) : List EstimateLine :=
  let a := q.notDistributed
  let c := RetirementLaw.extraBalance .ira q.lots
  [taxLine true "Modified section 408",taxLine a "Postpone qualifying income until distribution",
   baseLine (a && q.taxYear≥1977 && q.conforming1975Plan) q.earningsOf1975,
   baseLine (a && q.conformingSEP) q.nondeductibleSEPEarnings,
   baseLine (a && q.taxYear≥1982 && q.conformingSince1982) q.earningsOf1982OrLater,
   baseLine c.isSome ((c.map (·.included)).getD 0),
   baseLine true (RetirementLaw.originalCost .ira q.lots),
   baseLine c.isSome ((c.map (·.used)).getD 0) ++ baseLine c.isSome ((c.map (·.balance)).getD 0),
   taxLine q.reportRequired408iOrL "Copy to FTB at federal time and in same manner"]

def lower409 (q : Nat × RetirementLaw.AdditionalClause × BrokenPlan) : List EstimateLine :=
  let named := RetirementLaw.substitution (q.1,q.2.1)
  let rate := fun (s : RetirementLaw.AdditionalClause) =>
    [clause (named.isSome && q.2.1==s) False (.rate (named.getD 0) 100)]
  let r := RetirementLaw.amount409 true q.2.2
  [baseLine (q.1==2025 && r.isSome) (r.getD (0,0)).2 ++
     taxLine (q.2.1==.premiumInterest) "Premium interest outside percentage substitution",
   rate .failure,rate .property]

def inheritedChoice (e : RetirementLaw.PensionMethod) :=
  (RetirementLaw.inheritedBasis e,RetirementLaw.inheritChoice e)

def inheritedTaxSum (e : RetirementLaw.PensionMethod) :=
  (stateAndFederalTrust (inheritedChoice e)).map fun s =>
    s.owner.federal.line.netTax + s.owner.california.netTax

set_option maxRecDepth 100000 in
theorem beneficiary_combined_minimum (e : RetirementLaw.PensionMethod) :
    inheritedTaxSum .averageOnly = some 30935 ∧
    (inheritedTaxSum e).any (· ≥ 30935) := by
  constructor
  · decide +kernel
  · cases e <;> decide +kernel

theorem simplified_plan_catchup :
    RetirementLaw.extra25 (stateCatchup 59).plan = 3850 ∧
    RetirementLaw.extra25 (stateCatchup 60).plan = 5250 ∧
    RetirementLaw.extra25 (stateCatchup 63).plan = 5250 ∧
    RetirementLaw.extra25 (stateCatchup 64).plan = 3850 := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
