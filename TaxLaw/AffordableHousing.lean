import TaxLaw.ConversionRules
import TaxLaw.CompanyChecks

namespace TaxLaw.Disposition
open SourceReading Lean

inductive Purchaser where
  | tenantGroup | tenantRepresentative | nonprofit | forProfit | publicAgency | unlisted
  deriving ToJson, FromJson, Repr, DecidableEq

inductive ProjectRoute where
  | development | assistedCondominiums | residents | residentCondominiums
  deriving ToJson, FromJson, Repr, DecidableEq

structure Parcel where
  purchased : Date
  price : Nat
  caResidential : Bool
  personalHome : Bool
  deriving Repr, ToJson, FromJson

structure Project where
  route : ProjectRoute
  sold : Date
  received : Nat
  gain : Nat
  recordedFederalAssistanceMultifamily : Bool
  purchaser : Purchaser
  verifiedBuyerDefinition : Bool
  affordabilityRecordedAtSaleBindingOnSuccessors : Bool
  yearsOfAffordability : Nat
  remainingAssistanceYears : Nat
  condominiumConversion783 : Bool
  totalUnitsOrEligibleResidents : Nat
  numberSoldOrBuying : Nat
  lawfulExistingLowerOrVeryLowIncome : Bool
  qualifies17058 : Bool
  qualifies23610dot5 : Bool
  buys : List Parcel
  verifiedTracingAndFinalPlan : Bool
  noticeToFTB : Option Date
  deriving Repr, ToJson, FromJson

def majority (p : Project) :=
  p.numberSoldOrBuying ≤ p.totalUnitsOrEligibleResidents &&
    p.totalUnitsOrEligibleResidents < 2*p.numberSoldOrBuying

def mandatoryYears (p : Project) := max 30 p.remainingAssistanceYears
def assistedBuyer (p : Project) := p.recordedFederalAssistanceMultifamily &&
  p.purchaser != .unlisted && p.verifiedBuyerDefinition && p.affordabilityRecordedAtSaleBindingOnSuccessors
def residentGroup (company : Bool) (p : Project) := p.lawfulExistingLowerOrVeryLowIncome &&
  (if company then p.qualifies23610dot5 else p.qualifies17058)

-- Subdivision (a) expressly says whichever is greater. (b) says
-- "either" without those final words. Reserve the intermediate case.
def sellerPath (company : Bool) (p : Project) : Option Bool :=
  let condo := p.condominiumConversion783 && majority p
  match p.route with
  | .development => some (assistedBuyer p && p.yearsOfAffordability ≥ mandatoryYears p)
  | .assistedCondominiums =>
    if !condo || !assistedBuyer p then some false
    else if p.yearsOfAffordability ≥ mandatoryYears p then some true
    else if p.yearsOfAffordability < min 30 p.remainingAssistanceYears then some false
    else none
  | .residents => some (majority p && residentGroup company p)
  | .residentCondominiums => some (condo && residentGroup company p)

def projectCosts (p : Project) := p.buys.map fun q =>
  if q.caResidential && !q.personalHome && p.sold.stamp ≤ q.purchased.stamp &&
      q.purchased.stamp ≤ (ISO.afterMonths p.sold 24).stamp then q.price else 0

def projectDelay (x : Project) (pass : Bool) :=
  if pass && x.received ≤ (projectCosts x).sum then x.gain else 0

theorem all_proceeds (x : Project) (pass : Bool) (gain : x.gain > 0) :
    projectDelay x pass = x.gain ↔ pass = true ∧ x.received ≤ (projectCosts x).sum := by
  unfold projectDelay; simp; grind

theorem longer_commitment (p : Project) (company : Bool) (route : p.route = .development) :
    sellerPath company p = some true ↔ assistedBuyer p ∧ p.yearsOfAffordability ≥ 30 ∧
      p.yearsOfAffordability ≥ p.remainingAssistanceYears := by
  simp [sellerPath,route,mandatoryYears]; grind

structure HousingEffects where
  recognizedCA : Nat
  deferredCA : Nat
  qualifyingPrices : List Nat
  denominator : Nat
  basisReductionNumerators : List Nat
  discloseSaleYear : Bool
  minimumAssessmentEnd : Option Date
  residentCertificationDuties : Bool
  deriving DecidableEq, ToJson, Repr

def housingEffects (company : Bool) (p : Project) : Option HousingEffects := do
  let pass ← sellerPath company p
  guard (p.verifiedTracingAndFinalPlan && p.gain ≤ p.received && p.sold.valid &&
    (ISO.afterMonths p.sold 24).valid && p.buys.all (·.purchased.valid) &&
    !p.noticeToFTB.any (fun d => !d.valid || d.stamp < p.sold.stamp || !(ISO.afterMonths d 48).valid))
  let qs := projectCosts p
  let delay := projectDelay p pass
  let disclose := pass && p.gain > 0
  let minimumEnd := if disclose then p.noticeToFTB.map (fun d => ISO.afterMonths d 48) else none
  return ⟨p.gain-delay,delay,qs,max 1 qs.sum,qs.map (·*delay),disclose,minimumEnd,
    pass && (p.route == .residents || p.route == .residentCondominiums)⟩

inductive HousingParty where | group | seller | department
inductive Documentation where
  | supplyEvidence | forwardCopy | keepCopy | obtainCopy
  | certify | issueCopy | annuallyListNamesAndIdentifiersToFTB

def certificates : HousingParty → List Documentation
  | .department => [.certify,.issueCopy,.annuallyListNamesAndIdentifiersToFTB]
  | .group => [.supplyEvidence,.forwardCopy,.keepCopy]
  | .seller => [.obtainCopy,.keepCopy]

inductive HousingQuestion where
  | sale (p : Project)
  | duty (residentGroupBuying : Bool) (role : HousingParty)
inductive HousingAnswer where
  | transaction (r : Option HousingEffects)
  | documents (duties : List Documentation)

def assisted (company : Bool) := direct (fun _ : HousingQuestion => true)
  (fun q => match q with
    | .sale x => HousingAnswer.transaction (housingEffects company x)
    | .duty residents who => .documents (if residents then certificates who else []))

def affordable : Article "CA:18041.5" := ⟨assisted false⟩
def assistedCompany : Article "CA:24955" := ⟨assisted true⟩

structure HousingCompany where
  company : Corp.Corporation2025
  project : Project
  allCAUSGainUnadjustedEqualBasisNoOtherReliefAndSameAMT : Bool
  deriving ToJson, FromJson, Repr

structure HousingReturn where
  federalGain : Nat
  sale : HousingEffects
  company : Corp.Both
  deriving Repr, ToJson

def housing (x : HousingCompany) : Except String HousingReturn := do
  let p := x.project
  let c := x.company
  let .allHere := c.state.apportionment | throw "Assisted sale requires all-California activity"
  if !x.allCAUSGainUnadjustedEqualBasisNoOtherReliefAndSameAMT || p.sold.year != 2025 then
    throw "Verify 2025 equal starting gain, recapture, apportionment, and regular/AMT treatment first"
  let some trace := housingEffects true p
    | throw "Verify the affordability term, sale, final reinvestment dates, prices and tracing"
  let both ← Corp.calculate {c with
    federalAdjustment := c.federalAdjustment + p.gain,
    stateAdjustmentBeforeSourcing := c.stateAdjustmentBeforeSourcing + trace.recognizedCA}
  return ⟨p.gain,trace,both⟩

def sampleHousing (allSpent : Bool) : HousingCompany :=
  let ps : List Parcel := [⟨⟨2025,5,29⟩,180000,true,false⟩,
    ⟨⟨2025,7,2⟩,if allSpent then 120000 else 119999,true,false⟩]
  let u : Project := ⟨.development,⟨2025,4,1⟩,300000,100000,true,.publicAgency,true,true,
    30,15,false,0,0,false,false,false,ps,true,some ⟨2026,3,31⟩⟩
  ⟨Cases.company,u,true⟩

end TaxLaw.Disposition
