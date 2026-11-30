import TaxLaw.EstateValuationElection

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw Succession
open California (Date)

inductive Kin2032A where
  | ancestor | spouse | descendant | spouseDescendant | parentDescendant | spouseOfSuchDescendant | other
  deriving Repr, DecidableEq, ToJson, FromJson
inductive LandUse2032A where
  | cropsOrAnimals | handlingRawOnFarm (ownProduction total : Nat)
  | growingTrees | cuttingTrees | marketTreesWithoutMilling | otherFarm | otherBusiness | notQualified
  deriving Repr, DecidableEq, ToJson, FromJson

def regularProduction : LandUse2032A → Bool
  | .handlingRawOnFarm n total => n ≤ total && 2*n>total
  | _ => false
def farmActivity : LandUse2032A → Bool
  | .handlingRawOnFarm n total => regularProduction (.handlingRawOnFarm n total)
  | .cropsOrAnimals | .growingTrees | .cuttingTrees | .marketTreesWithoutMilling | .otherFarm => true
  | _ => false
def timberActivity (a : LandUse2032A) :=
  a == .growingTrees || a == .cuttingTrees || a == .marketTreesWithoutMilling
inductive HeirRoute where
  | section1014 | estate | includedTrust | none
  deriving Repr, DecidableEq, ToJson, FromJson
inductive ReplacementKind where
  | likeKind1031 | converted1033a1 | timelyPurchase1033a2 | none
  deriving Repr, DecidableEq, ToJson, FromJson
structure PredeathReplacement where
  kind : ReplacementKind
  sameQualifiedUseAndNonrecognition : Bool
  formerAtDisposal : Nat
  replacementAtReceipt : Nat
  deriving Repr, ToJson, FromJson
def tackedProperty (y : PredeathReplacement) :=
  if y.kind == .none || !y.sameQualifiedUseAndNonrecognition then 0 else
    min y.formerAtDisposal y.replacementAtReceipt

structure UseParticipation where
  /-- Disjoint months with all three tests met including eligible tacking. -/
  qualifyingMonthsToDeath : Nat
  monthsOwnedInQualifiedUseToDeath : Nat
  extraSurvivingManagementMonths : Nat
  eligibleSurvivingSpouseIgnoringPriorDesignationOrElection : Bool
  continuousSocialSecurityOldAgeStart : Option Date
  continuousDisablingImpairmentStart : Option Date
  qualifyingMonthsToEarlierOnset : Nat
  participationAndTackingPeriodsVerified : Bool
  deriving Repr, ToJson, FromJson
def earlierOnset (q : UseParticipation) :=
  match q.continuousSocialSecurityOldAgeStart,q.continuousDisablingImpairmentStart with
  | some a,some b => some (firstDate a b)
  | some a,none | none,some a => some a
  | none,none => none
def fullParticipation (q : UseParticipation) :=
  q.qualifyingMonthsToDeath + if q.eligibleSurvivingSpouseIgnoringPriorDesignationOrElection
    then q.extraSurvivingManagementMonths else 0
def participationUsed (q : UseParticipation) :=
  if fullParticipation q < 60 && (earlierOnset q).isSome then
    min q.monthsOwnedInQualifiedUseToDeath q.qualifyingMonthsToEarlierOnset
  else fullParticipation q

structure FarmYear where
  year : Nat
  taxes : Nat
  grossCashRent : Option Nat
  produceReceived : Option Nat
  lessorCashCosts : Nat
  effectiveBankRateBP : Nat
  deriving Repr, ToJson, FromJson

structure FarmPrices where
  years : List FarmYear
  electedByFactors : Bool
  comparableCashAvailable : Bool
  comparableShareAvailable : Bool
  capitalizedExpectedIncome : Option Nat
  capitalizedComparableRent : Option Nat
  differentialAssessment : Option Nat
  comparableSales : Option Nat
  otherFactor : Option Nat
  finalFactorsAppraisal : Option Nat
  deriving Repr, ToJson, FromJson

def factorMethod (p : FarmPrices) (use : LandUse2032A) :=
  !farmActivity use || p.electedByFactors || (!p.comparableCashAvailable && !p.comparableShareAvailable)
def rentalAmount (cash : Bool) (year : FarmYear) : Option Int :=
  if cash then year.grossCashRent.map Int.ofNat
  else year.produceReceived.map (fun n => (n:Int)-year.lessorCashCosts)
def yearsOK (yr : Nat) (p : FarmPrices) :=
  p.years.length == 5 && (p.years.map (·.year)).eraseDups.length == 5 &&
    p.years.all (fun x => x.year < yr && yr ≤ x.year+5)
def rentNetTax (p : FarmPrices) : Option Int := do
  let received ← p.years.mapM (rentalAmount p.comparableCashAvailable)
  return received.sum - (p.years.map (·.taxes)).sum
def bankPoints (p : FarmPrices) := (p.years.map (·.effectiveBankRateBP)).sum
def farmPrice (yr : Nat) (use : LandUse2032A) (p : FarmPrices) : Option Nat := do
  if factorMethod p use then return ← p.finalFactorsAppraisal
  guard (yearsOK yr p && bankPoints p > 0)
  let excess ← rentNetTax p
  guard (excess ≥ 0)
  return DRD.ratio 10000 (bankPoints p) excess.toNat

def specialLimit (year : Nat) (increase : Option (Nat × Nat)) : Option Nat := do
  if year == 2025 then return 1420000
  if year == 2026 then return 1460000
  guard (year > 1998)
  let (n,d) ← increase
  guard (d > 0)
  return 10000*((750000+750000*n/d)/10000)

structure UseAgreement where
  electedTimelyOnReturn : Bool
  agreementAndDesignationFiled : Bool
  informationMissing : Bool
  interestedPersonsMissing : Bool
  allCorrectedAfterNoticeOnDay : Option Nat
  allowedCureDays : Nat
  deriving Repr, ToJson, FromJson
def cureNeeded (a : UseAgreement) := a.informationMissing || a.interestedPersonsMissing
def electedUse (a : UseAgreement) :=
  a.electedTimelyOnReturn && a.agreementAndDesignationFiled &&
   (!cureNeeded a || a.allCorrectedAfterNoticeOnDay.any (fun n => n ≤ min 90 a.allowedCureDays))

/-- Business and real values are the §2032A(b) qualifying portions
    of the gross, including the corresponding liens before adjustment. -/
structure RuralEstate where
  death : Date
  domesticDecedent : Bool
  agreement : UseAgreement
  landInUS : Bool
  heir : Kin2032A
  adoptedIncluded : Bool
  passes : HeirRoute
  useAtDeathByFamily : LandUse2032A
  functionalImprovements : Nat
  communityEqualizationApplied : Bool
  history : UseParticipation
  previousReplacement : PredeathReplacement
  identifiableTimberArea : Bool
  woodsElectionOnReturn : Bool
  grossBeforeElection : Nat
  liens : Nat
  relevantBusiness : Nat
  businessLiens : Nat
  relevantReal : Nat
  realLiens : Nat
  allDesignatedFMV : Nat
  prices : FarmPrices
  increaseOver1997 : Option (Nat × Nat)
  deriving Repr, ToJson, FromJson

def qualifiesAsHeir (x : RuralEstate) := x.heir != .other && x.passes != .none
def goodUse (x : RuralEstate) := farmActivity x.useAtDeathByFamily || x.useAtDeathByFamily == .otherBusiness
def certifiedFacts (x : RuralEstate) :=
  let h := x.history
  let before := fun (d : Date) => d.valid && d.stamp ≤ x.death.stamp
  x.death.valid && h.participationAndTackingPeriodsVerified &&
    fullParticipation h ≤ h.monthsOwnedInQualifiedUseToDeath && h.monthsOwnedInQualifiedUseToDeath ≤ 96 &&
    h.qualifyingMonthsToEarlierOnset ≤ 96 && h.continuousSocialSecurityOldAgeStart.all before &&
    h.continuousDisablingImpairmentStart.all before && x.liens < x.grossBeforeElection &&
    x.businessLiens ≤ x.relevantBusiness && x.realLiens ≤ x.relevantReal &&
    x.businessLiens ≤ x.liens && x.realLiens ≤ x.liens &&
    x.relevantBusiness ≤ x.grossBeforeElection && x.relevantReal ≤ x.grossBeforeElection &&
    x.allDesignatedFMV ≤ x.relevantReal && x.functionalImprovements ≤ x.allDesignatedFMV
def ruralBase (x : RuralEstate) : Farm :=
  ⟨x.domesticDecedent && electedUse x.agreement,
   x.landInUS && qualifiesAsHeir x && goodUse x,participationUsed x.history,
   x.grossBeforeElection-x.liens,x.relevantBusiness-x.businessLiens,x.relevantReal-x.realLiens,
   x.allDesignatedFMV,(farmPrice x.death.year x.useAtDeathByFamily x.prices).getD x.allDesignatedFMV⟩
def ruralReduction (x : RuralEstate) : Option Nat :=
  let f := ruralBase x
  if !certifiedFacts x then none
  else if !farmEligible f then some 0 else
    match specialLimit x.death.year x.increaseOver1997, farmPrice x.death.year x.useAtDeathByFamily x.prices with
    | some limit, some price => if price ≤ f.grossFMV then some (min limit (f.grossFMV-price)) else none
    | _, _ => none

theorem aggregate_rural_limit (x : RuralEstate) (v : Nat)
    (year : x.death.year = 2025) (known : ruralReduction x = some v) :
    v ≤ 1420000 := by
  have ceiling : specialLimit x.death.year x.increaseOver1997 = some 1420000 := by rw [year]; rfl
  simp only [ruralReduction, ceiling] at known
  grind

def woodQualified (x : RuralEstate) :=
  timberActivity x.useAtDeathByFamily && x.identifiableTimberArea
def woodlandElection (x : RuralEstate) := woodQualified x && x.woodsElectionOnReturn

end TaxLaw.IncomeDeductionsLaw
