import TaxLaw.TenantPurchases

namespace TaxLaw.Replacement
open California SourceReading Lean

-- A declaration from the Governor, assessed physical loss (including
-- permanent access loss), and the relevant ordinance are facts.
-- Money inputs are whole dollars. Outputs keep fractions to cents.
inductive Event where
  | ordinary | camp | cedarWithSanDiegoOrdinance
  deriving DecidableEq, FromJson, ToJson, Repr

def emergencyWindow (d : Date) :=
  20200304 ≤ d.stamp && d.stamp ≤ 20220304

def sameYears (event : Date) (tag : Event) :=
  if tag == .camp && 20181101 ≤ event.stamp && event.stamp ≤ 20181120 then 8
  else if tag == .cedarWithSanDiegoOrdinance || emergencyWindow event ||
    emergencyWindow (ISO.afterMonths event 60) then 7 else 5

-- For an in-window downstream event. Exact comparisons use
-- original dollars times the percentage, giving a ceiling in cents.
def increased (start finish : Date) :=
  105 + 5*([12,24,36,48].filter (fun n => !(ISO.within start n finish))).length

def localBase (adjusted cash comparable other : Nat) :=
  (if comparable < adjusted then comparable*100
   else 100*adjusted + (100*comparable - 120*cash)) + 100*other

theorem same_excess (a f n p : Nat) (h : 120*f < 100*n) (l : a ≤ n) :
    localBase a f n p + 120*f = 100*(a+n+p) := by
  unfold localBase; split <;> omega

theorem camp_extension (d : Date) (a : 20181101 ≤ d.stamp) (b : d.stamp ≤ 20181120) :
    sameYears d .camp = 8 := by simp [sameYears,a,b]

structure Disaster where
  disaster : Date
  replacement : Date
  claim : Date
  event : Event
  damage : Realty.Damage
  titledToOriginalOwnersInCA : Bool
  sameCounty : Bool
  receivingOrdinanceAfterConsultation : Bool
  individualOwners : Bool
  bothPrincipalResidences : Bool
  preownedPortion : Bool
  originalAdjustedBaseThroughReplacement : Nat
  comparableValue : Nat
  dissimilarValue : Nat
  deriving FromJson, ToJson, Repr

def years (x : Disaster) := if x.sameCounty then sameYears x.disaster x.event else 3
def prior (x : Disaster) := x.damage.previousBuilding + x.damage.previousLand
def ceilingCents (x : Disaster) :=
  (if x.sameCounty then 120 else increased x.disaster x.replacement)*prior x

def background (x : Disaster) :=
  x.titledToOriginalOwnersInCA && Realty.victim x.damage &&
    ISO.within x.disaster (12*years x) x.replacement

-- §69.3 models one reasonable site and one principal unit at a
-- time. The nonprincipal portion receives no protected basis.
def sameEligible (x : Disaster) :=
  x.sameCounty && background x && 19850701 ≤ x.replacement.stamp && x.comparableValue > 0
def otherEligible (x : Disaster) :=
  !x.sameCounty && background x && 19911020 ≤ x.disaster.stamp &&
    x.individualOwners && x.bothPrincipalResidences && x.receivingOrdinanceAfterConsultation &&
    !x.preownedPortion && 0 < x.comparableValue && 100*x.comparableValue ≤ ceilingCents x &&
    x.claim.stamp ≤ max 19960101 (ISO.afterMonths x.replacement 36).stamp

structure Quote where
  windowYears : Nat
  ceilingCents : Nat
  grant : Bool
  newBaseCents : Nat
  assessedCents : Nat
  basicAnnualCents : Nat
  reassessOriginalRetainItsBaseBar70c : Bool
  statutoryExcessRefund69_3 : Bool
  deriving ToJson, Repr, DecidableEq

def estimate (x : Disaster) : Quote :=
  let a := x.originalAdjustedBaseThroughReplacement
  let market := 100*(x.comparableValue+x.dissimilarValue)
  let grant := sameEligible x || otherEligible x
  let basis := if !grant then market else if x.sameCounty then
      localBase a (prior x) x.comparableValue x.dissimilarValue
    else 100*(a+x.dissimilarValue)
  let taxed := min market basis
  ⟨years x,ceilingCents x,grant,basis,taxed,(taxed+50)/100,grant,otherEligible x⟩

def localRule : Article "CA:69" := ⟨direct (fun x => x.sameCounty) estimate⟩
def distantRule : Article "CA:69.3" := ⟨direct (fun x => !x.sameCounty) estimate⟩

theorem other_ceiling (x : Disaster) (far : x.sameCounty = false)
    (excess : ceilingCents x < 100*x.comparableValue) :
    (estimate x).grant = false ∧ (estimate x).newBaseCents = 100*(x.comparableValue+x.dissimilarValue) := by
  simp [estimate,otherEligible,sameEligible,far,Nat.not_le.mpr excess]

theorem reconstruction_bar (x : Disaster) :
    (estimate x).grant = (estimate x).reassessOriginalRetainItsBaseBar70c := rfl

def rebuild (x : Disaster) : Except String Quote := do
  if !x.disaster.valid || !x.replacement.valid2025 || !x.claim.valid ||
    !(ISO.afterMonths x.disaster (12*years x)).valid ||
    x.claim.stamp < x.replacement.stamp || x.replacement.stamp ≤ x.disaster.stamp ||
    x.damage.landLoss > x.damage.previousLand || x.damage.buildingLoss > x.damage.previousBuilding ||
    (x.event == .camp && x.disaster.year != 2018) ||
    (x.event == .cedarWithSanDiegoOrdinance && x.disaster.year != 2003) ||
    prior x == 0 || x.comparableValue+x.dissimilarValue == 0 then
    throw "Review values, status, date of disaster and later date of replacement purchase/completion"
  return estimate x

structure Contamination where
  transferred : Date
  acquiredOrCompleted : Date
  filed : Date
  originalOwnerAndQualifiedUnderXIIIA : Bool
  proofOfDesignationByStateOrFederalAgency : Bool
  participatedOrPresumptionStands : Bool
  sameUse : Bool
  inCalifornia : Bool
  sameCounty : Bool
  receivingResolutionEffectiveOn : Option Date
  reappraisedOrQualifiedTransfer : Bool
  received74_7orSigned63_1or63_2 : Bool
  originalUncontaminatedCash : Nat
  originalAdjustedToAcquisition : Nat
  replacementCash : Nat

def qualified (x : Contamination) :=
  let t := x.acquiredOrCompleted
  x.originalOwnerAndQualifiedUnderXIIIA && x.proofOfDesignationByStateOrFederalAgency &&
    !x.participatedOrPresumptionStands && x.sameUse && x.inCalifornia && x.reappraisedOrQualifiedTransfer &&
    !x.received74_7orSigned63_1or63_2 && (x.sameCounty || x.receivingResolutionEffectiveOn.any
      (fun d => d.stamp ≥ 19981103 && d.stamp ≤ t.stamp)) && 19950101 ≤ t.stamp &&
    ISO.within x.transferred 60 t && ISO.within t 36 x.filed &&
    100*x.replacementCash ≤ increased x.transferred t*x.originalUncontaminatedCash

def toxicity : Article "CA:69.4" := ⟨direct qualified (fun x =>
  (x.acquiredOrCompleted,x.originalAdjustedToAcquisition,
   "Assessor determines new original base, adjusts replacement under §§75 ff. and cancels or refunds excess levy."))⟩

/-- A relationship creates a *rebuttable* presumption under XIII A §2(i)(3). -/
theorem related_party (x : Contamination) (h : x.participatedOrPresumptionStands = true) :
    qualified x = false := by simp [qualified,h]

def fireSample (locality : Bool) (price : Nat) : Disaster :=
  ⟨⟨2023,2,10⟩,⟨2025,3,1⟩,⟨2025,3,20⟩,.ordinary,⟨true,0,400000,300001,600000⟩,
    true,locality,true,true,true,false,300000,price,0⟩

def campSample (camp : Bool) : Disaster :=
  {fireSample true 1250000 with disaster := ⟨2018,11,8⟩, event := if camp then .camp else .ordinary}

end TaxLaw.Replacement
