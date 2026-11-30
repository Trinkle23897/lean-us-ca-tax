import TaxLaw.MarketEntries
import TaxLaw.OwnerAndVeteranAssessment
import TaxLaw.ReplacementHome

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
/-- Missing the filing deadline does not automatically authorize the §171.5
    alternative. Use the actual loss and independent §170 eligibility. -/
def matchedFireReport (w : Parcel.Wildfire) (event : Option Calamity.Filing)
    (result : Option Calamity.Response) : Option Parcel.WildReport := do
  let some f := event | DamageLaw.jan2025 w
  let r ← result
  let d := f.claim.damage
  guard (w.fire == d.fire && w.governorAndRealPropertyImpactedBy2025Fire &&
    d.governorEmergencyForThatFire && d.day.year == 2025 && w.assessedOn.stamp ≥ d.day.stamp)
  let eligible := Calamity.eligible d && r.thresholdMet
  guard (w.eligible170.all (· == eligible))
  DamageLaw.jan2025 {w with
    eligible170 := some eligible, lossIncludingPersonaltyDollars := r.fullCashDeclineDollars
    dayOfLossRealPropertyOnlyFMV := f.components.land.fullAfter+f.components.improvements.fullAfter}

structure AssessmentReliefEvent where
  event : Option Calamity.Filing := none
  wildfire : Option Parcel.Wildfire := none
  appeal : Option Calamity.Appeal := none
  supplemental : Option Calamity.Adjustment := none
  nextFiscal : Option (California.Date × Nat × Nat × Option Nat) := none
  repair : Option Calamity.Repair := none
  restored : Option Calamity.Restored := none
  heat : Option DamageLaw.Canyon := none
  unrest : Option DamageLaw.Disturbance := none
  mobile : Option DamageLaw.Mobile := none
  lienOwner : Option HomeExemptionFacts := none
  deriving Repr, FromJson, ToJson

structure DamageRollOutcome where
  response : Option Calamity.Response
  revised : Option Calamity.Relief
  claimRights : Option Calamity.Procedure
  proratedSupplement : Option (Nat × Nat × Nat)
  nextFiscalCents : Option Nat
  partialValue : Option Nat
  completeValue : Option Calamity.Addition
  janFire : Option Parcel.WildReport
  janLienDollars : Option Nat
  janHome : Option OwnerTaxResult
  canyon : Option (Nat × Nat × Nat × Bool)
  hardships : Option (Bool × Bool × Nat)
  replacement : Option DamageLaw.NewLevy
  deriving Repr, DecidableEq, ToJson

def relieveDamagedRoll (x : AssessmentReliefEvent) : DamageRollOutcome :=
  let response := x.event.bind DamageLaw.readFiling
  let relief := response.bind (·.revised)
  let fire := x.wildfire.bind fun s => matchedFireReport s x.event response
  let fallback := (fire.filter (·.dateOfDamageAsJanuary1)).bind (·.taxableBeforeOtherExemptionsHere)
  let owner := fallback.bind fun amount => x.lienOwner.bind fun h => do
    guard (h.lien.stamp == 20250101 && h.home.any (fun b => b.shelterCents+b.landCents == 100*amount))
    let r := ownerTaxBill h
    guard r.taxableCents.isSome
    return r
  { response := response
    revised := relief
    claimRights := (x.appeal.filter (fun a => a.mailed.valid && a.requested.all (·.valid))).map Calamity.procedure
    proratedSupplement := x.supplemental.bind (DamageLaw.payable)
    nextFiscalCents := (x.nextFiscal.bind DamageLaw.followingFY).join
    partialValue := x.repair.bind (DamageLaw.repaired)
    completeValue := (x.restored.filter fun z => z.completion.valid).map Calamity.complete
    janFire := fire
    janLienDollars := fallback
    janHome := owner
    canyon := x.heat.bind (DamageLaw.radius)
    hardships := x.unrest.map (DamageLaw.hardship)
    replacement := x.mobile.map (DamageLaw.mobileLevy) }

def applyRelieveDamagedRoll (x : AssessmentReliefEvent) := some (relieveDamagedRoll x)
def januaryRelief (ordinary : Bool) : AssessmentReliefEvent :=
  let f := Calamity.exampleClaim .palisades
  let d := f.claim.damage
  let c := {f.claim with damage := {d with taxableLocalPropertyNoClaimantFault := ordinary}}
  {event := some {f with claim := c}, wildfire := some (Parcel.atLien ordinary .palisades),
   lienOwner := some {home := some ⟨.owner,.principal,.carried,false,15000000,40000000⟩}}

def canyonReview (feet : Nat) : AssessmentReliefEvent :=
  {heat := some ⟨20251001,feet,140000,70000,true⟩}

theorem january_options_exclusive :
    (relieveDamagedRoll (januaryRelief true)).janLienDollars = none ∧
    (relieveDamagedRoll (januaryRelief true)).revised.map (·.refundCents) = some 165000 ∧
    (relieveDamagedRoll (januaryRelief false)).janHome.bind (·.adValoremCents) = some 543000 := by decide +kernel

theorem retroactive_radius_inclusive :
    (relieveDamagedRoll (canyonReview 26400)).canyon.map Prod.fst = some 20220101 ∧
    (relieveDamagedRoll (canyonReview 26401)).canyon = none := by decide +kernel

theorem repair_value_equality_alone_insufficient :
    (relieveDamagedRoll {mobile := some (DamageLaw.manufactured false)}).replacement.map (·.taxOrFeeCents) = some 220000 ∧
    (relieveDamagedRoll {mobile := some (DamageLaw.manufactured true)}).replacement.map (·.taxOrFeeCents) = some 80000 := by decide +kernel

def damagedRoll170Rows (x : AssessmentReliefEvent) : TradeRows :=
  let v := relieveDamagedRoll x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let claim := x.event.map (·.claim)
  let eligible := claim.any fun z => Calamity.eligible z.damage
  let cause (k : Calamity.Cause) := ok (eligible && claim.any (·.damage.cause == k))
  let response := v.response
  let initiated := response.any (·.status == .initiateAndNotifyOwner)
  let sendForm := response.any fun r => match r.status with | .sendLastOwnerForm .. => true | _ => false
  let full := v.completeValue
  let first := x.restored.any (·.completion.month ≤ 5)
  let changed (yes : Bool) := cashProjection (full.filter fun _ => yes) (·.currentDelta)

  [[ok (x.event.any (fun z => Calamity.eligible z.claim.damage))],
   [ok eligible],
   [cause .majorDeclaredSameCauseIncludingRestrictedAccess],
   [cause .misfortuneOrCalamity],
   [cause .publicLandPossessoryEntryRestrictedIncludingDrought],
   [day (v.response.map (fun z => z.applicationDeadline))],
   [ok (x.event.any (fun z => z.claim.damage.ordinance.currentOrPreservedBy170k && z.claim.damage.ordinance.inEffectivePeriodOrNotRepealed))],
   [centProjection v.revised (fun z => z.taxableBeforeCents-z.taxableAfterCents)],
   [ok (v.claimRights.any (fun z => z.appealsBoardInsteadOfSupervisors))],
   [day (v.claimRights.map (fun z => z.assessorWrittenNoticeAndAppealThrough))],
   [traceIf v.revised.isSome "Forward reductions to auditor", ok (v.claimRights.any (·.judicialReviewOnly))],
   [ok sendForm],
   [ok initiated],
   [centProjection v.revised (·.liabilityCents), centProjection v.proratedSupplement Prod.fst, centProjection v.nextFiscalCents id],
   [centProjection v.revised (fun z => z.refundCents)],
   [cashProjection (x.repair.bind fun r => BaseYear.compound r.damagedAssessment r.annualIndices) Int.ofNat],
   [cashProjection v.partialValue (fun z => z)],
   [ok v.completeValue.isSome],
   [changed first, cashProjection (full.bind (·.preparedDelta)) id],
   [changed (!first)],
   [ok (v.completeValue.any (fun z => z.enrollRevisedAtNextLien))],
   [cashProjection v.completeValue (fun z => z.newTaxable)],
   [ok (v.claimRights.any (fun z => z.mayUseSupplementalProcedure))],
   [traceIf eligible "Charter and general law counties included"],
   [ok (x.event.any (fun z => z.claim.damage.ordinance.currentOrPreservedBy170k))],
   [ok (x.event.any (fun z => initiated && !z.claim.damage.ordinance.assessorGeneralAuthorityIncludingDate && z.claim.boardApprovedParticularProperty))],
   [day ((response.filter (·.extendedWindow)).map (·.applicationDeadline))]]

def damagedRoll171Rows (x : AssessmentReliefEvent) : TradeRows :=
  let v := relieveDamagedRoll x
  let ok (b : Bool) := traceIf b "Applicable"
  let hardship := v.hardships.any (·.1)

  [[ok (v.hardships.any (fun z => z.2.1))],
   [ok (v.hardships.any (fun z => z.2.1))],
   [ok x.unrest.isSome],
   [ok hardship],
   [ok (x.unrest.any (fun z => z.clearClose91to92))],
   [ok (x.unrest.any (fun z => z.hardshipFromLAUnrestEstablished || (z.declarationUnderPenalty && z.businessWorkOrQualifiedResidenceInZone)))],
   [ok (x.unrest.any (fun z => z.eligibleHomeowner))],
   [ok (x.unrest.any (fun z => z.declarationUnderPenalty && z.businessWorkOrQualifiedResidenceInZone))],
   [ok (x.unrest.any (fun z => z.declarationUnderPenalty))],
   [ok (x.unrest.any (fun z => z.businessWorkOrQualifiedResidenceInZone))],
   [ok (x.unrest.any (fun z => z.ownerFiledAsPrescribed))],
   [cashProjection v.hardships (fun z => z.2.2)]]

def damagedRoll170_1Rows (x : AssessmentReliefEvent) : TradeRows :=
  let v := relieveDamagedRoll x
  let ok (b : Bool) := traceIf b "Applicable"

  [[cashProjection v.canyon (fun z => z.2.1)],
   [dateIf v.canyon.isSome ⟨2022,1,1⟩, cashProjection v.canyon (fun z => z.2.2.1), traceIf (v.canyon.any (·.2.2.2)) "Notify owner of §5096 refund claim"],
   [ok (x.heat.any (fun z => z.fullCashDeclineDueToSubsurfaceHeatEvent > 0))]]

def damagedRoll171_5Rows (x : AssessmentReliefEvent) : TradeRows :=
  let v := relieveDamagedRoll x
  let ok (b : Bool) := traceIf b "Applicable"

  [[cashProjection v.janLienDollars (fun z => z)],
   [ok (v.janFire.any (fun z => z.dateOfDamageAsJanuary1))]]

def damagedRoll172_1Rows (x : AssessmentReliefEvent) : TradeRows :=
  let v := relieveDamagedRoll x
  let ok (b : Bool) := traceIf b "Applicable"
  let county := x.mobile.any (·.localTaxNew)
  let qualified := v.replacement.any (·.eligible)
  let compare (a b : Bool) := centProjection ((v.replacement.filter fun _ => x.mobile.any fun z => z.localTaxOriginal == a && z.localTaxNew == b).bind (·.underChapterCents)) id

  [[ok (x.mobile.any (fun z => z.swornDeclarationAndRequiredHCDInformationForwarded && z.damage.governorDisaster))],
   [ok (x.mobile.any (fun z => z.comparableSizeUtilityLocationFoundByAssessor))],
   [ok (x.mobile.any (fun z => z.damage.insuranceTotalLoss || z.damage.costRepair > z.damage.valueBefore))],
   [ok county],
   [compare false true],
   [compare true true],
   [ok (county && !qualified)],
   [ok (x.mobile.any (fun z => !z.localTaxNew))],
   [compare false false],
   [compare true false],
   [ok (x.mobile.any (fun z => !z.localTaxNew && !qualified))],
   [centProjection v.replacement (fun z => z.taxOrFeeCents)],
   [ok (x.mobile.any (fun z => z.subsequentOwner && !z.independentlyEntitled))]]

def damagedAssessmentCalcRule (k : String) (x : AssessmentReliefEvent) : Option (Resolution DamageRollOutcome) := do
  guard (["CA:170@RTC170.20255492","CA:171@RTC171.199591153","CA:170.1@RTC170.1.20251741","CA:171.5@RTC171.5.20255302","CA:172.1@RTC172.1.200277510"].contains k)
  let r ← applyRelieveDamagedRoll x
  return .onlyWhen true r r

theorem damagedAssessmentCalc_exact (k : String) (x : AssessmentReliefEvent) (r : DamageRollOutcome) :
    resolve (damagedAssessmentCalcRule k) x = some r ↔ permits (damagedAssessmentCalcRule k) x r :=
  prescribed_effect _ _ _

inductive DamagedAssessmentQuestion where
  | damagedRoll170 (facts : AssessmentReliefEvent)
  | damagedRoll171 (facts : AssessmentReliefEvent)
  | damagedRoll170_1 (facts : AssessmentReliefEvent)
  | damagedRoll171_5 (facts : AssessmentReliefEvent)
  | damagedRoll172_1 (facts : AssessmentReliefEvent)
  deriving Repr, ToJson, FromJson

def damagedAssessmentPlan : DamagedAssessmentQuestion → Plan TradeEffect
  | .damagedRoll170 x => ⟨"CA:170@RTC170.20255492",damagedRoll170Rows x⟩
  | .damagedRoll171 x => ⟨"CA:171@RTC171.199591153",damagedRoll171Rows x⟩
  | .damagedRoll170_1 x => ⟨"CA:170.1@RTC170.1.20251741",damagedRoll170_1Rows x⟩
  | .damagedRoll171_5 x => ⟨"CA:171.5@RTC171.5.20255302",damagedRoll171_5Rows x⟩
  | .damagedRoll172_1 x => ⟨"CA:172.1@RTC172.1.200277510",damagedRoll172_1Rows x⟩

abbrev damagedAssessmentRule := readPlan damagedAssessmentPlan
theorem damagedAssessment_cases (k : String) (x : DamagedAssessmentQuestion) (v : Judgments TradeEffect) :
    resolve (damagedAssessmentRule k) x = some v ↔ permits (damagedAssessmentRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
