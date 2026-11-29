import TaxLaw.ReliefDeferral
namespace TaxLaw.Parcel
open SourceReading Procedure Merchants Lean
structure BothStages where
  filing : Calamity.Filing
  actualEligibleParcelClaimantAndCountyThisDisaster : Bool
  lastDamaged : Date
  homeownerStatusAtMostRecentLien : Bool
  escrow : Bool
  appliedOn : Option Date
  reassessedOtherwise : Bool
  outcome : Outcome
  assessorFoundBadFaith : Bool
  regularNextUnpaidAndNoSpecialOrderOrOtherRule : Bool
  deriving Repr, ToJson, FromJson
def parcelFor (s : BothStages) : Damaged :=
  let z := s.filing.components
  ⟨s.actualEligibleParcelClaimantAndCountyThisDisaster,true,s.homeownerStatusAtMostRecentLien,s.lastDamaged,
    z.land.fullBefore+z.improvements.fullBefore,Calamity.loss z.land+Calamity.loss z.improvements⟩
def meetsDate (s : BothStages) :=
  s.filing.claim.application.any (fun a => Calamity.regular s.filing.claim.damage a &&
    a.received.stamp ≤ (nextPay s.lastDamaged).stamp)
def requestFor (s : BothStages) : Deferral :=
  ⟨s.escrow,meetsDate s || s.reassessedOtherwise,s.appliedOn,s.assessorFoundBadFaith,s.outcome⟩
structure ChangedBill where
  reassessment : Calamity.Response
  payment : Next
  deriving Repr, ToJson, DecidableEq
def datesOf : Outcome → List Date
  | .approved d => [d] | .denied d e => [d,e] | .pending => []
def reassessAndPostpone (s : BothStages) : Except String ChangedBill := do
  let r ← Calamity.calculate s.filing
  let d := s.filing.claim.damage
  let events := [s.lastDamaged] ++ s.appliedOn.toList ++ datesOf s.outcome
  if !s.regularNextUnpaidAndNoSpecialOrderOrOtherRule || s.filing.components.personal != ⟨0,0,0⟩ ||
      !events.all (fun t => t.valid && d.day.stamp ≤ t.stamp && t.stamp ≤ d.reviewedOn.stamp) ||
      (dateFrom s.outcome).any (fun t => t.stamp < s.lastDamaged.stamp) ||
      (s.reassessedOtherwise && !r.revised.isSome) then
    throw "Check regular roll, independent parcel and jurisdiction findings, notices, §170 determination, amounts and extraordinary extensions."
  match s.outcome with
  | .pending => pure ()
  | .approved _ => if r.revised.isNone then throw "Missing support for corrected bill."
  | .denied .. => if r.revised.isSome then throw "Resolve discrepancy between denial and §170 model."
  return ⟨r,nextTerms (parcelFor s) (requestFor s)⟩
def damageAt (owner escrow : Bool) (day : Nat) : BothStages :=
  let f := Calamity.exampleClaim .other
  let c := { f.claim with application := f.claim.application.map (fun a => {a with received := ⟨2025,4,day⟩}) }
  let i := { f.components with improvements := {f.components.improvements with fullAfter := 480000} }
  ⟨{ f with claim := c, components := i, paidCents := 330000 },true,⟨2025,1,9⟩,owner,escrow,
   some ⟨2025,4,day⟩,false,.approved ⟨2025,5,6⟩,false,true⟩

structure Wildfire where
  assessedOn : Date
  fire : Calamity.Fire
  governorAndRealPropertyImpactedBy2025Fire : Bool
  eligible170 : Option Bool
  lossIncludingPersonaltyDollars : Nat
  lienDateOrdinaryFMV : Nat
  dayOfLossRealPropertyOnlyFMV : Nat
  factoredBaseJanuary1 : Nat
  deriving ToJson, Repr, FromJson
def fallback (x : Wildfire) :=
  x.assessedOn.stamp ≥ 20251010 && x.governorAndRealPropertyImpactedBy2025Fire &&
    Calamity.yearOf x.fire == some 2025 && x.eligible170 == some false &&
    x.lossIncludingPersonaltyDollars ≥ 10000
def fallbackValue (x : Wildfire) := min x.factoredBaseJanuary1 x.dayOfLossRealPropertyOnlyFMV
def wildfireLien : Article "CA:171.5" :=
  ⟨direct fallback (fun x => (California.Date.mk 2025 1 1,x.dayOfLossRealPropertyOnlyFMV,fallbackValue x))⟩
theorem no_combination (x : Wildfire) (h : x.eligible170 ≠ some false) :
    fallback x = false := by simp [fallback,beq_eq_false_iff_ne.mpr h]
structure WildReport where
  useRegular170Process : Bool
  dateOfDamageAsJanuary1 : Bool
  taxableBeforeOtherExemptionsHere : Option Nat
  deriving Repr, ToJson, DecidableEq
def january (x : Wildfire) : Except String WildReport := do
  let some ordinary := x.eligible170 | throw "Unknown §170 eligibility. A late claim alone does not establish ineligibility."
  if !x.assessedOn.valid || x.assessedOn.stamp < 20251010 then throw "Review AB 245 effective date."
  return ⟨ordinary,fallback x,if ordinary then none else
     some (if fallback x then fallbackValue x else min x.factoredBaseJanuary1 x.lienDateOrdinaryFMV)⟩
def atLien (ordinary : Bool) (burn : Calamity.Fire) : Wildfire :=
  ⟨⟨2025,11,4⟩,burn,true,some ordinary,650000,1200000,550000,730000⟩
end TaxLaw.Parcel
