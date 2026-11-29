import TaxLaw.SpecialFamilyLand
namespace TaxLaw.Legacy
open Lean SourceReading Succession
open California (Date)

inductive Regime where
  | preJune1982 | estateCredit | noCredit
  deriving Repr, DecidableEq, ToJson
def regime (d : Date) :=
  if d.stamp < 19820608 then Regime.preJune1982
  else if d.year ≤ 2004 then .estateCredit else .noCredit
def baseRule : Article "CA:13301" :=
  ⟨direct (fun s : Date × Bool => s.1.valid && regime s.1 != .preJune1982 && s.2)
    (fun _ => ("state and political subdivisions",false,13302))⟩
def creditHere (grossHere worldSubject verifiedFederalMaxCents : Nat) :=
  DRD.ratio grossHere worldSubject verifiedFederalMaxCents
def multiState : Article "CA:13304" :=
  ⟨direct (fun q : Nat × Nat × Nat => 0 < q.1 && q.1 < q.2.1)
      (fun (c,w,k) => creditHere c w k)⟩
def allocation1982 : Article "CA:13303" := ⟨multiState.rule⟩
def estateMandate : Article "CA:13303" :=
  ⟨direct (fun taxProvision : Nat => taxProvision == 13302)
      (fun _ => ("Legislature","provide for collection and administration"))⟩

structure CreditComparison where
  date : Date
  finalFederalGrossHere : Nat
  wholeFederalGross : Nat
  allowableBeforeAllocationCents : Nat
  federalIfNoCA : Nat
  federalWithCA : Nat
  deriving Repr, ToJson, FromJson
def legacyGrossValid (v : CreditComparison) :=
  v.date.valid && regime v.date != .preJune1982 && v.finalFederalGrossHere ≤ v.wholeFederalGross &&
    v.federalWithCA ≤ v.federalIfNoCA
def legacyCents (c : CreditComparison) :=
  if regime c.date == .estateCredit && c.federalIfNoCA > 0 then
     California.Fiduciary.estatePickup c.federalIfNoCA c.federalWithCA
       (creditHere c.finalFederalGrossHere c.wholeFederalGross c.allowableBeforeAllocationCents) else 0
def estatePickup : Article "CA:13302" := ⟨direct legacyGrossValid legacyCents⟩
theorem never_extra (v : CreditComparison) (h : legacyGrossValid v) :
    legacyCents v + v.federalWithCA ≤ v.federalIfNoCA := by
  simp only [legacyGrossValid,Bool.and_eq_true,decide_eq_true_eq] at h
  unfold legacyCents California.Fiduciary.estatePickup; split <;> omega
theorem no_current_tax (t : CreditComparison) (y : t.date.year ≥ 2005) :
    legacyCents t = 0 := by
  simp [legacyCents,regime,show ¬t.date.stamp < 19820608 by unfold Date.stamp; omega,
        show ¬t.date.year ≤ 2004 by omega]

-- The §13402 intangible rules supplement, not replace, the
-- separately established situs of the other assets.
structure AssetSituation where
  grossFederal : Bool
  domiciledHere : Bool
  nonresidentUS : Bool
  intangible : Bool
  situatedHereByOtherLaw : Bool
  californiaIssuerPrincipalOrMajorBusiness : Bool
  coveredSavingsOrDeposit : Bool
  heldAndUsedInLocalBusiness : Bool
def intangibleLocal (a : AssetSituation) :=
  a.grossFederal && a.intangible && (a.domiciledHere ||
    (a.nonresidentUS && (a.situatedHereByOtherLaw || a.californiaIssuerPrincipalOrMajorBusiness) &&
       (!a.coveredSavingsOrDeposit || a.heldAndUsedInLocalBusiness)))
def scope : Article "CA:13401" :=
  ⟨direct (fun q : Bool × Bool => q.1 && !q.2) (fun _ => (13402,13411))⟩
def property : Article "CA:13402" :=
  ⟨direct AssetSituation.grossFederal (fun t => (true,intangibleLocal t))⟩
def representative (oneQualifiedActingHere holdsTitle actualOrConstructive : Bool) :=
  if oneQualifiedActingHere then holdsTitle else actualOrConstructive
def whoRepresents : Article "CA:13403" :=
  ⟨direct (fun _ : Bool × Bool × Bool => true) (fun (a,b,c) => representative a b c)⟩
structure Passage where
  includedInterest : Bool
  deathGivesRise : Bool
  recipient : Bool
  domicileAtDeathHere : Bool
def deemedMovement : Article "CA:13404" := ⟨direct (fun _ => true) Passage.includedInterest⟩
def whoDied : Article "CA:13405" := ⟨direct Passage.includedInterest Passage.deathGivesRise⟩
def whoTakes : Article "CA:13406" := ⟨direct Passage.includedInterest Passage.recipient⟩
def resident : Article "CA:13407" := ⟨direct Passage.deathGivesRise Passage.domicileAtDeathHere⟩
def nonresident : Article "CA:13408" :=
  ⟨direct Passage.deathGivesRise (fun a => !a.domicileAtDeathHere)⟩
def federalGross : Article "CA:13409" := ⟨ordinaryProperty.rule⟩
def federalTaxable : Article "CA:13410" := ⟨afterDeductions.rule⟩
def amountFederal : Article "CA:13411" :=
  ⟨direct legacyGrossValid (fun v => if regime v.date == .estateCredit
      then v.allowableBeforeAllocationCents else 0)⟩
end TaxLaw.Legacy
