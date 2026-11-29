import TaxLaw.DeathReporting
namespace TaxLaw.Succession
open Lean SourceReading
open California (Date)

-- Marginal increments of exactly one percentage point.
def dutyCents (x : Nat) :=
  (x-100000)+(x-150000)+(x-200000)+(x-300000)+(x-500000)+(x-700000)+
  (x-900000)+(x-1100000)+(x-1600000)+(x-2100000)+(x-2600000)+
  (x-3100000)+(x-3600000)+(x-4100000)+(x-5100000)+(x-6100000)+
  (x-7100000)+(x-8100000)+(x-9100000)+(x-10100000)
theorem service_top (n : Nat) (h : n ≥ 10100000) :
    dutyCents n = 135350000+20*(n-10100000) := by unfold dutyCents; omega
inductive Service where
  | ordinary | specifiedVictim | astronautOnDuty
  | activeArmed (combatZoneInAction hazardFromCombatServiceInLineOfDuty : Bool)
  deriving Repr, ToJson, FromJson
def eligibleDeath (citizenOrResident optOut : Bool) (s : Service) :=
  !optOut && match s with
    | .ordinary => false
    | .specifiedVictim | .astronautOnDuty => true
    | .activeArmed a b => citizenOrResident && (a || b)
def taxAt (service : Bool) (x : Nat) :=
  if service then dutyCents x else Wealth.tentativeCents x
def serviceRate : Article "US:2201" :=
  ⟨checked (fun _ : Bool × Bool × Service × Nat => true)
     (fun (c,o,s,_) => eligibleDeath c o s) (fun (_,_,_,n) => Wealth.tentativeCents n)
     (fun (_,_,_,n) => dutyCents n) (fun (c,o,s,n) => taxAt (eligibleDeath c o s) n)
     (fun _ _ => rfl)⟩

structure Unified where
  lastSpouseDSUEAndEarlierUsed : Nat
  reinstatedExclusion : Nat
  specificExemptionAfterSeptember8 : Nat
  post1976TaxableNotInEstate : Nat
  payableAfter1976ReratedCents : Nat
  giftValueTaxPaidOrPayable : Nat
  deriving Repr, ToJson, FromJson
def combinedAllowance (z : Unified) :=
  Wealth.exclusion+z.lastSpouseDSUEAndEarlierUsed+z.reinstatedExclusion
def ordinaryCap (z : Unified) :=
  Wealth.tentativeCents (combinedAllowance z)-20*z.specificExemptionAfterSeptember8
def imposes (v : Unified) (special : Bool) (netEstate : Nat) :=
  taxAt special (netEstate+v.post1976TaxableNotInEstate)-v.payableAfter1976ReratedCents
def taxableResident : Article "US:2001" :=
  ⟨direct (fun q : Bool × Unified × Bool × Nat => q.1) (fun (_,u,s,n) => imposes u s n)⟩
def toSpouse (v : Unified) (netEstate : Nat) :=
  min Wealth.exclusion (combinedAllowance v+v.giftValueTaxPaidOrPayable-
    DRD.ratio 1 2 v.specificExemptionAfterSeptember8-(netEstate+v.post1976TaxableNotInEstate))
structure Portability where
  spouseEligible : Bool
  completeFiled : Option Date
  actualEstateDue : Date
  waived : Bool
  otherwiseEligibleForSimplifiedLateElection : Bool
  deriving Repr, ToJson, FromJson
def transferCredit (death : Date) (mustFile : Bool) (u : Portability) :=
  u.spouseEligible && !u.waived && u.completeFiled.any (fun d =>
     death.stamp ≤ d.stamp && (d.stamp ≤ u.actualEstateDue.stamp ||
       (!mustFile && u.otherwiseEligibleForSimplifiedLateElection && d.stamp ≤ (later death 60).stamp)))
def creditForEstate : Article "US:2010" :=
  ⟨direct (fun _ : Unified × Nat × Nat × Bool => true)
    (fun (u,tax,n,e) => (min tax (ordinaryCap u),if e then toSpouse u n else 0))⟩
theorem no_late_when_required (s : Portability) (d filed : Date)
    (h : s.completeFiled = some filed) (late : s.actualEstateDue.stamp < filed.stamp) :
    transferCredit d true s = false := by
  simp [transferCredit,h,show ¬filed.stamp ≤ s.actualEstateDue.stamp by omega]
theorem remaining_exclusion (u : Unified) (n : Nat) :
    toSpouse u n ≤ Wealth.exclusion ∧
     ordinaryCap u ≤ Wealth.tentativeCents (combinedAllowance u) := by
  unfold toSpouse ordinaryCap; omega
end TaxLaw.Succession
