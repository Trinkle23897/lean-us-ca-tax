import TaxLaw.DropShipment
import TaxLaw.Leases
namespace TaxLaw.Shops
open SourceReading Lean

structure Medium where
  carriedOnPhysicalStorage : Bool
  obtainedElectronicallyUsable : Bool
  vendorOrThirdPartyServerPaidAccess : Bool
  deriving Repr, ToJson, FromJson
inductive Content where
  | software | digitalAsset | electronicAudio | electronicAudiovisual | electronicBook
  | ownSoftwareCloudInfrastructure | electronicVideoGame | electronicArt
  deriving DecidableEq, Repr, ToJson, FromJson
structure Product where
  content : Content
  prewrittenForGeneralOrRepeatedSaleIncludingCombination : Bool
  singleSpecialOrder : Bool
  basicOperational : Bool
  access : Medium
  qualifyingTransferOrRightForConsideration : Bool
  totalCents : Nat
  separatelyStatedSpecialModificationCents : Nat
  deriving Repr, ToJson, FromJson
def ready (v : Product) := v.content == .software && v.prewrittenForGeneralOrRepeatedSaleIncludingCombination
def onLine (v : Product) :=
  v.access.obtainedElectronicallyUsable || v.access.vendorOrThirdPartyServerPaidAccess
def digital (p : Product) := ready p && (onLine p || p.access.carriedOnPhysicalStorage)
def custom (v : Product) :=
  if v.content != .software || v.basicOperational then 0
  else if v.singleSpecialOrder && !ready v then v.totalCents
  else min v.totalCents v.separatelyStatedSpecialModificationCents
def after27 {α β : Type} (effect : α → β) :=
  direct (fun x : Date × α => x.1.valid && x.1.year ≥ 2027) (fun x => effect x.2)
def before27 {α β : Type} (effect : α → β) :=
  direct (fun x : Date × α => x.1.valid && x.1.year < 2027) (fun x => effect x.2)
def oldCustom : Article "CA:6010.9" := ⟨before27 custom⟩
def revisedCustom : Article "CA:6010.9" := ⟨after27 custom⟩
def digitalProduct : Article "CA:6016.1" := ⟨after27 digital⟩
def transferMeans : Article "CA:6016.2" :=
  ⟨after27 (fun v : Product =>
    (v.access.carriedOnPhysicalStorage,v.access.obtainedElectronicallyUsable && !v.access.carriedOnPhysicalStorage,
      v.access.vendorOrThirdPartyServerPaidAccess && ready v))⟩
def newTransfer (purchase : Bool) (p : Product × Leases.Conveyance) :=
  Leases.includesBy purchase p.2 || (digital p.1 && p.1.qualifyingTransferOrRightForConsideration)
def revisedSale : Article "CA:6006" := ⟨after27 (newTransfer false)⟩
def revisedPurchase : Article "CA:6010" := ⟨after27 (newTransfer true)⟩
def tangible (physical digitalOrAssociatedCopyrightOrPatent newLaw : Bool) :=
  physical || (newLaw && digitalOrAssociatedCopyrightOrPatent)
def oldTangible : Article "CA:6016" :=
  ⟨before27 (fun x : Bool × Bool => tangible x.1 x.2 false)⟩
def revisedTangible : Article "CA:6016" :=
  ⟨after27 (fun x : Bool × Bool => tangible x.1 x.2 true)⟩
def fixtures : Article "CA:6016.3" :=
  ⟨direct (fun x : Bool × Bool × Bool => x.1 && x.2.1 && !x.2.2)
     (fun _ => "removable leased fixture is tangible personal property")⟩
inductive Utility where | telecomLine | electricLine | theirSupport | other
  deriving DecidableEq
def utilities : Article "CA:6016.5" :=
  ⟨direct (fun p : Utility => p != .other) (fun _ => false)⟩
theorem unrelated_software (v : Product) (notCode : v.content ≠ .software) :
    digital v = false := by simp [digital,ready,notCode]

-- Amount for a single program. No maintenance contract, hardware sale,
-- equipment lease or mixed license. Electronic channel is entirely
-- remote without possession of any tangible media (Reg. 1502(f)).
def programBase (y : Nat) (v : Product) :=
  if v.qualifyingTransferOrRightForConsideration &&
    (v.access.carriedOnPhysicalStorage || (y ≥ 2027 && digital v)) then v.totalCents-custom v else 0
theorem before_operating_date (v : Product) (d : Nat) (old : d < 2027)
    (download : v.access.carriedOnPhysicalStorage = false) :
    programBase d v = 0 := by
  have no : ¬d ≥ 2027 := by omega
  simp [programBase,download,no]
end TaxLaw.Shops
