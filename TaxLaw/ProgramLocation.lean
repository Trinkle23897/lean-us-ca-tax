import TaxLaw.ProgramPurchase
namespace TaxLaw.Shops
open Lean SourceReading
-- Synthetic in-state location keys. none is a confirmed absence,
-- never a missing factual investigation. All places are as of sale.
structure Addresses where
  billing : Option Nat
  delivery : Option Nat
  payment : Option Nat
  mail : Option Nat
  deriving Repr, ToJson, FromJson
def address (x : Addresses) := x.billing <|> x.delivery <|> x.payment <|> x.mail
structure Place where
  physicalInCA : Option Nat
  inPerson : Bool
  sellerLocationPermitRequired : Option Nat
  providedAnyUponSale : Bool
  currentInCA : Addresses
  latestEarlierInCA : Addresses
  goodFaithRecords : Bool
  actualUserHere : Option Nat
  exercisedAfterDays : Option Nat
  onlyDeployForUseElsewhere6052_6201_55 : Bool
  deriving Repr, ToJson, FromJson
def site (p : Product) (q : Place) :=
  if !digital p || p.access.carriedOnPhysicalStorage then q.physicalInCA
  else if q.inPerson then q.sellerLocationPermitRequired
  else if q.goodFaithRecords then
    address (if q.providedAnyUponSale then q.currentInCA else q.latestEarlierInCA)
  else none
def evidence90 (p : Product) (t : Place) :=
  digital p && (site p t).isNone && t.actualUserHere.isSome && t.exercisedAfterDays.any (· ≤ 90)
def oldSaleLocation : Article "CA:6010.5" := ⟨before27 Place.physicalInCA⟩
def newSaleLocation : Article "CA:6010.5" :=
  ⟨after27 (fun x : Product × Place => site x.1 x.2)⟩
def whereUsed : Article "CA:6010.5.1" :=
  ⟨after27 (fun x : Product × Place =>
    if digital x.1 then some (x.2.actualUserHere,evidence90 x.1 x.2) else none)⟩
def deployingSolelyOut : Article "CA:6009.5" :=
  ⟨after27 (fun x : Product × Place => digital x.1 && x.2.onlyDeployForUseElsewhere6052_6201_55)⟩
def useNew : Article "CA:6009" :=
  ⟨after27 (fun v : Product × Place × Movement =>
    let (p,q,x) := v
    actualUse {x with exerciseOwnerRightOrLesseePossession := x.exerciseOwnerRightOrLesseePossession ||
              (digital p && onLine p && q.actualUserHere.isSome)} false)⟩
theorem no_fallback (p : Product) (q : Place) (current : q.providedAnyUponSale)
    (earlier : Addresses) :
    site p {q with latestEarlierInCA := earlier} = site p q := by simp [site,current]
theorem no_server_location (p : Product) (q : Place) (d : digital p)
    (remote : p.access.carriedOnPhysicalStorage = false) (server : Option Nat) :
    site p {q with physicalInCA := server} = site p q := by simp [site,d,remote]

structure ProgramOrder where
  date : Date
  location2025 : California.Sales.Location
  product : Product
  placeForNewLawIllustration : Place
  ordinarySingleProductVerifiedChannelsNoOtherTPPAndNoAdjustments : Bool
  deriving Repr, ToJson, FromJson
structure Comparison where
  tax2025 : California.Sales.Receipt
  customExcludedCents : Nat
  digitalFrom2027 : Bool
  potentialBase2027Cents : Nat
  deemedPlace2027 : Option Nat
  presumedUseHere2027 : Bool
  deploymentOnlyException2027 : Bool
  deriving DecidableEq, Repr, ToJson
def programExample (x : ProgramOrder) : Except String Comparison := do
  let p := x.product
  let t := x.placeForNewLawIllustration
  let a := p.access
  if !x.ordinarySingleProductVerifiedChannelsNoOtherTPPAndNoAdjustments ||
      !p.qualifyingTransferOrRightForConsideration || !t.goodFaithRecords ||
      p.separatelyStatedSpecialModificationCents > p.totalCents ||
      (p.content != .software && (p.basicOperational || p.singleSpecialOrder ||
          p.separatelyStatedSpecialModificationCents > 0 || a.carriedOnPhysicalStorage)) ||
      (p.content == .software && !ready p && !p.singleSpecialOrder) ||
      ([a.carriedOnPhysicalStorage,a.obtainedElectronicallyUsable,a.vendorOrThirdPartyServerPaidAccess].count true != 1) ||
      (!t.providedAnyUponSale && (address t.currentInCA).isSome) ||
      (t.actualUserHere.isSome && t.exercisedAfterDays.isNone) ||
      (a.carriedOnPhysicalStorage && t.physicalInCA.isNone) then
    throw "Reconcile physical in-state sale, entirely electronic delivery, remote access, custom charges, addresses and first-use facts."
  let r ← California.Sales.compute ⟨x.date,x.location2025,.retailSale,programBase 2025 p,.ordinary,0⟩
  return ⟨r,custom p,digital p,programBase 2027 p,
          if digital p || a.carriedOnPhysicalStorage then site p t else none,evidence90 p t,
          digital p && t.onlyDeployForUseElsewhere6052_6201_55⟩
def software (drive : Bool) (days := 90) : ProgramOrder :=
  let blank := Addresses.mk none none none none
  ⟨⟨2025,8,1⟩,.verifiedCity "Los Angeles" "Los Angeles",
    ⟨.software,true,false,false,⟨drive,!drive,false⟩,true,300000,100000⟩,
    ⟨some 1,false,none,true,blank,{blank with billing := some 2},true,some 3,some days,false⟩,true⟩
def infrastructure : ProgramOrder :=
  let v := software false
  {v with product := {v.product with
    content := .ownSoftwareCloudInfrastructure, access := ⟨false,false,true⟩,
    separatelyStatedSpecialModificationCents := 0}}
end TaxLaw.Shops
