import TaxLaw.FactoryDwellingTransfers
import TaxLaw.MobileHomes
import TaxLaw.AmnestyApplications

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
def startsOn (active : Bool) (date : Date) : List (Norm RegionalEffect) :=
  [clause active False (.begins date)]
def dueOn (active : Bool) (date : Date) : List (Norm RegionalEffect) :=
  [clause active False (.deadline date)]

structure HomeTaxStatus where
  manufactured18007OrMobile18008 : Bool
  firstSoldNew : Date
  ownerRequested : Bool
  hcdNotified : Bool
  assessorNotified : Bool
  convertedToPart : Bool
  permanentFoundation18551 : Bool
  taxedAsOrdinaryRealty : Bool
  rentedSite : Bool
  installedAccessory18008_5 : Bool
  evidenceOutsideVehicleFee : Bool
  accessoryPermanent : Bool
  deriving Repr, ToJson, FromJson
def homeTaxElection (p : HomeTaxStatus) :=
  p.ownerRequested && p.hcdNotified && p.assessorNotified && p.convertedToPart
def permanentHomeRealty (p : HomeTaxStatus) :=
  p.permanentFoundation18551 && p.taxedAsOrdinaryRealty
def manufacturedSubject (p : HomeTaxStatus) :=
  p.manufactured18007OrMobile18008 && p.firstSoldNew.valid &&
    SpecialAssets.localHome p.firstSoldNew (homeTaxElection p) (permanentHomeRealty p)
def protectedAccessory (p : HomeTaxStatus) :=
  p.manufactured18007OrMobile18008 && p.firstSoldNew.valid && p.installedAccessory18008_5 &&
    SpecialAssets.oldAccessoryShield p.firstSoldNew p.rentedSite p.evidenceOutsideVehicleFee
      (manufacturedSubject p) p.accessoryPermanent
def homeTaxStatusRows (src : String) (p : HomeTaxStatus) : Plan RegionalEffect :=
  let unit := p.manufactured18007OrMobile18008 && p.firstSoldNew.valid
  let presumption := unit && p.installedAccessory18008_5 && p.rentedSite && p.firstSoldNew.stamp < 19770101
  let row := regionalRow
  let check := seek (!p.firstSoldNew.valid) "Check original sale date."
  if src == "5801" then ⟨src,[
    row (unit && (p.firstSoldNew.stamp ≥ 19800701 || homeTaxElection p))
      "Manufactured home for Parts 0.5, 1, 2 and this part, subject to permanent-foundation exception here." ++ check,
    row (unit && p.firstSoldNew.stamp ≥ 19800701) "New-sale date qualifies.",
    row (unit && homeTaxElection p) "Owner requested and both offices notified before conversion.",
    row (unit && permanentHomeRealty p) "Permanent foundation ordinary realty excluded from this part.",
    row (manufacturedSubject p) "Subject to this part despite other realty classifications."]⟩
  else ⟨src,[
    row (protectedAccessory p) "Accessory outside local property tax." ++ check,
    row (presumption && !p.evidenceOutsideVehicleFee) "Presume state license fee applied." ++
      row (presumption && p.evidenceOutsideVehicleFee) "Rebutted by evidence of exclusion from fee base or fee."]⟩
def earlyLocalHome : HomeTaxStatus :=
  ⟨true,⟨1976,12,31⟩,true,true,true,true,false,false,true,true,false,false⟩

structure MobileTitleChange where
  home : HomeTaxStatus
  effectiveFrom : Date
  effectiveUntil : Option Date
  event : Date
  present : Bool
  beneficial : Bool
  feeEquivalent : Bool
  specificallyIncluded : Bool
  specificallyExcluded : Bool
  consideration : Bool
  deriving Repr, ToJson, FromJson
def mobileInterestChanges (t : MobileTitleChange) :=
  manufacturedSubject t.home && t.event.stamp ≥ t.home.firstSoldNew.stamp &&
    withinProgram t.effectiveFrom (t.effectiveUntil.getD t.event) t.event &&
    !t.specificallyExcluded && (t.specificallyIncluded || (t.present && t.beneficial && t.feeEquivalent))
def homeTransferRows (src : String) (p : MobileTitleChange) : Plan RegionalEffect :=
  let change := mobileInterestChanges p
  ⟨src,[regionalRow change "Change in ownership." ++ regionalRow (change && p.consideration) "Purchase." ++
    seek (manufacturedSubject p.home && !withinProgram p.effectiveFrom (p.effectiveUntil.getD p.event) p.event)
      "Determine applicable §§60–68 provisions operative on transfer date.",
    regionalRow (manufacturedSubject p.home) "Within real property for §§60–68."]⟩
def convertedSale : MobileTitleChange :=
  ⟨earlyLocalHome,⟨1999,1,1⟩,none,⟨2025,8,10⟩,true,true,true,false,false,true⟩

inductive HomeEntry where
  | transfer (t : MobileTitleChange) (precedingConversion18119 : Option Date)
  | completion (day : Date)
  | inProgress | delinquentLicense | conversion18119
  deriving Repr, ToJson, FromJson
structure HomeRollEvent where
  event : HomeEntry
  firstEnrollmentOrProgressLien : Date
  eventCashCents : Nat
  lienCashCents : Nat
  deriving Repr, ToJson, FromJson
def homeBasisEvent (p : HomeRollEvent) : Option (SpecialAssets.BasisEvent × Date) := do
  let lien := p.firstEnrollmentOrProgressLien
  let (kind,day) ← match p.event with
    | .transfer t prep => do
      guard (mobileInterestChanges t && prep.all (withinProgram t.home.firstSoldNew t.event))
      let same := prep.any (fun d => d.year == t.event.year)
      return (if same then .changeAfterSameYearConversion else .change,t.event)
    | .completion d => some (.newPart,d)
    | .inProgress => some (.notCompleted,lien)
    | .delinquentLicense => some (.lateLicense,lien)
    | .conversion18119 => some (.conversion,lien)
  guard (day.valid && day.year ≥ 1999)
  return (kind,SpecialAssets.valueDate kind day lien)
def homeEntryDate (p : HomeRollEvent) : Option Date := do
  let (kind,d) ← homeBasisEvent p
  if SpecialAssets.supplement kind || kind == .changeAfterSameYearConversion then
    return ⟨d.year+1,1,1⟩
  guard (d.month == 1 && d.day == 1)
  return d
def homeBasisRows (src : String) (p : HomeRollEvent) : Plan RegionalEffect :=
  let posted := homeEntryDate p
  let old := p.firstEnrollmentOrProgressLien
  let (e,asOf) := (homeBasisEvent p).getD (.notCompleted,old)
  let ok := posted.isSome
  let entry := posted.getD old
  let check := seek (!ok) "Check qualifying event, date and first enrolled fiscal year. January 1 liens from 1999."
  let supplement := SpecialAssets.supplement e
  let same := e == .changeAfterSameYearConversion
  let exception := e == .conversion || same
  let a := if supplement || same then p.eventCashCents else p.lienCashCents
  let amount := fun (affected : Bool) => startsOn (ok && affected) asOf ++ regionalAmount (ok && affected) a
  let skip := regionalRow (ok && exception) "No §75.5 supplemental assessment by reason of this event."
  if src == "5802" then ⟨src,[
    amount (supplement || e == .notCompleted) ++ check,amount (e == .lateLicense),
    amount (e == .conversion) ++ regionalRow (ok && e == .conversion) "Conversion alone exempt from supplement.",
    amount same ++ startsOn (ok && same) entry ++ regionalRow (ok && same) "Same-year change exempt from supplement.",
    startsOn true ⟨1999,1,1⟩]⟩
  else ⟨src,[
    startsOn ok entry ++ regionalAmount ok a ++ check,
    regionalRow (ok && supplement) "Subject to §75.5 supplemental assessment." ++ skip]⟩
def homeAfterElection : HomeRollEvent :=
  ⟨.transfer convertedSale (some ⟨2025,1,5⟩),⟨2026,1,1⟩,12500000,12300000⟩

structure HomeAppraisal where
  comparableEquippedInstalled : Nat
  accessorySoldTogether18008_5 : Nat
  exemptContentIncludedArtXIII3m : Nat
  rentedSite : Bool
  incrementalSite : Int
  considered401_5CostsOrRecognizedGuide : Bool
  deriving Repr, ToJson, FromJson
def assessedHomeCash (p : HomeAppraisal) : Option Nat := do
  let value := p.comparableEquippedInstalled + p.accessorySoldTogether18008_5
  guard (p.exemptContentIncludedArtXIII3m ≤ value)
  let net := value - p.exemptContentIncludedArtXIII3m
  guard (if p.rentedSite then p.considered401_5CostsOrRecognizedGuide else (net : Int)+p.incrementalSite ≥ 0)
  return SpecialAssets.unitMarket net p.rentedSite p.incrementalSite
def homeCashRows (src : String) (p : HomeAppraisal) : Plan RegionalEffect :=
  let v := assessedHomeCash p
  ⟨src,[regionalAmount v.isSome (v.getD 0) ++
    seek v.isNone "Check §110 comparable, accessories, included exempt value and consideration of cost or guide data.",
    regionalRow p.rentedSite "Disregard rented-site differential, considering §401.5 costs or recognized prices among relevant factors."]⟩
def rentalAppraisal : HomeAppraisal := ⟨10500000,300000,100000,true,700000,true⟩

/-- Signed parts per million in chronological order. Retain exact fractions
    before any externally prescribed roll rounding. -/
def factorLimit (amount : Rat) (changePPM : Int) :=
  amount * ((1000000 + min 20000 changePPM : Int) : Rat) / 1000000
structure MobileAnnualValue where
  baseLienYear : Nat
  currentLienYear : Nat
  baseCents : Nat
  annualChangesPPM : List Int
  lienCashWithDeclines : HomeAppraisal
  calamityDamage : Bool
  repairedRestoredOrRebuilt : Bool
  otherBasisRequired : Bool
  deriving Repr, ToJson, FromJson
def adjustedMobileBase (p : MobileAnnualValue) : Option Rat := do
  guard (p.baseLienYear < p.currentLienYear &&
    p.annualChangesPPM.length == p.currentLienYear - p.baseLienYear &&
    p.annualChangesPPM.all (· ≥ -1000000))
  return p.annualChangesPPM.foldl factorLimit p.baseCents
def yearlyHomeRows (src : String) (p : MobileAnnualValue) : Plan RegionalEffect :=
  let inflated := adjustedMobileBase p
  let cash := assessedHomeCash p.lienCashWithDeclines
  let both := inflated.isSome && cash.isSome
  let temp := p.calamityDamage && !p.repairedRestoredOrRebuilt && !p.otherBasisRequired
  ⟨src,[measured both (min (inflated.getD 0) ((cash.getD 0 : Nat) : Rat)) ++
      seek (!both) "Supply applicable base, §51 changes for each succeeding lien and §5803 cash value.",
    measured inflated.isSome (inflated.getD 0),regionalAmount cash.isSome (cash.getD 0),
    regionalRow temp "Use damaged or destroyed cash value as temporary base until repair, restoration, reconstruction or required new basis." ++
      regionalAmount (temp && cash.isSome) (cash.getD 0)]⟩
def deflatedHome : MobileAnnualValue :=
  ⟨2023,2025,10000000,[31000,-10000],rentalAppraisal,false,false,false⟩
theorem conversion_and_lien :
    protectedAccessory {earlyLocalHome with convertedToPart := false} ∧
    !protectedAccessory earlyLocalHome ∧
    !manufacturedSubject {earlyLocalHome with permanentFoundation18551 := true,taxedAsOrdinaryRealty := true} ∧
    homeBasisEvent homeAfterElection = some (.changeAfterSameYearConversion,convertedSale.event) ∧
    homeEntryDate homeAfterElection = some ⟨2026,1,1⟩ ∧
    homeBasisEvent {homeAfterElection with event := .transfer convertedSale (some ⟨2024,12,31⟩)} =
      some (.change,convertedSale.event) := by decide +kernel
theorem cap_and_market :
    adjustedMobileBase deflatedHome = some 10098000 ∧
    assessedHomeCash rentalAppraisal = some 10700000 ∧
    assessedHomeCash {rentalAppraisal with rentedSite := false} = some 11400000 := by decide +kernel
end TaxLaw.StateProcedureLaw
