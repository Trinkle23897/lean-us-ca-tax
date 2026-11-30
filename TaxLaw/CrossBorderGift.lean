import TaxLaw.TrustBeneficiaryTax
import TaxLaw.FamilyGifts

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open California (Date)

inductive GivenProperty where
  | tangible | intangible | domesticShares | domesticPrivateDebt | governmentDebt | foreignShares
  deriving DecidableEq, Repr, ToJson, FromJson

/-- Location and valuation refer to the date a completed interest was
transferred. Status under the former §877(b) regime is year-specific. -/
structure GiftSitus where
  individual : Bool
  citizenOrDomiciliary : Bool
  possessionResidentCitizen : Bool := false
  solelyPossessionCitizenship : Bool := false
  ownedAtTransfer : GivenProperty
  here : Bool
  political527Use : Bool := false
  exempt501c456Use : Bool := false
  whenGiven : Date
  former877b : Bool := false
  departure : Option Date := none
  actualVotesBP : Nat := 0
  attributedVotesBP : Nat := 0
  attributedValueBP : Nat := 0
  usCorporateAssets : Nat := 0
  allCorporateAssets : Nat := 0
  value : Nat
  price : Nat := 0
  solelyBy877TaxCents : Nat := 0
  foreignPaidOnSameGiftCents : Nat := 0
  deriving Repr, ToJson, FromJson

namespace GiftSitus
def domestic (x : GiftSitus) :=
  if x.possessionResidentCitizen then !x.solelyPossessionCitizenship else x.citizenOrDomiciliary
def legacy (x : GiftSitus) :=
  !x.domestic && x.former877b && x.departure.any (fun d=> d.valid && d.stamp<20080617 &&
    d.stamp≤x.whenGiven.stamp && x.whenGiven.year≤d.year+10)
def control (x : GiftSitus) :=
  x.ownedAtTransfer== .foreignShares && x.actualVotesBP≥1000 &&
    (x.attributedVotesBP>5000 || x.attributedValueBP>5000)
def lookThrough (x : GiftSitus) := x.legacy && x.control
def issuedHere (x : GiftSitus) :=
  x.ownedAtTransfer== .domesticShares || x.ownedAtTransfer== .domesticPrivateDebt || x.ownedAtTransfer== .governmentDebt
def jurisdiction (x : GiftSitus) : Succession.GiftScope :=
  ⟨x.individual,!x.domestic,x.legacy,x.ownedAtTransfer != .tangible,x.here || x.lookThrough,
    x.issuedHere,x.political527Use || x.exempt501c456Use⟩
def covered (x : GiftSitus) := Succession.reaches x.jurisdiction
def valueGiven (x : GiftSitus) : Option Nat := do
  guard (x.whenGiven.valid && (!x.former877b || x.legacy))
  if !x.covered then return 0
  if x.lookThrough then
    guard (0<x.allCorporateAssets && x.usCorporateAssets≤x.allCorporateAssets &&
      x.actualVotesBP≤x.attributedVotesBP && x.attributedVotesBP≤10000 && x.attributedValueBP≤10000)
    return DRD.ratio x.usCorporateAssets x.allCorporateAssets x.value - x.price
  return x.value-x.price
def taxCredit (x : GiftSitus) :=
  if x.legacy && x.jurisdiction.intangible && x.valueGiven.getD 0>0 then
    min x.solelyBy877TaxCents x.foreignPaidOnSameGiftCents else 0
def entryRows (x : GiftSitus) : List EstimateLine :=
  let t := metTest
  let f := x.lookThrough
  [knownDollars x.valueGiven,t (!x.domestic && x.jurisdiction.intangible && !x.legacy),
   t x.legacy,installmentLine true x.taxCredit,t x.political527Use,t f,t f,knownDollars x.valueGiven,
   t x.control,t (x.actualVotesBP≥1000),t (x.attributedVotesBP>5000 || x.attributedValueBP>5000),
   t (x.attributedVotesBP>5000),t (x.attributedValueBP>5000),
   rateAtRow (f && x.valueGiven.isSome) x.usCorporateAssets x.allCorporateAssets,
   baseLine f x.usCorporateAssets,baseLine f x.allCorporateAssets,t x.exempt501c456Use,
   t (x.possessionResidentCitizen && x.domestic),t (x.possessionResidentCitizen && !x.domestic),
   numbers true 1015,numbers (!x.domestic) 2511]
def scopeRows (x : GiftSitus) : List EstimateLine :=
  let deemed := fun (p : GivenProperty)=>metTest (x.legacy && x.ownedAtTransfer==p)
  [metTest x.covered ++ knownDollars x.valueGiven,metTest x.legacy,deemed .domesticShares,
   metTest (x.legacy && x.issuedHere && x.ownedAtTransfer != .domesticShares),
   deemed .domesticPrivateDebt,deemed .governmentDebt,metTest (x.legacy && x.issuedHere)]
def valueRows (x : GiftSitus) : List EstimateLine :=
  [quarterDate x.whenGiven.valid x.whenGiven ++ baseLine x.whenGiven.valid x.value,
   knownDollars x.valueGiven,numbers true 7517]
end GiftSitus

def foreignDonor (p : GivenProperty) : GiftSitus :=
  { individual:=true,citizenOrDomiciliary:=false,ownedAtTransfer:=p,here:=true,
    whenGiven:=⟨2025,11,17⟩,value:=100000,price:=20000 }

def formerHolder (votes : Nat) : GiftSitus :=
  { foreignDonor .foreignShares with
    whenGiven:=⟨2012,11,17⟩,departure:=some ⟨2007,4,1⟩,former877b:=true,here:=false,
    actualVotesBP:=1000,attributedVotesBP:=votes,usCorporateAssets:=30,allCorporateAssets:=100,price:=0 }

theorem gift_location_depends_on_property :
    (foreignDonor .domesticShares).valueGiven=some 0 ∧
    (foreignDonor .tangible).valueGiven=some 80000 ∧
    (formerHolder 5000).valueGiven=some 0 ∧
    (formerHolder 5001).valueGiven=some 30000 := by decide +kernel

structure GiftSigners where
  marriedBothDomesticNoRemarriage : Bool
  bothConsentedToEntireYear : Bool
  whenConsent : Date
  firstReturn : Option Date
  eitherDeficiencyNotice : Option Date
  revoked : Option Date
  deriving Repr, ToJson, FromJson

namespace GiftSigners
def cutoff (year : Nat) : Date := ⟨year+1,4,15⟩
def signatures (x : GiftSigners) (year : Nat) : Succession.Signatures :=
  let c := x.whenConsent
  let a := (cutoff year).stamp
  ⟨x.marriedBothDomesticNoRemarriage,x.bothConsentedToEntireYear,
   c.valid && year<c.year && x.eitherDeficiencyNotice.all (fun d=>d.valid && c.stamp<d.stamp),
   c.stamp≤a,x.firstReturn.all (fun d=>d.valid && c.stamp≤d.stamp),
   x.revoked.any (fun d=>d.valid && c.stamp≤d.stamp && d.stamp≤a)⟩
end GiftSigners

def signTogether (day : Nat) : GiftSigners :=
  ⟨true,true,⟨2026,4,day⟩,some ⟨2026,4,10⟩,none,none⟩
theorem consent_after_early_return :
    Succession.splitConsent ((signTogether 15).signatures 2025)=true ∧
    Succession.splitConsent ((signTogether 16).signatures 2025)=false ∧
    Succession.splitConsent (({signTogether 16 with firstReturn:=none} : GiftSigners).signatures 2025)=true :=
  by decide +kernel

end TaxLaw.IncomeDeductionsLaw
