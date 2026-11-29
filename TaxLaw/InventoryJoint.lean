import TaxLaw.MuseumUse
namespace TaxLaw.Sections
open Lean
open California
structure StockGift where
  companyGift : Charity.CompanyGift
  priceCents : Nat
  purchasedOn : Date
  resaleCertificate : Bool
  earlierUse : List Event
  situs : Sales.Location
  doneeHere170b1A : Bool
  institution : Option Museum
  care : Care
  /-- Valid CA acquisition for resale with no intent to donate,
    seller donates nonfood ordinary resale inventory without partial
    interests, fees, later disposition, tax paid or other exceptions.
    Bases, COGS adjustments, receipt and Form 8283 (including higher
    value) verified. Earlier use and storage exclude all mixed uses. -/
  factsAndRecordsVerified : Bool
  /-- Adjustments for any use tax have already been made to
    costs and income. Absent confirmation, return use tax only. -/
  reconciledIfUseTax : Bool
  deriving Repr,ToJson,FromJson

structure GiftReturn where
  exemptDonee : Bool
  taxableFrom : Option Date
  useTax : Sales.Receipt
  qualifiedCare : Bool
  usHalfDollarsBeforeLimit : Nat
  caBeforeLimit : Nat
  income : Option Charity.CompanyReceipt
  deriving Repr,ToJson

def compatibleUse (e : Event) := match e.asUsed with
  | .kept | .nonresaleStorage | .ownUse => true
  | _ => false

def giftReturn (p : StockGift) : Except String GiftReturn := do
  let c := p.companyGift
  let [g] := c.contributions | throw "Single nonfood inventory contribution required"
  let .ordinary v u b := g.item | throw "Nonfood resale inventory required"
  let toWhom := recipient p.doneeHere170b1A p.institution
  let all := p.earlierUse ++ [⟨g.date,.given toWhom⟩]
  let days := p.purchasedOn :: all.map Event.onDate
  if !p.factsAndRecordsVerified || !(p.earlierUse.all compatibleUse) ||
     !days.all Date.valid2025 || !(days.map (·.stamp)).Pairwise (· ≤ ·) ||
      g.donorFund || g.forUse || p.priceCents == 0 ||
      (p.institution.any Museum.withinMuseumDisplayOnly && p.care.solelyIllNeedyOrInfants) then
    throw "Confirm inventory status, ordinary use, single CA location, dates, donee and full reporting with no overlapping COGS"
  let first := (firstTaxable p.resaleCertificate true all).map Event.onDate
  let bill ← Sales.compute ⟨first.getD g.date,p.situs,.taxableUse,p.priceCents,
    if first.isSome then .ordinary else .otherExemptionEstablished,0⟩
  let ordinary ← Charity.company c
  let extra := Charity.recordsSufficient false true g && enhancement170 p.care true true
  let d := if extra then Charity.enhancedTwice v u else 2 * Charity.counted false true c.us g
  let ca := if Charity.recordsSufficient true true g then Charity.stateCorporationProperty v b else 0
  let t : GiftReturn := ⟨Shops.eligibleDonee toWhom,first,bill,extra,d,ca,none⟩
  if bill.netCents > 0 && !p.reconciledIfUseTax then return t
  let us := Charity.companyAmounts ordinary.federalBase ((d+1)/2) c.priorFederal
  let tax ← Corp.calculate (Charity.applyCompany c.taxpayer us ordinary.contributions.california)
  let updated := {ordinary with
    contributions := { ordinary.contributions with federal := us }, corporation := tax}
  return { t with income := some updated }

def blankets (written prior : Bool) : StockGift :=
  let co := Charity.companySample false
  let g := Charity.sampleGift 1 (.ordinary 10000 4000 4000)
  let e : Event := ⟨⟨2025,7,22⟩,if prior then .nonresaleStorage else .kept⟩
  ⟨{co with contributions := [g]},400000,⟨2025,3,11⟩,true,[e],.verifiedAllIn 72500,
   true,none,⟨true,false,true,true,false,written,false,false,0⟩,true,false⟩
end TaxLaw.Sections
