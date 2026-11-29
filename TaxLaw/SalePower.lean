import TaxLaw.AbstractRedemption
import TaxLaw.DistrictAction
namespace TaxLaw.DefaultSale
open SourceReading Procedure Merchants Lean
abbrev Moment := Secured.Moment
structure HousingRequest where
 authorizedRequester : Bool
 delinquentAtLeast3 : Bool
 directlyHousesLowIncome : Bool
 ownerPrincipalHome : Bool
 formalResolutionWithBenefit : Bool
 planShowsUseAndService : Bool
 deriving Repr,ToJson,FromJson
def housing (x : HousingRequest) :=
 x.authorizedRequester && x.delinquentAtLeast3 && x.directlyHousesLowIncome &&
 !x.ownerPrincipalHome && x.formalResolutionWithBenefit && x.planShowsUseAndService
theorem owner_not_accelerated (x : HousingRequest) (h : x.ownerPrincipalHome=true) :
 housing x=false := by simp [housing,h]
def restriction (nonprofitBought singleForLowIncomeOccupier equityDeed : Bool) : Option String :=
 if !nonprofitBought then none else
 if singleForLowIncomeOccupier && equityDeed then some "share equity on resale"
 else some "restrict to low-income housing for at least 30 years"
def recap (initial resale price assistance appreciation : Nat) : Option Nat := do
 let use := min initial resale
 if use+assistance<price then none else
 let subsidy := use+assistance-price
 -- Use the amount at initial sale as the statutory proportion denominator.
 let gain ← OwnerRedemption.allocated appreciation subsidy initial
 return subsidy+gain
structure Parcel where
 defaulted : Date
 proposal : Date
 dwellingOrLandWithConstructedUnit : Bool
 intendedOrUsedPermanentOrZonedResidence : Bool
 usedAndZonedCommercialAgriculture : Bool
 ordinanceFiveYears : Bool
 validNuisanceLienRequest : Bool
 housingRequest : Option HousingRequest
 vacantDevelopedResidential : Bool
 unrepairedDeclaredAreaDisaster : Option Date
 currentProtectedInstallmentPlan : Bool
 redeemedOrOtherLegalBar : Bool
 allOtherStaysAndDatesResolved : Bool
 deriving Repr,ToJson,FromJson
def commercial (p : Parcel) :=
 !(p.dwellingOrLandWithConstructedUnit && p.intendedOrUsedPermanentOrZonedResidence ||
   p.usedAndZonedCommercialAgriculture)
def ordinaryYears (p : Parcel) :=
 if commercial p && !p.ordinanceFiveYears then 3 else 5
def blocked (p : Parcel) := p.currentProtectedInstallmentPlan || p.redeemedOrOtherLegalBar
def oldEnough (p : Parcel) (n : Nat) : Bool :=
 (months p.defaulted (n*12)).stamp ≤ p.proposal.stamp
def regular (p : Parcel) :=
 !blocked p && oldEnough p (ordinaryYears p) &&
 !(ordinaryYears p==5 && p.unrepairedDeclaredAreaDisaster.isSome)
def fast (p : Parcel) :=
 !blocked p && oldEnough p 3 && (p.validNuisanceLienRequest || p.housingRequest.any housing)
theorem protected_not_for_sale (p : Parcel) (h : p.currentProtectedInstallmentPlan=true) :
 regular p=false ∧ fast p=false := by simp [regular,fast,blocked,h]
structure Powers where
 ordinaryYears : Nat
 statutoryOrdinaryPower : Bool
 acceleratedPower : Bool
 includeNextAuction : Bool
 specialCommercialMail : Bool
 acceleratedVacancyNotice : Bool
 deriving Repr,ToJson,DecidableEq
def capacity (p : Parcel) : Except String Powers := do
 if !p.allOtherStaysAndDatesResolved || !p.defaulted.valid || !p.proposal.valid ||
   p.defaulted.year<2005 || p.proposal.year != 2025 || p.defaulted.stamp>p.proposal.stamp then
     throw "Confirm tax default, classification and all bars including stays."
 if let some d := p.unrepairedDeclaredAreaDisaster then
   if !d.valid || d.stamp>p.proposal.stamp || (months d 60).stamp≤p.proposal.stamp ||
      fast p || ordinaryYears p != 5 then
      throw "Review how tolling interacts with acceleration or resumes after disaster."
 return ⟨ordinaryYears p,regular p,fast p,fast p && p.housingRequest.any housing,
      regular p && commercial p && !oldEnough p 5,fast p && p.vacantDevelopedResidential⟩
def noticeWindow (low high : Nat) (sent event : Date) :=
 sent.stamp≤event.stamp && civilDay sent+low≤civilDay event && civilDay event≤civilDay sent+high
def hasPower : Article "CA:3691" :=
  ⟨onFacts capacity⟩
def createNotice : Article "CA:3691.1" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (attaches,bankruptcy) := q
    (attaches,0,attaches && bankruptcy))⟩
def noticeAmount : Article "CA:3691.2" :=
  ⟨onFacts (fun q : Bool × Nat × Nat =>
    let (partialCancelRedemptionOrCorrection,original,balance) := q
    if partialCancelRedemptionOrCorrection then balance else original)⟩
def descriptionBy : Article "CA:3691.3" :=
  ⟨onFacts (fun year : Nat => California.Date.mk year 6 15)⟩
def recordation : Article "CA:3691.4" :=
  ⟨CivicProperty.institution "Record free with county recorder, then forward to collector."⟩
def fileTrack : Article "CA:3691.5" :=
  ⟨CivicProperty.institution "Collector files and records subsequent disposition."⟩
def reportAll : Article "CA:3691.6" :=
  ⟨onFacts (fun q : Bool × List String =>
    let (controllerRequests,dispositions) := q
    if controllerRequests then some dispositions else none)⟩
def acceleratedHousing : Article "CA:3692.4" :=
  ⟨onFacts (fun q : HousingRequest × Bool × Bool × Bool =>
    let (request,nonprofit,singleForOccupier,equity) := q
    if housing request then some (true,restriction nonprofit singleForOccupier equity) else none)⟩
end TaxLaw.DefaultSale
