import TaxLaw.HorseTax
namespace TaxLaw.SpecialAssets
open SourceReading Procedure Merchants Lean
def localHome (first : Date) (converted permanent : Bool) :=
 !permanent && (first.stamp≥19800701 || converted)
def oldAccessoryShield (first : Date) (rent disprovedFee localBody affixed : Bool) :=
 first.stamp<19770101 && rent && !disprovedFee && !localBody && !affixed
def unitMarket (comparableWithAccessories : Nat) (rented : Bool) (site : Int) :=
 if rented then comparableWithAccessories else (comparableWithAccessories+site).toNat
inductive BasisEvent where
 | change | newPart | notCompleted | lateLicense | conversion | changeAfterSameYearConversion
 deriving Repr,ToJson,FromJson,DecidableEq
def valueDate (k : BasisEvent) (event lien : Date) : Date :=
 match k with
 | .notCompleted | .lateLicense | .conversion => lien
 | _ => event
def supplement (e : BasisEvent) := e==.change || e==.newPart
theorem after_conversion (d l : Date) :
 valueDate .changeAfterSameYearConversion d l=d ∧ supplement .changeAfterSameYearConversion=false := ⟨rfl,rfl⟩
def newlyCovered (substantialAddition majorRehab useChange timelyEquivalent timelyLicenseTaking : Bool)
 (part calamityExcess : Nat) :=
 if timelyLicenseTaking then 0 else if timelyEquivalent then calamityExcess
 else if substantialAddition || majorRehab || useChange then part else 0
def feeMatch (qualifies taking : Bool) (year eventFee previousFee : Nat) :=
 if qualifies then some (if taking then (year,eventFee) else (year-1,previousFee)) else none
structure Manufactured where
 firstNewSale : Date
 converted : Bool
 permanentReal : Bool
 dealerResaleAtBusiness : Bool
 verifiedOrdinary2025 : Bool
 base : California.Property.Base
 comparableWithAccessories : Nat
 rented : Bool
 separateSiteComponent : Int
 exemption : California.Property.Exemption
 total93Ppm : Nat
 order2152_5 : Bool
 deriving ToJson,FromJson,Repr
structure UnitBill where
 fullCashDollars : Nat
 factoredCents : Nat
 taxableCents : Nat
 taxCents : Nat
 inventoryExempt : Bool
 deriving ToJson,Repr,DecidableEq
def mobileBill (m : Manufactured) : UnitBill :=
 let cash := unitMarket m.comparableWithAccessories m.rented m.separateSiteComponent
 let f := California.Property.factoredCents m.base
 let assessed := min f (100*cash)
 let taxable := if m.dealerResaleAtBusiness then 0 else
    assessed-California.Property.exemptCents m.exemption assessed
 let tax := LevyAuthority.localCents m.order2152_5 (LevyAuthority.rollCents taxable m.total93Ppm)
 ⟨cash,f,taxable,tax,m.dealerResaleAtBusiness⟩
def mobile (m : Manufactured) : Except String UnitBill :=
 if !m.verifiedOrdinary2025 || !m.firstNewSale.valid || m.firstNewSale.stamp>20250101 ||
    !(localHome m.firstNewSale m.converted m.permanentReal) ||
    ((m.comparableWithAccessories:Int)+m.separateSiteComponent<0 && !m.rented) then
   .error "Confirm manufactured home status, appraisal, 100% ratio, local rate and 2025 annual basis."
 else .ok (mobileBill m)
theorem disregard_rented_site (m : Manufactured) (premium : Int) (r : m.rented=true) :
 mobileBill {m with separateSiteComponent:=premium}=mobileBill m := by
 simp [mobileBill,unitMarket,r]
theorem temporary_dealer (m : Manufactured) (h : m.dealerResaleAtBusiness=true) :
 (mobileBill m).taxCents=0 := by simp [mobileBill,h,LevyAuthority.localCents,LevyAuthority.rollCents]
theorem ceiling_cash (m : Manufactured) :
 (mobileBill m).taxableCents ≤ 100*(mobileBill m).fullCashDollars := by
 unfold mobileBill
 dsimp
 split <;> omega
def title : Article "CA:5800" :=
  ⟨CivicProperty.institution "The Manufactured Home Property Tax Law."⟩
def localProperty : Article "CA:5801" :=
  ⟨onFacts (fun q : Date × Bool × Bool =>
    let (first,requestedNotifiedConverted,permanentReal) := q
    localHome first requestedNotifiedConverted permanentReal)⟩
def newBasis : Article "CA:5802" :=
  ⟨onFacts (fun q : BasisEvent × Date × Date =>
    let (k,event,relevantLien) := q
    valueDate k event relevantLien)⟩
def market : Article "CA:5803" :=
  ⟨onFacts (fun q : Nat × Bool × Int =>
    let (homeAndAccessories,rented,siteIncrement) := q
    unitMarket homeAndAccessories rented siteIncrement)⟩
def homeBasis : Article "CA:5804" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (adjustedRetained,newConstruction) := q
    adjustedRetained+newConstruction)⟩
def accessory : Article "CA:5805" :=
  ⟨onFacts (fun q : Date × Bool × Bool × Bool × Bool =>
    let (first,rent,rebuttal,localBody,affixed) := q
    oldAccessoryShield first rent rebuttal localBody affixed)⟩
def generalRules : Article "CA:5810" :=
  ⟨onFacts (fun otherwiseProvided : Bool => !otherwiseProvided)⟩
def areaLevy : Article "CA:5811" :=
  ⟨onFacts mobile⟩
def enterBase : Article "CA:5812" :=
  ⟨onFacts (fun q : BasisEvent × Date =>
    let (k,event) := q
    if supplement k || k==BasisEvent.changeAfterSameYearConversion then some (event.year+1,supplement k) else none)⟩
def lowerOf : Article "CA:5813" :=
  ⟨onFacts (fun q : California.Property.Base × Nat × Bool =>
    let (base,marketNow,ongoingCalamity) := q
    (California.Property.assessedCents base marketNow, if ongoingCalamity then some marketNow else none))⟩
def ownership : Article "CA:5814" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (applicable60Through68,operative,purchaseOrChange) := q
    applicable60Through68 && operative && purchaseOrChange)⟩
def resale : Article "CA:5815" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (removed,dealerBusiness,resale,held,personal) := q
    removed && dealerBusiness && resale && held && personal)⟩
def replacement : Article "CA:5825" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Nat × Nat × Bool × Bool × Nat × Nat × Nat =>
    let (added,rehab,useChange,calamityShield,timelyTaking,part,excess,replacementFromFees,taking,year,eventFee,priorFee) := q
    (newlyCovered added rehab useChange calamityShield timelyTaking part excess, feeMatch replacementFromFees taking year eventFee priorFee))⟩
def twoInstallments : Article "CA:5830" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (onLand,unpaid,defaulted) := q
    (LevyAuthority.lienRoute onLand unpaid defaulted,2))⟩
def notifyBeforeRoll : Article "CA:5831" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (up,inflationOnly,ratioOnly) := q
    up && !inflationOnly && !ratioOnly)⟩
def clearanceTiming : Article "CA:5832" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Bool × Nat =>
    let (notEnrolledEscrow,liability,receivedWorkingDays,noResponse,daysAfterMail) := q
    (liability, !notEnrolledEscrow && receivedWorkingDays>5 && noResponse, !notEnrolledEscrow && daysAfterMail>30 && noResponse))⟩
def boardForms : Article "CA:5840" :=
  ⟨CivicProperty.institution "Adopt necessary rules and prepare forms for this part."⟩
def newTitles : Article "CA:5841" :=
  ⟨onFacts (fun registration : Date => months ⟨registration.year,1,31⟩ (registration.month-1))⟩
def exchange : Article "CA:5842" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (relevant,agencyPair) := q
    relevant && agencyPair)⟩
def leasedLot (premium : Int) (inventory : Bool) : Manufactured :=
 ⟨⟨1980,7,1⟩,false,false,inventory,true,.continuing 120000 0,
   96000,true,premium,.homeowner,10000,false⟩
end TaxLaw.SpecialAssets
