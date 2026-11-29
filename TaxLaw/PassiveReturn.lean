import TaxLaw.PassiveTransfers
import TaxLaw.LossResident

namespace TaxLaw.Passive
open Lean

/-! The automatic return concerns separately grouped, directly owned
    or pass-through REALTY trade losses. Positive years, former
    passive loss in a newly nonpassive activity, recapture, and
    differently qualified suspended vintages require another review.
    Four sets of amounts distinguish regular and minimum tax. -/
structure Book where
  basisAndRisk : OwnerYear
  /-- All carried losses here have passed both limits. -/
  oldPassive : Nat
  allOldYearsActive : Bool
  deriving Repr, ToJson, FromJson

structure Place where
  key : Nat
  customerUse : Use
  efforts : Work
  lowestOwnershipIncludingSpouse : Nat
  bonaFideManagement : Bool
  us : Book
  ca : Book
  usAlt : Book
  caAlt : Book
  placedYear : Nat
  passThroughAcquisitionYear : Option Nat
  deriving Repr, ToJson, FromJson

structure RentInput where
  joint : Bool
  age : Nat
  spouseAge : Option Nat
  wages : Nat
  profession : Profession
  spouse : Profession
  places : List Place
  calAggregateBusinessGross : Nat
  /-- Separate activities, no personal use, all ordinary trade
      losses. No SE earnings, other AMT, prior §461 or §172,
      PTP, disposals, or amounts needing another Schedule.
      Cash wages from one earner/employer, standard deductions,
      US citizen CA residents, no dependents, no special credits. -/
  factsAndFourSeparateLedgersConfirmed : Bool
  deriving Repr, ToJson, FromJson

def page (ca alt : Bool) (p : Place) :=
  if ca then (if alt then p.caAlt else p.ca) else (if alt then p.usAlt else p.us)

def isActive (p : Place) :=
  active p.lowestOwnershipIncludingSpouse p.bonaFideManagement p.efforts.limitedPartnershipOnly false

structure Split where
  key : Nat
  admitted : Limited
  classifiedRental : Bool
  material : Bool
  reclassifiedProfessionalLoss : Bool
  nonpassive : Int
  passive : PassiveItem
  deriving Repr, DecidableEq, ToJson

def divide (pro : Bool) (p : Place) (y : Book) : Split :=
  let v := limit y.basisAndRisk
  let rentalRule := rental p.customerUse
  let mat := participates p.efforts
  let held := isPassive rentalRule true pro mat
  ⟨p.key,v,rentalRule,mat,rentalRule && !held,
    if held then 0 else v.afterRisk,
    ⟨p.key, held && rentalRule && isActive p,
     (if held then v.afterRisk else 0)-y.oldPassive⟩⟩

theorem each_tier_once (pro : Bool) (p : Place) (y : Book) :
    let x := y.basisAndRisk
    let r := divide pro p y
    r.nonpassive + r.passive.profitOrLossAfterPrior =
      x.currentNet - x.basisHeld - x.riskHeld - y.oldPassive +
        r.admitted.basisSuspended + r.admitted.riskSuspended := by
  have h := (risk_reconciliation y.basisAndRisk).1
  simp only [divide]; split <;> omega

def sameYears (pro : Bool) (p : Place) (y : Book) :=
  let rent := rental p.customerUse
  y.basisAndRisk.currentNet ≤ 0 && (limit y.basisAndRisk).includeNowAndDeductNext == 0 &&
    (y.oldPassive == 0 || (isPassive rent true pro (participates p.efforts) &&
      (!(rent && isActive p) || y.allOldYearsActive)))

def validProfession (p : Profession) :=
  p.nonemployeeMaterialRealty+p.employedInMaterialRealty ≤ p.allServiceMinutes &&
    p.eachIncludedEmployerOwnershipBps ≤ 10000

def modernRealty (service : Nat) (acquired : Option Nat) :=
  1987 ≤ service || acquired.any (· ≥ 1987)

theorem new_owner :
    modernRealty 1986 none = false ∧
      modernRealty 1986 (some 1987) = true := by decide

def verified (x : RentInput) :=
  let pro := professional false x.joint x.profession x.spouse
  x.factsAndFourSeparateLedgersConfirmed &&
    25 ≤ x.age && x.age < 65 && x.joint == x.spouseAge.isSome &&
    !x.spouseAge.any (fun n => n < 25 || 65 ≤ n) &&
    (x.joint || x.spouse.allServiceMinutes == 0) && x.wages ≥ 40000 &&
    validProfession x.profession && validProfession x.spouse &&
    !x.places.isEmpty && (x.places.map Place.key).eraseDups.length == x.places.length &&
    (x.places.map (fun p => p.efforts.minutes)).sum ≤ x.profession.allServiceMinutes &&
    (x.places.map (fun p => p.efforts.spouse)).sum ≤ x.spouse.allServiceMinutes &&
    x.places.all (fun p =>
      0 < p.placedYear && p.placedYear ≤ 2025 &&
      !p.passThroughAcquisitionYear.any (fun y => y == 0 || y > 2025) &&
      modernRealty p.placedYear p.passThroughAcquisitionYear &&
      [p.us,p.usAlt,p.ca,p.caAlt].all (fun a => a.basisAndRisk.riskTestApplies) &&
      0 < p.customerUse.den && p.customerUse.den ≤ p.customerUse.num &&
      p.lowestOwnershipIncludingSpouse ≤ 10000 && !p.efforts.specialFarming2032A &&
      p.efforts.managementMinutes ≤ combined p.efforts &&
      sameYears pro p p.us && sameYears pro p p.usAlt &&
      sameYears false p p.ca && sameYears false p p.caAlt)

def splits (x : RentInput) (ca alt : Bool) :=
  x.places.map (fun p => divide (professional ca x.joint x.profession x.spouse) p (page ca alt p))

/-- Both states use federal MAGI (3801, line 6). Reclassified
    §469(c)(7) rental loss is disregarded. A trade already outside
    the rental definition stays in MAGI if nonpassive. -/
def phaseIncome (x : RentInput) (alt : Bool) : Nat :=
  (x.wages + ((splits x false alt).map (fun z =>
    if z.reclassifiedProfessionalLoss then 0 else z.nonpassive)).sum).toNat

structure Year where
  realEstateProfessional : Bool
  modifiedGross : Nat
  rows : List Split
  worksheet : Pool
  ordinary : Int
  deriving Repr, DecidableEq, ToJson

def annual (x : RentInput) (ca alt : Bool) : Year :=
  let rows := splits x ca alt
  let magi := phaseIncome x alt
  let z := allocate .ordinary magi (rows.map Split.passive)
  ⟨professional ca x.joint x.profession x.spouse,magi,rows,z,
   z.result.netAllowed+(rows.map Split.nonpassive).sum⟩

theorem same_phase_different_status (x : RentInput) (alt : Bool) :
    (annual x true alt).realEstateProfessional = false ∧
      (annual x true alt).modifiedGross = (annual x false alt).modifiedGross := by
  simp [annual,professional]

structure Answer where
  federal : Year
  state : Year
  usAlternative : Year
  caAlternative : Year
  caBusinessAdjustmentsOmitted : Bool
  owner : Personal.Output
  deriving Repr, ToJson

def combine (x : RentInput) : Except String Answer := do
  if !verified x then throw "Review the household, activity years, hours, participation and four loss ledgers"
  let us := annual x false false
  let ca := annual x true false
  let ua := annual x false true
  let small := x.calAggregateBusinessGross < 1000000
  let sa := if small then ca else annual x true true
  if [us,ca,ua,sa].any (fun y => y.ordinary > 0 ||
       (-y.ordinary).toNat > min x.wages (Loss.threshold x.joint)) then
    throw "Review net earnings, §461(l), §172 and the MAGI calculation"
  let home := {Loss.zero with
                 joint := x.joint, age := x.age, spouseAge := x.spouseAge,
                 wagesOneEarner := x.wages, caAggregateGross := x.calAggregateBusinessGross}
  let sales ← Personal.calculate (Loss.simpleReturn home us.ordinary ca.ordinary ua.ordinary sa.ordinary)
  return ⟨us,ca,ua,sa,small,sales⟩

theorem unconfirmed (x : RentInput) (h : verified x = false) :
    (combine x).toOption = none := by simp [combine,h]; rfl

def samplePlace (y : OwnerYear) : Place :=
  let book : Book := ⟨y,0,true⟩
  ⟨1,rent 225,work 31000 0,10000,true,book,book,book,book,2018,some 2018⟩

def sample (minutes : Nat) : RentInput :=
  ⟨true,40,some 38,175000,⟨80000,minutes,0,0⟩,⟨112000,0,0,0⟩,
    [samplePlace (normal (-35000))],70000,true⟩

def duration (days : Nat) : RentInput :=
  {sample 35000 with places := [{samplePlace (normal (-35000)) with customerUse := rent days}]}

def propertyShare (bps : Nat) : RentInput :=
  {sample 35000 with wages := 120000, places :=
    [{samplePlace (normal (-25000)) with lowestOwnershipIncludingSpouse := bps}]}

def borrowCase (fromSeller : Bool) : RentInput :=
  let debt : Borrowing := ⟨16000,true,true,true,false,
    ⟨false,true,false,false,fromSeller,false⟩,0,0,false,false,0⟩
  let year := {normal (-45000) with
                basisRoom := some 35000, moneyAndAdjustedPropertyNetAtStart := 2000, newFunds := [debt]}
  {sample 35000 with wages := 120000, places := [samplePlace year]}

def twoSites (allQualify : Bool) : RentInput :=
  let q := samplePlace (normal (-17816))
  let p := {samplePlace (normal (-23100)) with
                key := 2, efforts := work 2200 0, bonaFideManagement := allQualify}
  {sample 34000 with wages := 100000, places := [q,p], calAggregateBusinessGross := 140000}

/-- The deduction this year may be identical while the federal
    suspended loss for AMT differs by the depreciation adjustment. -/
def minimumExample (hasAdjustment : Bool) : RentInput :=
  let p := samplePlace (normal (-4125))
  let alt := if hasAdjustment then {p.us with basisAndRisk := normal (-3400)} else p.us
  {sample 35000 with places := [{p with usAlt := alt}]}

end TaxLaw.Passive
