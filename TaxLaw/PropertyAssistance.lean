import TaxLaw.PropertyIncome

namespace TaxLaw.Postponement
open SourceReading Lean
open California (Date)

inductive Ownership where
  | soleOrShared | buyerInPossession | lifeEstate | remainderOrReversion | seller
  | trust62d | registeredManufactured | possessory | housingShares | none
  deriving DecidableEq, ToJson, FromJson, Repr

def ownsForAssistance (documentRecorded : Bool) : Ownership → Bool
  | .soleOrShared | .lifeEstate | .trust62d | .registeredManufactured => documentRecorded
  | .buyerInPossession | .housingShares | .possessory => true
  | _ => false

structure DwellingPlace where
  principalCA : Bool
  typeQualifiesIncludingNecessaryLand : Bool
  floatingHome : Bool
  interest : Ownership
  recorded : Bool
  nonprofitAssociationMemberRequiredShareOrTaxDueByLaw : Bool

def property (x : DwellingPlace) := x.principalCA && (x.typeQualifiesIncludingNecessaryLand || x.floatingHome) &&
  (ownsForAssistance x.recorded x.interest || x.nonprofitAssociationMemberRequiredShareOrTaxDueByLaw)

def assistedHome : Article "CA:20508" := ⟨applyAll property⟩
def floats : Article "CA:20508.1" := ⟨direct DwellingPlace.floatingHome
    (fun x => property {x with typeQualifiesIncludingNecessaryLand := true})⟩

structure Let where
  principalCA : Bool
  dwellingRentedOccupied : Bool
  mobileLicensedOnOwnedOrRentedLand : Bool
  exemptFromPropertyTax : Bool
  possessoryTaxOrSubstantialEquivalentPaid : Bool

def premises (x : Let) :=
  x.principalCA && (x.dwellingRentedOccupied || x.mobileLicensedOnOwnedOrRentedLand) &&
    (!x.exemptFromPropertyTax || x.possessoryTaxOrSubstantialEquivalentPaid)

def rentalPlace : Article "CA:20509" := ⟨applyAll premises⟩

def monthlyRent (armsLength : Bool) (occupancy contractedUtilities : Nat) : Option Nat :=
  let money := occupancy+contractedUtilities
  if armsLength && money ≥ 5000 then some money else none

def rentalPayment : Article "CA:20510" := ⟨applyAll
  (fun z : Bool × Nat × Nat => monthlyRent z.1 z.2.1 z.2.2)⟩

inductive Relationship where
  | spouse | parentOfEither | childOfEither | grandchildOfEither | spouseOfOneListed | other
  deriving Repr, DecidableEq, FromJson, ToJson

def family (r : Relationship) := r != .other

structure Coowner where
  share : Nat
  household : Bool
  relationship : Relationship
  eligibleToPostpone : Bool
  deriving Repr, FromJson, ToJson

def eligibleShare (first : Nat) (others : List Coowner) :=
  first + ((others.filter (fun c => c.household || family c.relationship)).map Coowner.share).sum

def taxShare (amount claimant : Nat) (shares : List Coowner) :=
  ratio amount (eligibleShare claimant shares) (claimant+(shares.map Coowner.share).sum)

def proration : Article "CA:20511" := ⟨direct
  (fun z : Bool × Nat × Nat × List Coowner => z.1)
  (fun z => taxShare z.2.1 z.2.2.1 z.2.2.2)⟩

structure Accrual where
  fiscalEnd : Date
  currentPropertyTaxWithoutBondPrincipalServicePenaltiesInterest : Nat
  homeValue : Nat
  wholeValue : Nat
  licenseFeeExcludingRegistrationIfMobileElection : Option Nat
  unrecordedSale : Bool
  nonprofitLandShare : Bool
  otherwiseExemptPossession : Bool

def accrued (p : Accrual) :=
  p.licenseFeeExcludingRegistrationIfMobileElection.getD
    (ratio p.currentPropertyTaxWithoutBondPrincipalServicePenaltiesInterest p.homeValue p.wholeValue)

def assessment : Article "CA:20512" :=
  ⟨direct (fun p : Accrual => p.fiscalEnd.valid && p.fiscalEnd.stamp ≥ 19770630)
    (fun p => (accrued p,p.unrecordedSale,p.nonprofitLandShare || p.otherwiseExemptPossession))⟩

/-- FTB supplies the proration fraction. -/
def partialYear : Article "CA:20513" :=
  ⟨direct (fun z : Nat × Nat × Nat × Nat => z.1 < 12 && z.2.2.1 ≤ z.2.2.2 && z.2.2.2 > 0)
    (fun z => ratio z.2.1 z.2.2.1 z.2.2.2)⟩

/-- Both printed 2001 schedules coincide, with a $250 tenant
    tax equivalent. CPI factors are rational (including unity)
    in chronological order, rounded to dollars EACH YEAR. -/
def brackets : List (Nat × Nat) :=
  [(8812,139),(9400,136),(9987,133),(10575,131),(11163,128),(11750,125),
   (12337,122),(12925,119),(13513,116),(14101,113),(14688,110),(15275,106),
   (15863,100),(16451,94),(17038,88),(17626,83),(18213,77),(18800,71),
   (19389,65),(19976,59),(20564,54),(21151,49),(21738,45),(22327,41),
   (22914,36),(23500,32),(24088,29),(24675,26),(25263,23),(25851,20),
   (26438,17),(27908,15),(29376,12),(30846,10),(32314,9),(33783,7),
   (35251,6)]

def grow (factors : List (Nat × Nat)) (amount : Nat) :=
  factors.foldl (fun n f => (n*f.1+f.2/2)/f.2) amount

structure Assistance where
  baseYear : Nat
  householdIncome : Int
  grossAfterPermittedCashExpenses : Nat
  factorsFromJuneChanges : List (Nat × Nat)
  fullValue : Nat
  eligibleTaxPaid : Nat

def scaleApplies (a : Assistance) :=
  a.baseYear ≥ 2001 && a.factorsFromJuneChanges.length == a.baseYear-2001 &&
    a.factorsFromJuneChanges.all (fun r => 0 < r.1 && 0 < r.2)

def grossOK (a : Assistance) :=
  a.grossAfterPermittedCashExpenses ≤ 100*grow a.factorsFromJuneChanges 35251 |> decide

def incomeCap : Article "CA:20514" := ⟨direct scaleApplies grossOK⟩

def percent (a : Assistance) :=
  match brackets.find? (fun row => a.householdIncome.toNat ≤ 100 * grow a.factorsFromJuneChanges row.1) with
  | some row => row.2
  | none => 0

def allowableBase (rent : Bool) (x : Assistance) :=
  if rent then 25000 else ratio x.eligibleTaxPaid 3400000 x.fullValue

/-- Conditional scale only. Appropriation, valid claim, payment
    and competing household claims are examined separately. -/
def schedule (rent : Bool) (x : Assistance) :=
  if grossOK x then (allowableBase rent x * percent x+50)/100 else 0

def owners : Article "CA:20543" := ⟨direct scaleApplies (schedule false)⟩
def renters : Article "CA:20544" := ⟨direct scaleApplies (schedule true)⟩

theorem historical_tier :
    let a : Assistance := ⟨2001,881200,881200,[],6800000,68000⟩
    schedule false a = 47260 ∧ schedule true a = 34750 ∧
      schedule true {a with householdIncome := 881201} = 34000 ∧
      schedule true {a with grossAfterPermittedCashExpenses := 3525101} = 0 := by decide +kernel

/-- Valid mobile election substitutes owner or renter treatment. -/
def claimType (p : Person) (licenseElectionForRent : Option Bool) :=
  if personal .assistance p && licenseElectionForRent.isSome then licenseElectionForRent
  else if owner .assistance p then some false else if renterAllowed p then some true else none

def choice : Article "CA:20541" :=
  ⟨applyAll (fun z : Person × Option Bool => claimType z.1 z.2)⟩

end TaxLaw.Postponement
