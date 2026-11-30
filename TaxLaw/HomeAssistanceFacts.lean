import TaxLaw.ResidenceDeductions
import TaxLaw.PostponeCases

namespace TaxLaw.Postponement
open Lean
deriving instance Repr, ToJson, FromJson for DwellingPlace, Let, Accrual, Assistance, HouseholdEntitlement, AssistanceMoney
deriving instance Repr, ToJson for Recipient, SplitAssistance
end TaxLaw.Postponement

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw Postponement
open California (Date)

def programNameRows (p selection : Program) : List EstimateLine :=
  [taxLine (selection == p) (Postponement.name p)]
def citedPartsRows (p : Program) (contrary : Bool) : EstimateLine :=
  taxUnless true contrary (String.intercalate ", " (citedParts p))

def signedCash (ok : Bool) (n : Int) : EstimateLine :=
  installmentLine (ok && n ≥ 0) n.toNat ++
  taxLine (ok && n < 0) (toString n ++ " cents")

structure HomePeople where
  program : Program
  fiscalYearStart : Nat
  claimant : Person
  household : Household
  rented : Bool
  temporaryMedical : Bool
  hospital : Bool
  institutionLicensedOrExempt : Bool
  principalImmediatelyBefore : Bool
  deriving Repr, ToJson, FromJson

def withAbsence (p : HomePeople) : Person :=
  let covered := hospital (p.temporaryMedical && (p.hospital || p.institutionLicensedOrExempt)) p.principalImmediatelyBefore
  {p.claimant with protectedMedicalAbsenceAtTest := covered}

def homeIncomeRows (p : HomePeople) : List EstimateLine :=
  let x := p.household.claimant
  let deferredYear := deferred p.program
  let item := fun (t : OtherCash) =>
    installmentLine true (((x.additions.filter (fun pair => pair.1 == t)).map Prod.snd).sum)
  [signedCash true (Postponement.count p.program x),
   item .publicAssistance,item .nontaxablePension,item .socialWithoutMedicare,item .railroad,
   item .unemployment,item .veterans,item .exemptInterest,
   installmentLine true (x.giftsAndLegaciesFromOutsideHousehold-30000),
   item .deferredCompensation,item .temporaryWorkersComp,item .sickLeave,
   item .excludedMilitary112,item .excludedGrant117,item .excludedGain121,
   installmentLine true (x.lifeInsurance-x.lastIllnessToFiling-min 500000 x.funeral),
   installmentLine x.amtOwed (x.alternative-x.regular),
   installmentLine true (x.stateLottery-60000),
   numbers (!deferredYear) (incomeYear p.program p.fiscalYearStart),
   installmentLine deferredYear x.lossesAndNonexpenses,
   numbers deferredYear (incomeYear p.program p.fiscalYearStart)]

def dwellingIncomeRows (p : HomePeople) : List EstimateLine :=
  [signedCash true (income p.program p.rented p.household)]
def memberRows (p : HomePeople) : List EstimateLine :=
  [numbers true (1+(p.household.others.filter (householdMember p.rented)).length)]
def seniorRows (p : HomePeople) : List EstimateLine :=
  let x := withAbsence p
  let aid := !deferred p.program
  let own := owner p.program x
  let rent := renterAllowed x
  [taxLine (own || (aid && rent)) "Eligible claimant class, subject to the other requirements.",
   taxLine (aid && own) "Owner claimant." ++ taxUnless (aid && rent) own "Renter claimant.",
   taxLine (!aid && own) "Eligible owner or equivalent occupant under the prior-year residence test."]
def absenceRows (p : HomePeople) : List EstimateLine :=
  [taxLine (withAbsence p).protectedMedicalAbsenceAtTest "Preserve eligibility during temporary medical confinement.",
   taxLine p.institutionLicensedOrExempt "Covered licensed, government or exempt facility."]

def houseRows (x : DwellingPlace) : List EstimateLine :=
  [taxLine (property x) "Qualifies as a California residential dwelling."]
def floatingRows (x : DwellingPlace) : List EstimateLine :=
  [taxLine (x.floatingHome && property x) "Include the floating home."]
def renterRows (x : Let) : List EstimateLine :=
  [taxLine (premises x) "Rented residence for this calendar year.",
   taxUnless x.exemptFromPropertyTax x.possessoryTaxOrSubstantialEquivalentPaid "Exclude exempt premises.",
   taxLine (!x.principalCA) "A principal residence in California is required.",
   taxLine (x.dwellingRentedOccupied || x.mobileLicensedOnOwnedOrRentedLand) "Qualifying dwelling or licensed mobilehome."]
structure RentClaim where
  armsLength : Bool
  paidOccupancyCents : Nat
  requiredUtilityCents : Nat
  occupiedMonths : Nat
  approvedProration : Option (Nat × Nat)
  annualCents : Nat
  deriving Repr, ToJson, FromJson
def rentPaidRows (x : RentClaim) : List EstimateLine :=
  let r := monthlyRent x.armsLength x.paidOccupancyCents x.requiredUtilityCents
  [installmentLine r.isSome (r.getD 0)]
def annualRentHelp (x : RentClaim) : Option Nat := do
  guard (x.occupiedMonths > 0 && x.occupiedMonths ≤ 12)
  if x.occupiedMonths == 12 then return x.annualCents
  let (a,b) ← x.approvedProration
  guard (a ≤ b && b != 0)
  return ratio x.annualCents a b
def partRentRows (x : RentClaim) : List EstimateLine :=
  let r := annualRentHelp x
  [installmentLine (r.isSome && x.occupiedMonths<12) (r.getD 0) ++
   missingEstimate r.isNone "Check the months of principal occupancy and FTB proration."]

structure SharedBill where
  sameFiscalYear : Bool
  accruedTaxCents : Nat
  ourPart : Nat
  relatedAndOther : List Coowner
  deriving Repr, ToJson, FromJson
def ownersHelpRows (x : SharedBill) : List EstimateLine :=
  let ok := x.sameFiscalYear && x.ourPart > 0
  let co := x.relatedAndOther
  let sheltered := co.filter (fun z => !z.household && family z.relationship)
  let countRel := fun (test : Relationship → Bool) => numbers ok (sheltered.filter (fun a => test a.relationship)).length
  [installmentLine ok x.accruedTaxCents,
   installmentLine ok (taxShare x.accruedTaxCents x.ourPart co),
   numbers ok sheltered.length,
   countRel (fun r => r == .spouse),
   countRel (fun r => r == .parentOfEither || r == .childOfEither || r == .grandchildOfEither),
   countRel (fun r => r == .spouseOfOneListed)]
def billAccruedRows (x : Accrual) : List EstimateLine :=
  let ok := x.fiscalEnd.valid && x.fiscalEnd.stamp ≥ 19770630 &&
    (x.licenseFeeExcludingRegistrationIfMobileElection.isSome || (0<x.homeValue && x.homeValue ≤ x.wholeValue))
  [installmentLine ok (accrued x),
   installmentLine (ok && x.licenseFeeExcludingRegistrationIfMobileElection.isNone) (accrued x),
   taxLine (ok && x.unrecordedSale) "Provide FTB with the land-sale evidence required under penalty of perjury.",
   taxLine (ok && x.nonprofitLandShare) "FTB may require proof of the pro rata land levy.",
   taxLine (ok && x.otherwiseExemptPossession) "FTB may require a possessory interest affidavit."]

def housePeople : HomePeople :=
  ⟨.ordinary,2025,{ Postponement.home.applicant with residentAtTest := false },
   Postponement.home.household,false,true,false,true,true⟩
def floatingHouse : DwellingPlace := ⟨true,false,true,.lifeEstate,true,false⟩
def partialRental : RentClaim := ⟨true,4000,1000,7,some (7,12),30000⟩
def sharedHomeTax : SharedBill :=
  ⟨true,500000,60,[⟨25,false,.parentOfEither,false⟩,⟨15,false,.other,false⟩]⟩
theorem out_of_household_parent :
    taxShare sharedHomeTax.accruedTaxCents sharedHomeTax.ourPart sharedHomeTax.relatedAndOther = 425000 ∧
    annualRentHelp partialRental = some 17500 ∧ monthlyRent true 4000 999 = none ∧
    owner .ordinary (withAbsence housePeople) = true ∧
    owner .ordinary (withAbsence {housePeople with institutionLicensedOrExempt := false}) = false := by
  decide +kernel

end TaxLaw.IncomeDeductionsLaw
