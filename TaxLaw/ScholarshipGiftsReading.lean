import TaxLaw.DonorCarryover
import TaxLaw.ProjectCreditTerms

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw ProtectedLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

/-- Calendar-year contributors to one in-state pool. Each spouse's
    allocation of the cash and the state credit is given separately.
    The pupil illustrates an independent grant, never an earmark. -/
structure EducationGiving where
  election : Election25F
  provider : Organization
  donor : SchoolDonor
  jointSpouse : Option SchoolDonor := none
  recipient : Pupil
  award : Redress.Scholarship
  proposalsAndListChangesVerified : Bool
  deriving Repr, ToJson, FromJson

def stateListReady (x : EducationGiving) :=
  let n := x.election.transmittedStamp
  let sent : California.Date := ⟨n/10000,n/100%100,n%100⟩
  sent.valid && sent.year ≤ x.election.year && elect25F x.election

def givingAgency (x : EducationGiving) :=
  stateListReady x && grantor25F x.provider

def projectedContribution (x : EducationGiving) (p : SchoolDonor) : Option SchoolDonor := do
  guard (p.year == x.election.year && p.year == x.donor.year &&
    p.section26a == x.donor.section26a &&
    p.otherSubpartCreditsNot23Or25D == x.donor.otherSubpartCreditsNot23Or25D &&
    p.openingOldestToNewest.all (· ≤ 1700) && x.proposalsAndListChangesVerified)
  -- Loss of current listing leaves certified vintages from prior years.
  let v := if givingAgency x then p else
    {p with qualified := 0,samePoolStateCredit := 0,calendarYearListedStateAndQualifyingCashConditionsVerified := true}
  guard (usableSGO v)
  return v

def projectedSchoolGift (x : EducationGiving) : Option UnusedCredit := do
  if x.donor.year < 2027 then return ⟨0,0,0,[0,0,0,0,0]⟩
  let d ← projectedContribution x x.donor
  match x.jointSpouse with
  | none => donor25F d
  | some p =>
    let sp ← projectedContribution x p
    let amounts := (vintages25F d).zipWith (· + ·) (vintages25F sp)
    let left := PersonalCredit.unspent (room25F d) amounts
    return ⟨currentSGO d+currentSGO sp,min (room25F d) amounts.sum,left.headD 0,left.tail⟩

def projectedSchoolAward (x : EducationGiving) : Option Nat := do
  let z := x.award
  guard (z.taxYearEnd.valid && z.received.valid && z.received.stamp ≤ z.taxYearEnd.stamp)
  if z.received.year < 2027 || z.taxYearEnd.year < 2027 then return 0
  guard (z.received.year == x.election.year && x.proposalsAndListChangesVerified)
  return if stateListReady x then (school139K (z,x.provider,x.recipient)).getD 0 else 0

def givenToSchools (year : Nat) : EducationGiving :=
  let (_,o,p) := award25F 0
  let z : Redress.Scholarship := ⟨⟨year,1,2⟩,⟨year,12,31⟩,true,true,20000⟩
  let d := {coordinated 0 400 with year,section26a := 2500}
  ⟨⟨year,true,true,true,true,year*10000+101,true⟩,o,d,some {d with samePoolStateCredit := 0},p,z,true⟩

theorem postponed_school_gifts :
    (projectedSchoolGift (givenToSchools 2026)).map (·.usedIncludingOldYears) = some 0 ∧
    projectedSchoolGift (givenToSchools 2027) = some ⟨3300,2500,0,[0,0,0,0,800]⟩ ∧
    projectedSchoolAward (givenToSchools 2026) = some 0 ∧
    projectedSchoolAward (givenToSchools 2027) = some 20000 ∧
    projectedSchoolAward {givenToSchools 2027 with recipient := (award25F 1).2.2} = some 0 := by decide +kernel

def scholarshipGivingRows (x : EducationGiving) : CreditRows :=
  let o := x.provider
  let e := x.election
  let p := x.recipient
  let claim := projectedSchoolGift x
  let active := x.donor.year ≥ 2027 && claim.isSome
  let allowed := claim.getD ⟨0,0,0,[]⟩
  let listed := active && givingAgency x
  let donors := x.donor :: x.jointSpouse.toList
  let priorities := active && o.prioritizesPriorYearThenSiblings
  let income := active && o.verifiesIncomeAndFamilyAndEnforcesLimit
  [[money claim.isSome allowed.usedIncludingOldYears,
    note (x.donor.year < 2027) "No credit in calendar years before 2027",
    note active "Conditional calculation under the 2026 proposed regulation",
    requireReview claim.isNone "Verify contributor eligibility, state list and assigned amounts under applicable guidance"],
   [money active 1700,countWhen active donors.length,note active "Cap separately per contributing spouse"],
   [money listed ((donors.map (fun d => d.samePoolStateCredit-d.samePoolNonqualified)).sum)],
   [note active "Apply the covered-state, pupil, fund and expense definitions"],
   [note (active && stateListReady x) "Participating state or DC"],
   [note (active && eligibleStudent p) "Eligible student"],
   [money active (3*p.section42AreaMedianGross),note active "Family income for year before application"],
   [note (active && p.publicElementaryOrSecondaryEnrollmentEligible) "Public school enrollment eligible"],
   [money listed ((donors.map (·.qualified)).sum),note listed "Cash for in-state awards only"],
   [note (active && p.forQualifiedExpense530b3A) "§530(b)(3)(A) elementary or secondary expense"],
   [note listed "Eligible in-state scholarship granting organization"],
   [note (active && o.exempt501c3NonPrivate) "Organizational tests met"],
   [note (active && o.exempt501c3NonPrivate) "§501(a) exemption and §501(c)(3) status"],
   [note (active && o.exempt501c3NonPrivate) "Public charity"],
   [note (active && o.separateExclusiveAccounts) "Dedicated accounts"],
   [note listed "Grantmaking tests met"],
   [note (active && stateListReady x && o.onApplicableListForYear) "Listed for this year"],
   [note active "Verify organizational conduct for the applicable period"],
   [countWhen active o.students,note (active && o.students ≥ 10 && o.notAllAtSameSchool) "At least ten, spanning schools"],
   [money active ((9*o.income+9)/10),money active o.eligibleScholarshipSpending],
   [note (active && o.onlyQualifiedExpenses) "All scholarships restricted to eligible expenses"],
   [note priorities "Award in priority order"],
   [note priorities "First, prior school year's recipients"],
   [note priorities "Next, siblings of recipients"],
   [note (active && o.noEarmarks) "Contributions unearmarked"],
   [note income "Verified income controls"],
   [note income "Check income and household size"],
   [money income (3*p.section42AreaMedianGross)],
   [note (active && o.noDisqualified4946AnalogAwards) "Exclude disqualified persons"],
   [note active "Apply rules similar to §4946"],
   [money active allowed.newCreditAlsoBarredUnder170],
   [money active (room25F x.donor),money active allowed.closingOldestToNewest.sum],
   [countWhen active 5,money active allowed.expires,note active "Apply oldest amounts first"],
   [countWhen (active && stateListReady x) e.transmittedStamp,note (active && e.year == 2027) "As early as practicable"],
   [note (active && e.electedByGovernorOrStateDesignee) "Governor or lawful designee"],
   [note (active && e.certifiedAuthority) "Certify authority with list"],
   [note true "Secretary issues implementation guidance"],
   [note true "Enforce state list and organizational requirements"],
   [note true "Prescribe recordkeeping and information reporting"]]

inductive ScholarshipGifts where
  | sponsor (x : EducationGiving)
  | receive (x : EducationGiving)
  deriving Repr, ToJson, FromJson

def scholarshipGivingPlan : ScholarshipGifts → Plan CreditEffect
  | .sponsor x => ⟨"US:25F",scholarshipGivingRows x⟩
  | .receive x =>
    let amount := projectedSchoolAward x
    ⟨"US:139K",[[money amount.isSome (amount.getD 0),
      requireReview amount.isNone "Check receipt, year and list changes"],
      [note true "Apply §25F(c) to grantor, student and expense",
       note (x.award.received.year < 2027) "Exclusion begins with receipts after 2026"]]⟩

abbrev educationalGiftsRule := readPlan scholarshipGivingPlan
theorem educationalGifts_cases (k : String) (x : ScholarshipGifts) (v : Judgments CreditEffect) :
    resolve (educationalGiftsRule k) x = some v ↔ permits (educationalGiftsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
