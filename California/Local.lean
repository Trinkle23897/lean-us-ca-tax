import California.Year
namespace California.Local

/-! Authority to adopt a local charge does not establish its adoption.
    All local levies below require an affirmative ordinance/applicability
    determination. Missing rates must be resolved outside the calculation. -/

-- RTC 7280
def transientOccupancy (days rentCents ratePPM : Nat) (ordinanceAndSitus : Bool) :=
  if ordinanceAndSitus && days ≤ 30 then ppm rentCents ratePPM else 0

/-- Twice the exact midpoint, in cents. Cost excludes sales, use and
    registration taxes. "Year" starts at the applicable acquisition. -/
-- RTC 10753 10753.2
def doubleMidpoint (costCents : Nat) :=
  if costCents < 5000 then 4999 else if costCents < 20000 then 24999
  else 40000 * (costCents/20000) + 19999

-- RTC 10753.2 10753.3
def vehiclePercent (trailerCoach : Bool) (registrationYear : Nat) : Option Nat :=
  if registrationYear == 0 then none
  else some (if trailerCoach then
    (#[85,70,55,45,40,35,30,25,24,23,22,21,20,19,18,17,16][registrationYear-1]?).getD 15
  else (#[100,90,80,70,60,50,40,30,25,20][registrationYear-1]?).getD 15)

/-- VLF in dollars only. DMV registration and other fees are separate. -/
-- RTC 10752 10752.1 10753.2 10759
def vehicleFee (costCents year : Nat) (trailerCoach : Bool) : Option Nat := do
  let pct ← vehiclePercent trailerCoach year
  return max 1 ((doubleMidpoint costCents * pct * 65 + 100000000) / 200000000)

theorem vehicle_edges : vehicleFee 5000 0 false = none ∧
    vehicleFee 100 1 false = some 1 ∧ vehicleFee 3000000 1 false = some 196 := by decide +kernel

-- RTC 11106
def countyVehicle (approved : Bool) (dollars : Nat) : Option Nat :=
  if approved && dollars ≤ 10 then some dollars else none

-- RTC 11151 11152 11154
def sfSurcharge (sfAndAuthorized : Bool) (vlFeeCents ratePPM : Nat) : Option Nat :=
  if sfAndAuthorized && ratePPM ≤ 150000 then some (ppm vlFeeCents ratePPM) else none

-- RTC 11160 11163
def sfVoterAssessment (sfAndAuthorized : Bool) (valueCents netStateRatePPM : Nat) : Option Nat :=
  if sfAndAuthorized && netStateRatePPM ≤ 20000 then
    some (ppm valueCents (20000-netStateRatePPM))
  else none

/-- Statutory annual schedule before adjustments. Three columns are
    safety, uniform business license and inspection. Fleet exclusions
    and fee adjustments by the agencies are separately determined. -/
-- RTC 7232 7236
def carrierSchedule (n : Nat) (forHire : Bool) : Option (Nat × Nat × Nat) :=
  if n = 0 then none else
  let (s,u,c) :=
    if n = 1 then (60,60,130) else if n ≤ 4 then (75,125,152) else
    if n ≤ 10 then (200,275,252) else if n ≤ 20 then (240,470,573) else
    if n ≤ 35 then (325,650,743) else if n ≤ 50 then (430,880,961) else
    if n ≤ 100 then (535,1075,1112) else if n ≤ 200 then (635,1300,1463) else
    if n ≤ 500 then (730,1510,1512) else if n ≤ 1000 then (830,1715,1600) else
    if n ≤ 2000 then (930,1900,1800) else (1030,2000,2114)
  if forHire then some (s,u,c) else some ((if n ≤ 10 then 35 else s),0,c)

/-- Apply BOE's 2025–26 rate to the value already assessed and allocated
    to California. Do not apply it to national acquisition cost. -/
-- RTC 11401 11403 11404
def privateRailcar (caAssessedCents : Nat) := ppm caAssessedCents 11510

/-- Applicable non-title premium buckets, net of return premiums.
    Excludes retaliation and other special bases and credits. -/
-- RTC 12202 12221
def premiums (ordinaryNetCents qualifiedPlanNetCents : Nat) :=
  ppm ordinaryNetCents 23500 + ppm qualifiedPlanNetCents 5000

-- RTC 12101 12104
def oceanMarine (caPremiums usPremiums averageUSProfitCents : Nat) : Option Nat :=
  if usPremiums == 0 || caPremiums > usPremiums then none
  else some ((averageUSProfitCents * caPremiums + 10 * usPremiums) / (20 * usPremiums))

-- RTC 13210
def nonadmitted (taxableGrossPremiumCents : Nat) := ppm taxableGrossPremiumCents 30000

-- RTC 31202
def qualifiedHeavyRenter (principalBusiness : Bool) (naics2012 : Nat) :=
  principalBusiness && (naics2012 == 532412 || naics2012 == 532310)

/-- Where the statutory definition in §35001 applies. Amounts for one
    local agency and for the state are returned separately. -/
-- RTC 35003
def subscriptionTV (totalCents localCents : Nat) : Option (Nat × Nat) :=
  if localCents > totalCents then none
  else some (ppm totalCents 10000, ppm localCents 10000)

/-- Date of assessment is an ordinal in civil days. -/
-- RTC 43807
def railroadRemittanceDay (assessmentDay : Nat) := assessmentDay + 30

end California.Local

/-! Date-limited formulas from the 2025–26 legislative session.
    None are included in the 2025 joint calculation. -/
namespace California.Later

-- RTC 19910 19914 17052.11
def laterPTECredit (startYear qualifiedIncomeCents ownerShareOfShortfallCents : Nat) :
    Option Nat :=
  if 2026 ≤ startYear ∧ startYear < 2031 then
    some (ppm qualifiedIncomeCents 93000 - ppm ownerShareOfShortfallCents 125000)
  else none

-- RTC 22000
def coveredSettlement (startYear statutoryPaymentCents : Nat) :=
  if 2026 ≤ startYear ∧ startYear < 2030 then statutoryPaymentCents else 0

-- RTC 53002
def privateDetention (fiscalYearStartingJuly grossCents : Nat) :=
  if fiscalYearStartingJuly < 2028 then 0 else ppm grossCents 250000

theorem inactive_2025 (base shortfall : Nat) :
    laterPTECredit 2025 base shortfall = none ∧ coveredSettlement 2025 base = 0 ∧
    privateDetention 2025 base = 0 := by simp [laterPTECredit, coveredSettlement, privateDetention]

end California.Later
