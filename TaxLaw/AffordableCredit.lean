import TaxLaw.HistoricCredit

namespace TaxLaw.Incentives
open SourceReading Lean

/-- A single-project single-building model. Amounts at the three
    stages are whole dollars. Fractions use 4 decimal places. -/
structure Occupancy where
  allUnits : Nat
  qualifyingUnits : Nat
  allResidentialSpace : Nat
  qualifyingSpace : Nat
  deriving Repr, ToJson, FromJson

def measured (s : Occupancy) :=
  s.allUnits > 0 && s.allResidentialSpace > 0 &&
  s.qualifyingUnits ≤ s.allUnits && s.qualifyingSpace ≤ s.allResidentialSpace

def fractionBP (q : Occupancy) :=
  min (DRD.ratio 10000 q.allUnits q.qualifyingUnits)
      (DRD.ratio 10000 q.allResidentialSpace q.qualifyingSpace)

inductive Tenancy where
  | twentyFifty | fortySixty | average (limits : List Nat)
  deriving Repr, ToJson, FromJson

def restrictedRent (annualGross imputed : Nat) := 10*annualGross ≤ 3*imputed
def cohort (q : Occupancy) : Tenancy → Bool
  | .twentyFifty => 5*q.qualifyingUnits ≥ q.allUnits
  | .fortySixty => 5*q.qualifyingUnits ≥ 2*q.allUnits
  | .average ms =>
    5*q.qualifyingUnits ≥ 2*q.allUnits && ms.length == q.qualifyingUnits &&
    ms.all (fun n => n%10 == 0 && 20 ≤ n && n ≤ 80) && ms.sum ≤ ms.length*60

structure Occupied where
  qualifyingElection : Tenancy
  fullMonthsFirstYear : List Occupancy
  firstClose : Occupancy
  federalEligibleBasis : Nat
  applicableBP : Nat
  annualFederalLimit : Nat
  deriving Repr, ToJson, FromJson

def firstBP (q : Occupied) := DRD.ratio 1 12 (q.fullMonthsFirstYear.map fractionBP).sum
def yearPrice (q : Occupied) (bp : Nat) :=
  let qualified := DRD.ratio bp 10000 q.federalEligibleBasis
  min q.annualFederalLimit (DRD.ratio q.applicableBP 10000 qualified)

def annualFederal (yr : Nat) (q : Occupied) :=
  let normal := yearPrice q (fractionBP q.firstClose)
  let initial := min normal (yearPrice q (firstBP q))
  if yr == 1 then initial
  else if yr == 11 then normal-initial
  else if 2 ≤ yr && yr ≤ 10 then normal
  else 0

theorem eleventh_year (q : Occupied) :
    annualFederal 1 q + annualFederal 11 q = annualFederal 2 q := by
  simp [annualFederal]; omega

inductive Plan where
  | newUnsubsidized (one two three : Nat) | additionalSubsidized
  | ordinarySubsidizedOrAtRisk (one two three : Nat)
  | olderSpecial | farmworker
  deriving Repr, ToJson, FromJson

def rates (newRule : Bool) : Plan → List Nat
  | .newUnsubsidized a b c => if newRule then [900,900,900,300] else [a,b,c,3000-(a+b+c)]
  | .additionalSubsidized => [900,900,900,300]
  | .ordinarySubsidizedOrAtRisk a b c => if newRule then [400,400,400,100] else [a,b,c,1300-(a+b+c)]
  | .olderSpecial => [3000,3000,3000,500]
  | .farmworker => [2000,2000,2000,1500]

def validOld : Plan → Bool
  | .newUnsubsidized a b c => a+b+c ≤ 3000
  | .ordinarySubsidizedOrAtRisk a b c => a+b+c ≤ 1300
  | _ => true

def localRate (future : Bool) (kind : Plan) (year : Nat) :=
  if year == 0 then 0 else ((rates future kind)[year-1]?).getD 0

theorem residual (a b c : Nat) (h : a+b+c ≤ 3000) :
    (rates false (.newUnsubsidized a b c)).sum = 3000 := by simp [rates]; omega

structure Housing where
  inCreditYear : Nat
  occupants : Occupied
  category : Plan
  caQualifiedBasis : Nat
  certifiedAnnualCAAllocation : Nat
  usedCPACertificateOnly : Bool
  fedEligibleGiven2025ServiceAndBondRules : Bool
  sponsorAndProjectApprovedInState : Bool
  constantBasisProjectRentIncomeTestsAndNoRecaptureReviewed : Bool
  deriving Repr, ToJson, FromJson

def complete (q : Housing) :=
  let us := q.occupants
  q.inCreditYear > 0 && q.constantBasisProjectRentIncomeTestsAndNoRecaptureReviewed &&
    us.fullMonthsFirstYear.length ≤ 12 && us.fullMonthsFirstYear.all measured &&
    measured us.firstClose && firstBP us ≤ fractionBP us.firstClose &&
    cohort us.firstClose us.qualifyingElection

def firstSteps (q : Housing) :=
  if q.fedEligibleGiven2025ServiceAndBondRules then annualFederal q.inCreditYear q.occupants else 0

def stateHousing (future : Bool) (q : Housing) :=
  if q.sponsorAndProjectApprovedInState then
    let bp := localRate future q.category q.inCreditYear
    grant (min q.certifiedAnnualCAAllocation (DRD.ratio bp 10000 q.caQualifiedBasis)) none
  else grant 0 none

/-- Legislative intent is not a second, separately claimable credit. -/
def caObjective := direct (fun _ : Nat × Nat => true)
  (fun p => (p.1-p.2, "limit allocation to residual need through extended use"))
def needInProject : Article "CA:17057.5" := ⟨caObjective⟩
def needCorporate : Article "CA:23610.4" := ⟨caObjective⟩
def federalHousing : Article "US:42" := ⟨direct complete firstSteps⟩

def sellable (reserved : Nat) (properElection unrelated alreadyUsed : Bool)
    (available sold price : Nat) :=
  reserved ≥ 2016 && properElection && unrelated && !alreadyUsed &&
    sold > 0 && sold ≤ available && 4*sold ≤ 5*price

structure SaleElection where
  reservedYear : Nat
  electedBeforeFinal : Bool
  unrelated : Bool
  claimedOnAnyReturn : Bool
  offered : Nat
  consideration : Nat

def splitAward (n : Nat) (s : SaleElection) :=
  if sellable s.reservedYear s.electedBeforeFinal s.unrelated s.claimedOnAnyReturn n s.offered s.consideration then
    (n-s.offered, s.offered, "seller reports within ten days and remains solely liable")
  else (n,0,"no authorized sale")

def ownerCredit (future : Bool) :=
  direct (fun x : Housing × Option SaleElection => complete x.1 &&
    x.1.sponsorAndProjectApprovedInState && (future || validOld x.1.category))
    (fun x =>
      let amount := stateHousing future x.1
      (amount, x.1.usedCPACertificateOnly, x.2.map (splitAward amount.earned)))
def housingCurrent : Article "CA:17058" := ⟨ownerCredit false⟩
def housingFuture : Article "CA:17058" := ⟨ownerCredit true⟩
def cHousingCurrent : Article "CA:23610.5" := ⟨ownerCredit false⟩
def cHousingFuture : Article "CA:23610.5" := ⟨ownerCredit true⟩

theorem sale_floor (n p : Nat) (low : 5*p < 4*n) (q : SaleElection)
    (s : q.offered = n) (c : q.consideration = p) (available : Nat) :
    (splitAward available q).2.1 = 0 := by simp [splitAward,sellable,c,s,show ¬4*n ≤ 5*p by omega]

structure Owned where
  building : Housing
  profitAfterExpenses : Nat
  activeOrdinaryCCorporationNoSaleLeaseOrOtherLimits : Bool
  deriving Repr, ToJson, FromJson
structure SingleProject where
  yearOneFederalBP : Nat
  yearEndFederalBP : Nat
  caApplicableBP : Nat
  amendIfFinalDifferent : Bool
  noStateSection42jRecapture : Bool
  taxes : Applied
  deriving Repr, ToJson

def allocatedHouse (x : Owned) : Except String SingleProject := do
  let q := x.building
  if !x.activeOrdinaryCCorporationNoSaleLeaseOrOtherLimits || x.profitAfterExpenses > 10000000 ||
      !complete q || !validOld q.category || q.inCreditYear > 11 then
    throw "Review allocation, exemption from credit cap, sale, rent, compliance, basis changes and full-month fractions"
  let a := stateHousing false q
  let result ← oneCompany "23610.5" x.profitAfterExpenses x.profitAfterExpenses (firstSteps q) a.earned
  return ⟨firstBP q.occupants,fractionBP q.occupants.firstClose,
    localRate false q.category q.inCreditYear,q.usedCPACertificateOnly && a.earned > 0,true,result⟩

def homes (yr : Nat) : Owned :=
  let c : Occupancy := ⟨12,6,12000,6600⟩
  let o : Occupied := ⟨.fortySixty,[c,c,c],c,1000000,900,45000⟩
  let p : Housing := ⟨yr,o,.newUnsubsidized 900 900 900,500000,45000,yr == 1,true,true,true⟩
  ⟨p,500000,true⟩

theorem occupied_first :
    firstBP (homes 1).building.occupants = 1250 ∧ firstSteps (homes 1).building = 11250 ∧
    (stateHousing false (homes 1).building).earned = 45000 ∧
    (stateHousing false (homes 4).building).earned = 15000 ∧
    firstSteps (homes 11).building = 33750 ∧ (stateHousing false (homes 11).building).earned = 0 :=
  by decide +kernel

end TaxLaw.Incentives
