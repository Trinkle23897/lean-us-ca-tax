import TaxLaw.CountyAgencyShares
import TaxLaw.SchoolExceptions

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California (Date)

inductive SchoolCapacityKind where
  | ordinary | office | college
  deriving Repr, ToJson, FromJson, DecidableEq

structure SchoolCapacity where
  district : Nat
  role : SchoolCapacityKind
  localRevenueExcludingERAF : Nat
  attendanceOrFTES : Nat
  eligibleStateAidOffsetRoom : Nat
  deriving Repr, ToJson, FromJson

structure SchoolReceiptPlan where
  fiscalStart : Nat
  county : String
  availableERAF : Nat
  priorStatutoryK12AndOffice : Nat
  priorStatutoryCollege : Nat
  historicalOffice : Nat
  historicalK12 : Nat
  districts : List SchoolCapacity
  selectedSchool : Nat
  ordinarySpecialEducationOffset : Nat
  requiredLocalPlanAreaFunding : Nat
  countyBothSpecial1995 : Nat
  allBothSpecial1995 : Nat
  designated1999Appropriation : Nat
  localAgencyShift : Nat
  allAgencyShifts : Nat
  hscNonbaseDeposits : Nat
  deriving Repr, ToJson, FromJson

def totalSchoolRoom (xs : List SchoolCapacity) : Nat :=
  (xs.map SchoolCapacity.eligibleStateAidOffsetRoom).sum

-- Compute one side of a historical split in common-denominator units.
-- The other side's excess comes over, up to this side's remaining room.
def splitWithOverflow (money ownWeight otherWeight ownRoom otherRoom : Nat) :=
  let total := ownWeight + otherWeight
  min (ownRoom*total) (max (money*ownWeight) ((money-otherRoom)*total))

structure WeightedRoom where
  district : Nat
  weight : Nat
  room : Nat

-- Distribute inverse-weighted payments with saturation. Each non-final
-- round removes at least one entity, so the list length bounds the rounds.
def allocateUntilExcess : Nat → List WeightedRoom → Nat → Nat → Nat → Option (Nat × Nat)
  | 0,_,_,_,_ => none
  | fuel+1,xs,target,n,d => do
    let selected ← xs.find? (fun x => x.district == target)
    let all := (xs.map WeightedRoom.weight).sum
    guard (all > 0 && d > 0)
    let full := fun (x : WeightedRoom) => x.room*d*all <= n*x.weight
    if full selected then return (selected.room,1)
    let limited := xs.filter full
    if limited.isEmpty then return (n*selected.weight,d*all)
    let rest := xs.filter (!full ·)
    allocateUntilExcess fuel rest target (n-(limited.map WeightedRoom.room).sum*d) d

def weightedAid (xs : List SchoolCapacity) (s : SchoolCapacity) (n d : Nat) :
    Option (Nat × Nat) := do
  guard (d > 0)
  if n == 0 || s.eligibleStateAidOffsetRoom == 0 then return (0,1)
  let openSchools := xs.filter (fun e => e.eligibleStateAidOffsetRoom > 0)
  guard (openSchools.all (fun e => e.localRevenueExcludingERAF > 0 && e.attendanceOrFTES > 0))
  -- Scale the inverse of tax per unit to integer weights before comparison.
  let scale := openSchools.foldl (fun a e => a * e.localRevenueExcludingERAF) 1
  let rows := openSchools.map fun e => WeightedRoom.mk e.district
    (scale/e.localRevenueExcludingERAF*e.attendanceOrFTES) e.eligibleStateAidOffsetRoom
  allocateUntilExcess rows.length rows s.district n d

def ordinaryEducationAward (q : SchoolReceiptPlan) (useOfficeHistory : Bool) :
    Option (Nat × Nat) := do
  let ids := q.districts.map SchoolCapacity.district
  guard (ids.eraseDups == ids)
  let sel ← q.districts.find? (fun s => s.district == q.selectedSchool)
  let k12 := q.districts.filter (fun s => s.role != .college)
  let college := q.districts.filter (fun s => s.role == .college)
  let den := q.priorStatutoryK12AndOffice + q.priorStatutoryCollege
  guard (den > 0)
  if sel.role == .college then
    let pay := splitWithOverflow q.availableERAF q.priorStatutoryCollege
      q.priorStatutoryK12AndOffice (totalSchoolRoom college) (totalSchoolRoom k12)
    return ← weightedAid college sel pay den
  let k := splitWithOverflow q.availableERAF q.priorStatutoryK12AndOffice
    q.priorStatutoryCollege (totalSchoolRoom k12) (totalSchoolRoom college)
  if !useOfficeHistory then return ← weightedAid k12 sel k den
  let coe := k12.filter (fun s => s.role == .office)
  if coe.isEmpty then return ← weightedAid k12 sel k den
  guard (coe.length == 1 && q.historicalOffice+q.historicalK12 > 0)
  let others := k12.filter (fun s => s.role == .ordinary)
  let h := q.historicalOffice+q.historicalK12
  let office := splitWithOverflow k q.historicalOffice q.historicalK12
    (totalSchoolRoom coe*den) (totalSchoolRoom others*den)
  if sel.role == .office then return (office,h*den)
  weightedAid others sel (k*h-office) (h*den)

def selectedAwardRow (q : SchoolReceiptPlan) (history college : Bool) : Finding :=
  let sel := q.districts.find? (fun s => s.district == q.selectedSchool)
  let matchKind := sel.any (fun s => (s.role == .college) == college)
  let result := ordinaryEducationAward q history
  let p := result.getD (0,1)
  shareIf (matchKind && result.isSome) p.1 p.2 ++
    reviewIf (sel.isNone || (matchKind && result.isNone))
      "Confirm certified offset room, district membership, attendance, nonzero inverse-rate and historical denominators."

def afterOrdinarySchools (q : SchoolReceiptPlan) :=
  q.availableERAF - totalSchoolRoom q.districts

def bothSectionsSpecialLimit (q : SchoolReceiptPlan) : Nat × Nat :=
  if q.fiscalStart < 1995 || (q.fiscalStart == 1995 && q.county == "Mono") then (0,1)
  else if q.fiscalStart == 1995 && q.county == "Marin" then (5000000,1)
  else if q.fiscalStart == 1996 then (2500000*q.countyBothSpecial1995,q.allBothSpecial1995)
  else (afterOrdinarySchools q,1)

-- One fund and one combined ceiling. Local-plan funding is distinct from
-- the other special-education state aid that additional revenues can displace.
def excessERAFUses (q : SchoolReceiptPlan) (second : Bool) : Nat × Nat × Nat × Nat :=
  let y := q.fiscalStart
  let more := afterOrdinarySchools q
  let earlyLocal := y == 1999 && (second || q.designated1999Appropriation > 0)
  let (limit,d) := bothSectionsSpecialLimit q
  let selpa := if y >= 2007 then min q.requiredLocalPlanAreaFunding more else 0
  let total := if earlyLocal then 0 else
      min limit (d*(min more (selpa + q.ordinarySpecialEducationOffset)))
  let leftover := d*more-total
  let home := if earlyLocal then min leftover (d*min 8239000 q.designated1999Appropriation)
    else if y == 1996 || y >= 2000 then leftover else 0
  (total,d,selpa,home)

def afterSchoolDistribution (q : SchoolReceiptPlan) (second : Bool) : List Finding :=
  let y := q.fiscalStart
  let (special,d,selpa,home) := excessERAFUses q second
  let p := q.localAgencyShift*home
  let den := q.allAgencyShifts*d
  let redirect := y == 1999 && (second || q.designated1999Appropriation > 0)
  let limit := bothSectionsSpecialLimit q
  [amountIf true (afterOrdinarySchools q) ++ instructionIf true "Exchange any excess between K-12 and colleges subject to remaining aid capacity.",
   shareIf (y >= 1995 && !redirect) special d ++ instructionIf (y >= 1995 && !redirect) "Superintendent receives additional special education tax revenue offsetting aid under sections 2572 and 56836.15.",
   instructionIf (y >= 2007) "Apply both local plan conditions.",
   amountIf (y >= 2007) selpa ++ instructionIf (y >= 2007) "Pay required section 56836.173 amount to local plan area.",
   instructionIf (y >= 2007) "Exclude those programs from further special education apportionment.",
   shareIf (y >= 2000) p den ++ instructionIf (y >= 2000) "Return remaining excess to local agencies proportionately to required shifts.",
   instructionIf (y < 2007) "No retroactive section 56836.173 payment previously unfunded.",
   amountIf (y == 1995 && (q.county == "Mono" || q.county == "Marin")) limit.1,
   shareIf (y == 1996) limit.1 limit.2 ++ instructionIf (y == 1996) "Combined sections 97.2 and 97.3 ceiling. Finance provides needed information on request.",
   shareIf redirect p den ++ instructionIf redirect "Apply 1999 specific appropriation within statewide 8239000 dollar ceiling.",
   shareIf (y == 1996) p den ++ instructionIf (y == 1996) "Exclude local excess return from subsequent prior-year bases.",
   amountIf (y == (if second then 1994 else 1993)) (q.availableERAF-q.hscNonbaseDeposits) ++ instructionIf (y == (if second then 1994 else 1993)) "Carry prior ERAF allocation except specified Health and Safety Code deposits."]

def firstEducationFund (q : SchoolReceiptPlan) : List Finding :=
  [amountIf true q.availableERAF ++ instructionIf true "Deposit local reductions. Start at aggregate 1991–92 K-12 and college shares.",
   selectedAwardRow q false false ++ instructionIf true "Inverse taxes per ADA for non-excess schools and county offices.",
   dateIf true ⟨2020,12,31⟩ ++ instructionIf (q.fiscalStart >= 2019)
     "Controller guidance outside APA and Government Code 30200. Sacramento priority mandate for noncompliance.",
   instructionIf (q.fiscalStart < 2018) "Final at 2018–19 second principal apportionment.",
   dateIf (q.fiscalStart == 2018) ⟨2020,2,20⟩,
   selectedAwardRow q false true ++ instructionIf true "Chancellor uses inverse tax per funded FTES for non-excess colleges."] ++
   afterSchoolDistribution q false

def secondEducationFund (q : SchoolReceiptPlan) : List Finding :=
  [amountIf true q.availableERAF ++ instructionIf true "Deposit local reductions. Start at aggregate 1992–93 K-12 and college shares.",
   selectedAwardRow q true false ++ instructionIf true "Historical office split. Reallocate iteratively by inverse district tax per ADA until aid capacity is filled. Superintendent may adjust to use remaining capacity.",
   selectedAwardRow q true true ++ instructionIf true "Chancellor uses inverse tax per funded FTES for non-excess colleges."] ++
   afterSchoolDistribution q true

def smallSchoolFund (balance payee : Nat) : SchoolReceiptPlan :=
  ⟨2025,"Marin",balance,9,1,1,9,
   [⟨1,.ordinary,300,5,20⟩,⟨2,.ordinary,500,5,90⟩,⟨3,.college,200,3,5⟩,⟨4,.office,500,2,20⟩],
   payee,7,4,212,8800,0,3,12,0⟩

def paidSchool (target : Nat) :=
  (ordinaryEducationAward (smallSchoolFund 105 target) true).map (fun (a,b) => a/b)

theorem inverse_allocation_stops_at_education_capacity :
    paidSchool 1 = some 20 ∧ paidSchool 2 = some 70 ∧
    paidSchool 3 = some 5 ∧ paidSchool 4 = some 10 := by decide +kernel

theorem special_education_before_local_return :
    excessERAFUses (smallSchoolFund 158 1) true = (11,1,4,12) := by decide +kernel

theorem historical_split_never_exceeds_aid_room (n a b own other : Nat) :
    splitWithOverflow n a b own other ≤ own*(a+b) := Nat.min_le_left _ _
end TaxLaw.CorporateEarningsLaw
