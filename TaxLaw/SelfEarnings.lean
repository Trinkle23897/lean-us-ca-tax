import TaxLaw.SourceReading
import TaxLaw.JointWork

namespace TaxLaw.SE
open SourceReading TaxCode.Individual Lean

-- §1402(a), (i), (k). Signed contribution to the profit
-- measure, including allocable expenses of the same class.
-- Status under §§162, 3121, 702, 707 and 7873 is established first.
inductive Item where
  | operation | nondistributedPartnershipShareClosingInYear
  | rent (dealer arrangedMaterialAgriculture actuallyMaterialInPerson : Bool)
  | registeredInterestOrDividend (dealer : Bool)
  | capitalOrTimber (normal1256Dealer : Bool)
  | otherDisposition (stockOrCustomerSale : Bool)
  | section172or151or199deduction
  | puertoRico933or931or911Income
  | minister107or119or911 (retiredChurchPlanOrParsonage : Bool)
  | partnerRetirement (qualifiedLifetimePeriodicPlan noServices noDebt capitalPaid : Bool)
  | limitedPartner (guaranteedCompensationForServices : Bool)
  | tribalFishing (excluded7873 : Bool)
  | formerInsuranceSeller (ended noFurtherServices noCompeteOneYear
      lastYearPoliciesOrPersistence independentOfTenureAndEarnings : Bool)
  | churchEmployee

def count : Item → Bool
  | .operation | .nondistributedPartnershipShareClosingInYear | .puertoRico933or931or911Income => true
  | .rent agent expected performed => agent || (expected && performed)
  | .registeredInterestOrDividend d | .capitalOrTimber d | .otherDisposition d | .limitedPartner d => d
  | .minister107or119or911 excluded | .tribalFishing excluded => !excluded
  | .partnerRetirement a b c d => !(a && b && c && d)
  | .formerInsuranceSeller a b c d e => !(a && b && c && d && e)
  | .section172or151or199deduction | .churchEmployee => false

-- §1402(c),(d),(e),(g). An application is not an approval.
inductive Occupation where
  | trade162 | employee
  | stateOrPublicOffice (stateLocalFeesOnly uncovered218 : Bool)
  | employee3121b14B (age : Nat)
  | employee3121b16or20or8B
  | employee3121b11or12or15 (usCitizenInUS employed3121y : Bool)
  | rail3231
  | ministerOrderPractitioner (vowOfPoverty activeExemptionE : Bool)

def serves : Occupation → Bool
  | .trade162 | .employee3121b16or20or8B => true
  | .stateOrPublicOffice onlyFee uncovered => onlyFee && uncovered
  | .employee3121b14B age => age ≥ 18
  | .employee3121b11or12or15 u y => u && !y
  | .ministerOrderPractitioner vow ex => !vow && !ex
  | .employee | .rail3231 => false

structure Ministry where
  qualifiesAndObjects : Bool
  bodyNotifiedWhereRequired : Bool
  pre1967Waiver : Bool
  officiallyVerifiedAndApproved : Bool
  first400IncludingMinistry : Nat
  secondSuchYearReturnDeadlineIncludingExtensions : Nat
  filingDay : Nat

def irrevocableFrom (m : Ministry) :=
  if m.qualifiesAndObjects && m.bodyNotifiedWhereRequired && !m.pre1967Waiver &&
     m.officiallyVerifiedAndApproved && m.filingDay ≤ m.secondSuchYearReturnDeadlineIncludingExtensions then
    some m.first400IncludingMinistry else none

structure Objection where
  individualMemberAdherentObjectsAndWaived : Bool
  benefitsAlreadyPayableEvenIfSuspended : Bool
  sectSince1950AndProvisionFindingsBySSA : Bool
  granted : Bool
  firstPersonalYear : Nat
  sectStartStamp : Nat
  lastBothQualifyStamp : Nat

def sectExempt (m : Objection) (calendarYear : Nat) :=
  m.individualMemberAdherentObjectsAndWaived && !m.benefitsAlreadyPayableEvenIfSuspended &&
  m.sectSince1950AndProvisionFindingsBySSA && m.granted && 1950 < calendarYear &&
  m.firstPersonalYear ≤ calendarYear && m.sectStartStamp ≤ 10000*calendarYear+101 &&
  10000*calendarYear+1231 ≤ m.lastBothQualifyStamp

-- Optional methods. Gross aggregates use the adjusted definition
-- including partnership shares, excluding cost of property sold.
-- Form 1040 Schedule SE, printed 2025 percentages. Keep amounts
-- exact in 1/30000 dollars to represent 2/3 without rounding.
structure Method where
  farm : Bool
  nonfarm : Bool
  farmGross : Nat
  nonfarmGross : Nat
  farmNet : Int
  nonfarmNet : Int
  previousThreeMeeting400 : Nat
  previousNonfarmUses : Nat
  churchWages : Nat

def permitted (m : Method) :=
  (!m.farm || m.farmGross ≤ 10860 || m.farmNet < 7840) &&
  (!m.nonfarm || (m.nonfarmNet < 7840 && 100000*m.nonfarmNet < 72189*m.nonfarmGross &&
    2 ≤ m.previousThreeMeeting400 && m.previousThreeMeeting400 ≤ 3 && m.previousNonfarmUses < 5))

def optional30k (m : Method) : Nat :=
  min (7240*30000)
    ((if m.farm then 20000*m.farmGross else 0)+(if m.nonfarm then 20000*m.nonfarmGross else 0))

def ordinary30k (m : Method) : Int :=
  let net := (if m.farm then 0 else m.farmNet)+(if m.nonfarm then 0 else m.nonfarmNet)
  (if net > 0 then net*27705 else net*30000)+optional30k m

def floor30k (minimum : Nat) (a : Int) := if a < 30000*minimum then 0 else a.toNat

def form30k (m : Method) := floor30k 400 (ordinary30k m) + floor30k 100 (27705*m.churchWages)

theorem optional_limit (m : Method) : optional30k m ≤ 7240*30000 := Nat.min_le_left _ _

theorem ministry_does_not_pool (m : Method) (low : ordinary30k m < 400*30000) :
    form30k m = floor30k 100 (27705*m.churchWages) := by
  unfold form30k floor30k; split <;> omega

theorem regular_base (m : Method) (f : m.farm = false) (n : m.nonfarm = false)
    (c : m.churchWages = 0) :
    (form30k m : Int) = 3*A.seIncome10k (m.farmNet+m.nonfarmNet) := by
  simp [form30k,ordinary30k,optional30k,floor30k,A.seIncome10k,A.nese10k,f,n,c]
  split <;> split <;> omega

structure Coverage where
  nonresidentAlien : Bool
  specifiedPossessionResident : Bool
  agreementRequiresUS : Bool
  effectiveSectExemption : Bool

def covered (c : Coverage) :=
  (!c.nonresidentAlien || c.specifiedPossessionResident || c.agreementRequiresUS) && !c.effectiveSectExemption

inductive Inquiry where
  | base (c : Coverage) (m : Method) (socialWages : Nat)
  | contribution (service : Occupation) (items : List (Item × Int))
  | ministry (m : Ministry)
  | objection (o : Objection)
  | venture (total : Nat) (a : Allocation)
  | partner (share : Int) (firstIsPartner : Bool)

inductive Treatment where
  | methodUnavailable | amounts30k (social medical : Nat)
  | contributes (a : Int)
  | irrevocable (fromYear : Option Nat)
  | exempt2025 (yes : Bool)
  | spousePart (n : Option Nat)
  | assigns (first spouse : Int)

def treatment : Inquiry → Treatment
  | .base c m w =>
    if !covered c then .amounts30k 0 0
    else if !permitted m then .methodUnavailable else
    let net := form30k m
    .amounts30k (min net ((176100-w)*30000)) net
  | .contribution s items => .contributes (if serves s then
      (items.map fun (i,amt) => if count i then amt else 0).sum else 0)
  | .ministry m => .irrevocable (irrevocableFrom m)
  | .objection o => .exempt2025 (sectExempt o 2025)
  | .venture total a => .spousePart (share total a)
  | .partner amt first => if first then .assigns amt 0 else .assigns 0 amt

def definitions : Article "US:1402" := ⟨direct (fun _ => true) treatment⟩

structure Income where
  filing : Filing
  ss30k : Nat
  medicare30k : Nat
  totalizedSocial30k : Nat
  totalizedMedical30k : Nat
  medicareWages : Nat

-- Standalone exact §1401 charge on income established under
-- §1402. In MFJ the capped bases are per-individual while 8959
-- uses the joint floor and covered earnings of both spouses.
def charge (x : Income) :=
  let ss := x.ss30k-x.totalizedSocial30k
  let med := x.medicare30k-x.totalizedMedical30k
  let over := med-30000*((A.amtThreshold x.filing).toNat-x.medicareWages)
  (124*ss+29*med+9*over : Rat)/30000000

def impose : Article "US:1401" := ⟨direct (fun x => x.totalizedMedical30k ≤ x.medicare30k &&
  x.totalizedSocial30k ≤ x.ss30k && x.ss30k ≤ x.medicare30k) charge⟩

theorem treaty (x : Income) (hs : x.totalizedSocial30k = x.ss30k)
    (hm : x.totalizedMedical30k = x.medicare30k) : charge x = 0 := by
  simp [charge,hs,hm]
  decide +kernel

def references : Article "US:1403" := ⟨direct (fun _ : Unit => true) (fun _ =>
  ("Self-Employment Contributions Act of 1954",6017,7651))⟩

def fileSE (nonresidentAlien : Bool) (net30k : Int) := !nonresidentAlien && 400*30000 ≤ net30k

def returns : Article "US:6017" := ⟨direct (fun _ : Bool × Int × Option Earnings => true)
  (fun p => (fileSE p.1 p.2.1,p.2.2.map tax))⟩

end TaxLaw.SE
