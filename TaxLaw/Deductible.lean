import TaxLaw.GrossIncome
import TaxLaw.SeparateDeduction
namespace TaxLaw.Definitions
open SourceReading TaxCode.Individual Lean

theorem sight_boundary :
    blind ⟨20,200,201⟩ = true ∧ blind ⟨20,199,201⟩ = false ∧
    blind ⟨20,199,200⟩ = true := by decide +kernel

structure Status where
  marriedAtYearEndOrSpouseDeath : Bool
  divorceOrSeparateMaintenanceDecree : Bool
  filesSeparate : Bool
  homeIsMainHomeOfChild152fForMoreThanHalfYear : Bool
  entitled151Disregarding152e : Bool
  householdCost : Nat
  ownCost : Nat
  spouseAbsentAllLastSixMonths : Bool

def marriedA (m : Status) := m.marriedAtYearEndOrSpouseDeath && !m.divorceOrSeparateMaintenanceDecree
def apartB (m : Status) :=
  marriedA m && m.filesSeparate && m.homeIsMainHomeOfChild152fForMoreThanHalfYear &&
    m.entitled151Disregarding152e && 2*m.ownCost > m.householdCost && m.spouseAbsentAllLastSixMonths

def marital : Article "US:7703" :=
  ⟨direct (fun _ => true) (fun m => (marriedA m,marriedA m && !apartB m))⟩

structure Change where
  electionOnReturnAsPrescribed : Bool
  postFilingChange : Bool
  complianceWithRegulations : Bool
  spouseSeparateCorrespondingYear : Bool
  consistentSpouseChange : Bool
  bothConsentedInWritingToAttributableAssessmentDespiteLimitations : Bool
  correspondingSpouseTaxCompromised7122 : Bool

def availableElection (c : Change) :=
  if c.postFilingChange then c.complianceWithRegulations && !c.correspondingSpouseTaxCompromised7122 &&
    (!c.spouseSeparateCorrespondingYear || (c.consistentSpouseChange &&
      c.bothConsentedInWritingToAttributableAssessmentDespiteLimitations))
  else c.electionOnReturnAsPrescribed

-- For additions, ages and sight are evaluated at the legally
-- applicable close or death date. Marital status under §7703.
structure DeductionFacts where
  household : Household
  federal : B.Facts
  eitherItemizesCalifornia : Bool
  spouseDependent : Bool
  otherEarned : Nat
  nonresidentAlien : Bool
  shortAccountingChange443a1 : Bool
  estateTrustCommonTrustFundOrPartnership : Bool

def barred (p : DeductionFacts) (eitherItemizes : Bool) :=
  p.nonresidentAlien || p.shortAccountingChange443a1 || p.estateTrustCommonTrustFundOrPartnership ||
    (p.household.filing == .mfs && eitherItemizes)

def usStandard (p : DeductionFacts) :=
  if barred p (p.federal.spouseItemizes || p.federal.electItemize == some true) then 0 else
  Standard.standard p.household p.federal p.spouseDependent p.otherEarned

def caStandard (p : DeductionFacts) := if barred p p.eitherItemizesCalifornia then 0 else
  California.standard p.household p.spouseDependent p.otherEarned

inductive Deduction where
  | above | standard | personal151 | qualifiedBusiness199A | nonitemizer170p | tips224
  | overtime225 | interest163h4A | disaster165h6B | itemized
  deriving DecidableEq

-- Inputs already allowed by each cited section. §170(p) has no
-- 2025 application. Preserve negatives for carryover calculations.
def belowAmount (d : Deduction) (value : Nat) : Nat :=
  if d == .itemized || d == .above || d == .standard || d == .nonitemizer170p then 0 else value

structure Deductions where
  facts : DeductionFacts
  individual : Bool
  itemizesByValidElection : Bool
  gross : Int
  above : Nat
  itemsAfterLimits : Nat
  remainingAllowed : List (Deduction × Nat)

def taxable (d : Deductions) : Int :=
  let useItems := !d.individual || d.itemizesByValidElection
  let specials := (d.remainingAllowed.map fun p => belowAmount p.1 p.2).sum
  d.gross - d.above - (if useItems then (d.itemsAfterLimits : Int) else usStandard d.facts) - specials

inductive Question where
  | taxable (x : Deductions)
  | isItemized (k : Deduction)
  | election (q : Change)
  | sight (v : Vision)
  | standard (x : DeductionFacts)
  | basesForIndexation

inductive Answer where
  | amount (n : Int)
  | yes (b : Bool)
  | indexBases (dollarsYearAndBase : List (String × Nat × Nat)) (doubleJoint post2025Floor50 : Bool)

def usDefinition : Question → Answer
  | .taxable x => .amount (taxable x)
  | .isItemized k => .yes (k == .itemized)
  | .election q => .yes (availableElection q)
  | .sight v => .yes (blind v)
  | .standard x => .amount (usStandard x)
  | .basesForIndexation => .indexBases
    [("historical single",3000,1987),("historical HOH",4400,1987),("dependent floor",500,1987),
     ("earned add-on",250,1997),("additional married/survivor",600,1987),("additional otherwise",750,1987),
     ("2025 single",15750,2024),("2025 HOH",23625,2024)] true true

def taxableIncome : Article "US:63" := ⟨direct (fun _ => true) usDefinition⟩

-- CA does not import §63(c),(f) generally. Retain c(5),c(6)
-- subject to exceptions, dependent indexation and separate CCPI.
def indexCA (previous : Nat) (juneChangeBasisPoints : Int) :=
  ((previous * (10000 + juneChangeBasisPoints) + 5000) / 10000).toNat

def annualAmounts (year previous : Nat) (change : Int) :=
  let single := if year < 1988 then 1880 else indexCA previous change
  (single,2*single)

def caDeduction : Article "CA:17073.5" :=
  ⟨direct (fun _ => true) (fun p : DeductionFacts =>
    (caStandard p,annualAmounts 2025 5540 300,
     "Elect in lieu of all except AGI deductions. DIR June all-items change due annually by August 1. FTB reindexes."))⟩

def caTaxable (x : Deductions) : Int :=
  x.gross-x.above-(if !x.individual || x.itemizesByValidElection then (x.itemsAfterLimits:Int) else caStandard x.facts)

def caDefinition : Article "CA:17073" :=
  ⟨direct (fun _ => true) (fun x => (caTaxable x,
    "§63 except contrary state rules. §17208.1 interest is outside the miscellaneous floor."))⟩

theorem indexed_2025 :
    annualAmounts 2025 5540 300 = (5706,11412) ∧
      B.basicStandard .hoh = 23625 ∧ B.basicStandard .mfj = 31500 := by decide +kernel

inductive Category where
  | interest163 | taxes164 | casualtyTheftOrGaming165 | charity170or642c | medical213
  | impairment190b3necessaryAtWork162 | estate691c | personalAssetShortSale | claim1341
  | annuity72b3 | bond171 | cooperative216 | educator | caUtility17208 | caClaim17049
  | other
  deriving DecidableEq

def miscellaneous (ca : Bool) (year : Nat) (kind : Category) (n : Nat) : Bool :=
  match kind with
  | .educator => ca || year ≤ 2025
  | .caUtility17208 => !ca
  | .caClaim17049 => !ca || n ≤ 3000
  | .other => true
  | _ => false

def itemFloor (ca : Bool) (year : Nat) (agi : Int) (items : List (Category × Nat)) :=
  let misc := ((items.filter (fun p => miscellaneous ca year p.1 p.2)).map Prod.snd).sum
  let rest := (items.map Prod.snd).sum-misc
  let allowed := if !ca && year > 2017 then 0 else misc - (California.percent (max agi 0) 2).toNat
  (allowed,rest)

theorem suspended (i : Int) (xs : List (Category × Nat)) :
    (itemFloor false 2025 i xs).1 = 0 := rfl

structure Entity where
  regulatedInvestmentCompany : Bool
  continuousPublicOfferingOrRegularEstablishedMarketTrades : Bool
  minimumHoldersThroughoutYear : Nat
  netRedemptionAndRegulatedLowerRequirement : Option Nat
  cooperativeOrREIT : Bool
  estateOrTrust : Bool
  regulationsCoverFiduciary : Bool

def antiBypass (p : Entity) :=
  let n := min 500 (p.netRedemptionAndRegulatedLowerRequirement.getD 500)
  !(p.regulatedInvestmentCompany &&
    (p.continuousPublicOfferingOrRegularEstablishedMarketTrades || p.minimumHoldersThroughoutYear ≥ n)) &&
    !p.cooperativeOrREIT && (!p.estateOrTrust || p.regulationsCoverFiduciary)

inductive Miscellaneous where
  | items (agi : Int) (allowed : List (Category × Nat))
  | educator (x : Instructor) (deductedAlready : Nat)
  | indirect (e : Entity)
  | estateOrTrust (asIndividual : Int) (uniqueAdministration allowances642b651or661 : Nat)

inductive Limits where
  | allowedBefore162aDollarCap (subject other : Nat)
  | newException : Nat → Limits
  | secretaryMustProhibitIndirectDisallowedAndRequireReports : Bool → Limits
  | agiWithRequiredSubchapterJAdjustments : Int → Limits

def miscLimit (state : Bool) : Miscellaneous → Limits
  | .items agi items =>
    let (a,r) := itemFloor state 2025 agi items
    .allowedBefore162aDollarCap a r
  | .educator x d => .newException (supplementalEducator 2025 x d)
  | .indirect e => .secretaryMustProhibitIndirectDisallowedAndRequireReports (antiBypass e)
  | .estateOrTrust i admin other => .agiWithRequiredSubchapterJAdjustments (i-admin-other)

def miscRule : Article "US:67" := ⟨direct (fun _ => true) (miscLimit false)⟩
def caMisc : Article "CA:17076" := ⟨direct (fun _ => true) (miscLimit true)⟩

-- OLD §68(f) suspends the federal ceiling for 2025. PL 119-21
-- §70111(c) begins the printed 2/37 rule AFTER that year.
structure Overall where
  year : Nat
  individual : Bool
  taxableBeforeSection : Int
  itemizedAfterOtherLimits : Nat
  bracket37Starts : Int

def laterReduction37ths (x : Overall) :=
  2*min x.itemizedAfterOtherLimits
    (x.taxableBeforeSection + x.itemizedAfterOtherLimits - x.bracket37Starts).toNat

def overallRule : Article "US:68" :=
  ⟨direct (fun x => x.individual && x.year ≥ 2026) laterReduction37ths⟩

def originalCA : Filing → Nat
  | .single | .mfs => 100000
  | .hoh => 150000
  | .mfj | .qss => 200000

structure StateLimit where
  filing : Filing
  federalAGI : Int
  itemizedAfterOtherLimits : Int
  protectedBySpecifiedFederal68c : Int

def reduction (x : StateLimit) :=
  California.limitation x.filing x.federalAGI x.itemizedAfterOtherLimits x.protectedBySpecifiedFederal68c

def stateOverall : Article "CA:17077" :=
  ⟨direct (fun _ => true) (fun x : StateLimit =>
     (originalCA x.filing,California.threshold x.filing,reduction x,
      "Replace §68(b), reindex annually from 1992 under §17041(h), substitute 6%, §68(f) inapplicable"))⟩

theorem different_year (x : Overall) (yr : x.year = 2025) :
    overallRule.rule.run (Subject.mk (some true) x) = Decision.outside ∧
      reduction ⟨.single,352203,20000,2000⟩ = 6000 := by
  constructor
  · change applyWhen _ (x.individual && x.year ≥ 2026) _ = _
    simp [applyWhen,yr,unavailable]
  · decide +kernel

end TaxLaw.Definitions
