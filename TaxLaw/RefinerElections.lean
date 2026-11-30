import TaxLaw.ResidenceDeductions
import TaxLaw.DieselCostWindow

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
open California (Date)

-- The §§179B(e)/179C(g) allocations run by ownership, separately
-- from credit apportionment by patronage under §45H.
structure RefineryCoop where
  refinerPartIT : Bool := false
  directOwnersPartIT : Bool := false
  timelyAllocationElection : Bool := false
  fractionAllocatedBP : Nat := 0
  ownersEligibleShares : Nat := 0
  thisOwnerEligibleShares : Nat := 0
  writtenNoticeBeforeDue : Bool := false
  deriving Repr, ToJson, FromJson

def refinerAllocations (x : RefineryCoop) (applies : Bool) (n d : Nat) : List EstimateLine :=
  let ok := applies && x.refinerPartIT && x.directOwnersPartIT
  let valid := x.fractionAllocatedBP ≤ 10000 && 0 < x.ownersEligibleShares &&
    x.thisOwnerEligibleShares ≤ x.ownersEligibleShares
  let elect := ok && x.timelyAllocationElection
  let allocated := elect && valid
  let receives := allocated && x.thisOwnerEligibleShares*x.fractionAllocatedBP*n > 0
  [taxLine ok "A refiner cooperative with eligible cooperative owners may elect allocation.",
   taxLine (applies && x.refinerPartIT) "Part I of subchapter T applies to the refiner.",
   taxLine x.directOwnersPartIT "At least one direct cooperative owner is eligible.",
   shareLine allocated (n*(10000-x.fractionAllocatedBP)) (10000*d) ++
     shareLine allocated (n*x.fractionAllocatedBP*x.thisOwnerEligibleShares) (10000*d*x.ownersEligibleShares) ++
     taxLine allocated "Numbers are the retained and designated owner's shares. Do not reduce taxable income under §1382 for the allocation." ++
     missingEstimate (elect && !valid) "Verify ownership fractions and total amount shared.",
   taxLine elect "The timely election is irrevocable this year.",
   taxLine receives "Give written notice of the allocated amount before the return due date." ++
     missingEstimate (receives && !x.writtenNoticeBeforeDue) "Determine consequences of the missing or late notice."]

structure SulfurCost where
  -- Only properly capitalized costs of this facility belong on this list.
  facility : BusinessCreditsLaw.DieselFacility
  costsCapitalized : Bool
  taxableYear : Nat
  elect : Bool
  depreciable : Bool
  owners : RefineryCoop
  deriving Repr, ToJson, FromJson

def sulfurAccount (x : SulfurCost) :=
  let facility := x.facility
  BusinessCreditsLaw.refinerFuel {facility with
    complianceCosts:=facility.complianceCosts.filter (fun p => p.1.year == x.taxableYear)}
def expensing179B (x : SulfurCost) :=
  x.elect && x.costsCapitalized && x.facility.relatedRefineriesAndAmountsConfirmed &&
    x.facility.mustComply.valid && x.facility.complianceCosts.all (fun p => p.1.valid) &&
    (sulfurAccount x).smallRefinerEligible
def sulfurFactor (barrels : Nat) := 50000-(barrels-155000)
def sulfurNumerator (x : SulfurCost) :=
  let a := sulfurAccount x
  if expensing179B x then 3*a.costs*sulfurFactor a.runs2002 else 0

theorem refining_rate_endpoints (b : Nat) :
    (b ≤ 155000 → sulfurFactor b = 50000) ∧ (205000 ≤ b → sulfurFactor b = 0) := by
  unfold sulfurFactor
  omega

def sulfurRows (x : SulfurCost) : List EstimateLine :=
  let a := expensing179B x
  let n := sulfurNumerator x
  let bp := (sulfurAccount x).runs2002
  [shareLine a n 200000,
   taxLine (a && bp > 155000) ("Deductible share of cost = " ++ toString (3*sulfurFactor bp) ++ "/200000."),
   shareLine a n 200000 ++ taxLine a "Reduce basis by the cost expensed.",
   taxLine (a && x.depreciable) "Treat as §167 depreciation for §1245.",
   taxLine (a && n > 0) "Section 280B yields for this expense."] ++
     refinerAllocations x.owners a n 200000

def sulfurSample : SulfurCost :=
  ⟨{BusinessCreditsLaw.dieselNotice 3 with dailyRuns2002:=180000},true,2009,true,true,
   ⟨true,true,true,4000,100,25,true⟩⟩

theorem diesel_deduction_window :
    sulfurNumerator sulfurSample = 37500*200000 ∧
    sulfurNumerator {sulfurSample with taxableYear:=2010} = 0 := by decide +kernel

structure RefineryAsset where
  usAndPrimarilyProcessingQualifiedFuel : Bool
  originalUseIncludingLeaseback : Bool
  originalService : Date
  saleAndLeaseback : Option Date
  firstLeasedUse : Option Date
  placedByTaxpayer : Date
  separateRefinery : Bool
  qualifyingVolumeIncreaseBP : Nat
  unconventionalThroughputBP : Nat
  environmentalLawsMetWithoutWaiver : Bool
  bindingOnOrBeforeJune142005 : Bool
  bindingConstructionContract : Option Date
  selfConstructionStarted : Option Date
  primarilyToppingAsphaltLubeTerminalOrBlending : Bool
  solelyMandatedOrConsentDecree : Bool
  requiredReport : Bool
  electedOnReturnForServiceYear : Bool
  revocationWithConsent : Bool
  cost : Nat
  owners : RefineryCoop
  deriving Repr, ToJson, FromJson

def shortLeaseback (r : RefineryAsset) := r.originalService.valid && r.originalService.stamp > 20050808 &&
  r.saleAndLeaseback.any (fun s => s.valid && r.originalService.stamp ≤ s.stamp &&
    s.stamp ≤ (ISO.afterMonths r.originalService 3).stamp)
def qualifiesExpansion (r : RefineryAsset) :=
  r.qualifyingVolumeIncreaseBP ≥ 500 || r.unconventionalThroughputBP ≥ 2500

def refineryRows (r : RefineryAsset) : List EstimateLine :=
  let began := r.placedByTaxpayer
  let operative := began.valid && 20050808 < began.stamp && began.stamp < 20140101
  let original := r.originalUseIncludingLeaseback && r.originalService.valid &&
    (!shortLeaseback r || r.firstLeasedUse.any (fun d => d.valid &&
      (r.saleAndLeaseback.getD r.originalService).stamp ≤ d.stamp && d.stamp ≤ began.stamp))
  let contract := r.bindingConstructionContract.any fun d => d.valid && 20050614 < d.stamp && d.stamp < 20100101
  let build := r.selfConstructionStarted.any fun d => d.valid && 20050614 < d.stamp && d.stamp < 20100101
  let quick := operative && began.stamp < 20100101
  let meets := r.usAndPrimarilyProcessingQualifiedFuel && original && operative &&
    (r.separateRefinery || qualifiesExpansion r) && r.environmentalLawsMetWithoutWaiver &&
    !r.bindingOnOrBeforeJune142005 && (contract || build || quick)
  let excluded := r.primarilyToppingAsphaltLubeTerminalOrBlending || r.solelyMandatedOrConsentDecree
  let elect := r.electedOnReturnForServiceYear && !r.revocationWithConsent
  let allowed := elect && meets && !excluded && r.requiredReport
  [shareLine allowed r.cost 2,
   taxLine elect "Election on the return for the service year.",
   taxUnless r.electedOnReturnForServiceYear r.revocationWithConsent "Revocation requires consent.",
   taxLine meets "Qualified refinery property.",taxLine original "Original use starts with taxpayer.",
   quarterDate operative began,
   taxUnless (!r.separateRefinery) (!qualifiesExpansion r) "Passes the existing-refinery expansion test.",
   taxLine r.environmentalLawsMetWithoutWaiver "Environmental compliance as of service.",
   taxLine r.bindingOnOrBeforeJune142005 "Disqualified by prior binding contract.",
   quarterDate contract (r.bindingConstructionContract.getD began),quarterDate quick began,
   quarterDate build (r.selfConstructionStarted.getD began),
   taxLine (shortLeaseback r) "Apply the original-use timing rule.",
   quarterDate (r.originalService.valid && 20050808 < r.originalService.stamp) r.originalService,
   quarterDate (shortLeaseback r) (r.saleAndLeaseback.getD began),
   quarterDate (shortLeaseback r && r.firstLeasedUse.isSome) (r.firstLeasedUse.getD began) ++
     missingEstimate (shortLeaseback r && !original) "Verify original use at or after first leaseback use.",
   taxLine operative "Disregard a Clean Air Act waiver.",
   taxLine r.usAndPrimarilyProcessingQualifiedFuel "U.S. refinery for qualifying liquid fuel.",
   taxLine (qualifiesExpansion r) "Existing capacity expansion qualifies.",
   taxLine (r.qualifyingVolumeIncreaseBP ≥ 500) "At least 5% daily output increase excluding asphalt and lube oil.",
   taxLine (r.unconventionalThroughputBP ≥ 2500) "At least 25% daily qualifying throughput.",
   taxLine excluded "Disallow the expense.",
   taxLine r.primarilyToppingAsphaltLubeTerminalOrBlending "Excluded primary facility purpose.",
   taxLine r.solelyMandatedOrConsentDecree "Built solely under governmental mandate."] ++
     refinerAllocations r.owners allowed r.cost 2 ++
     [taxLine (!r.requiredReport) "Deduction denied without required operational report."]

def refinerySample : RefineryAsset :=
  ⟨true,true,⟨2013,12,30⟩,none,none,⟨2013,12,30⟩,false,500,1300,true,false,
   some ⟨2009,12,31⟩,none,false,false,true,true,false,200000,{}⟩

end TaxLaw.IncomeDeductionsLaw
