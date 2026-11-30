import TaxLaw.FirstEducationDeductions

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California (Date)

structure CountyFireBudget where
  year : Nat
  county : String
  census1990 : Nat
  taxBillFire1977 : Bool
  continuedFromGeneralFund : Bool
  subcountyAndReported : Bool
  submitted : Date
  tax1977 : Nat
  budget1978 : Nat
  article13ALoss : Nat
  generalFire1993 : Nat
  augmentation1992 : Nat
  taxBaseChange1978PPM : Nat
  assessedChange1993PPM : Nat
  allCountyShortfallsDollars : Nat
  directed1995 : Bool
  deriving Repr, ToJson, FromJson

def fireBudgetEligible (q : CountyFireBudget) :=
  q.census1990 < 350000 && q.taxBillFire1977 && q.continuedFromGeneralFund && q.subcountyAndReported

-- Carry both valuation factors through the computation before dividing.
def oldFireAllocation (q : CountyFireBudget) :=
  q.tax1977*q.taxBaseChange1978PPM - q.article13ALoss*1000000

def projectedFireTax (q : CountyFireBudget) :=
  oldFireAllocation q*q.assessedChange1993PPM + q.augmentation1992*1038*1000000000

def fireGapScaled (q : CountyFireBudget) :=
  q.generalFire1993*1000000000000-projectedFireTax q

def namedFireReduction (name : String) : Nat :=
  if name == "Madera" then 100000 else if name == "Tulare" then 200000 else 0

def supportsFireClaim (q : CountyFireBudget) :=
  fireBudgetEligible q && q.submitted.valid && q.submitted.stamp <= 19931101 &&
    fireGapScaled q <= q.allCountyShortfallsDollars * 1000000000000

def cappedFireGrant (q : CountyFireBudget) : Nat × Nat :=
  let gap := fireGapScaled q
  if !supportsFireClaim q then (0,1)
  else if q.allCountyShortfallsDollars <= 4000000 then (gap,2000000000000)
  else (gap*2000000,q.allCountyShortfallsDollars*1000000000000)

def publicSafetyTopUp (q : CountyFireBudget) : Nat × Nat :=
  if !supportsFireClaim q || !q.directed1995 || q.allCountyShortfallsDollars <= 2000000 then (0,1)
  else
    let (a,d) := cappedFireGrant q
    let difference := fireGapScaled q*d-a*1000000000000
    (min difference (1550000*d*1000000000000),d*1000000000000)

def fireProgramOffsets (q : CountyFireBudget) : List Finding :=
  let first := q.year == 1993
  let eligible := first && fireBudgetEligible q
  let timely := first && supportsFireClaim q
  let (grant,d) := cappedFireGrant q
  let gap := fireGapScaled q
  let special := namedFireReduction q.county
  [shareIf first (grant+special*d) d ++ instructionIf (q.year > 1993) "Retain fire adjustments in later allocations.",
   instructionIf eligible "Subcounty services reported, 1977 levy and 1993 general funding, census count below 350000.",
   dateIf eligible ⟨1993,11,1⟩,
   amountIf eligible q.tax1977,
   amountIf eligible q.budget1978,
   amountIf eligible q.article13ALoss,
   amountIf eligible q.generalFire1993,
   amountIf eligible q.augmentation1992,
   instructionIf timely "Calculate with timely county data." ++ reviewIf (eligible && !timely) "Check submission date and statewide total.",
   shareIf timely (q.tax1977*q.taxBaseChange1978PPM) 1000000,
   shareIf timely (oldFireAllocation q) 1000000,
   shareIf timely (oldFireAllocation q*q.assessedChange1993PPM) 1000000000000,
   shareIf timely (q.augmentation1992*1038) 1000,
   shareIf timely (projectedFireTax q) 1000000000000,
   shareIf timely gap 1000000000000,
   amountIf timely q.allCountyShortfallsDollars,
   shareIf timely (gap*2000000) (max 2000000 q.allCountyShortfallsDollars*1000000000000) ++ instructionIf timely "Prorate statewide excess.",
   dateIf timely ⟨1994,1,15⟩ ++ shareIf timely grant d ++ instructionIf timely "Notify county, subject also to individual half ceiling.",
   amountIf (first && special > 0) special]

def specialSafetyGrant (q : CountyFireBudget) : List Finding :=
  let subject := supportsFireClaim q && q.allCountyShortfallsDollars > 2000000
  let first := subject && q.year == 1995
  let issue := first && q.directed1995
  let (award,d) := publicSafetyTopUp q
  let (prior,den) := cappedFireGrant q
  [shareIf issue award d ++ instructionIf issue "Directed increase subject to 1550000 dollar ceiling.",
   shareIf first (fireGapScaled q) 1000000000000,
   shareIf first prior den,
   instructionIf issue "Reduce ERAF equally. Spend only on public safety.",
   instructionIf first "Director computes difference and promptly notifies supervisors in writing.",
   instructionIf subject "Eligible county subject to statewide proration.",
   instructionIf (subject && q.directed1995 && q.year >= 1996) "Carry adjusted allocation unless statute displaces."]

structure HillsFireOffset where
  year : Nat
  cityOrCountyAndCertifiedFire : Bool
  originalAffectedValue1991 : Nat
  totalTaxRateBps : Nat
  actualPropertyRevenue1992 : Nat
  deriving Repr, ToJson, FromJson

def hillsCertifiedOffset (q : HillsFireOffset) :=
  if q.cityOrCountyAndCertifiedFire then
    q.originalAffectedValue1991*102*q.totalTaxRateBps-q.actualPropertyRevenue1992*1000000 else 0

def october1991Reassessment (q : HillsFireOffset) : List Finding :=
  let amount := hillsCertifiedOffset q
  [shareIf (q.year == 1993) amount 1000000 ++
     instructionIf q.cityOrCountyAndCertifiedFire "Certify October 1991 Oakland/Berkeley fire loss including excess-rate tax. Subtract in 1993.",
   shareIf (1994 ≤ q.year && q.year ≤ 1996) amount 3000000 ++
     instructionIf (1994 ≤ q.year && q.year ≤ 1996) "Increase prior local allocation by one third each year."]

structure WaterCompliance where
  year : Nat
  chapter13950 : Bool
  establishedCostThisYear : Nat
  earlierReductionOnCosts : Nat
  allComplianceCosts : Nat
  actualAuditorCosts : Nat
  deriving Repr, ToJson, FromJson

def waterQualityCosts (q : WaterCompliance) : List Finding :=
  let active := q.chapter13950 && q.year ≥ 1993
  [amountIf (active && q.year == 1993) q.earlierReductionOnCosts ++ amountIf active q.establishedCostThisYear ++
     instructionIf active "Restore 1992 loss in 1993 and remove current costs from base subject to interjurisdictional shift.",
   instructionIf active "Apply certified compliance definitions.",
   instructionIf q.chapter13950 "Qualifying district subject to Water Code chapter 12.",
   amountIf active q.establishedCostThisYear ++
     instructionIf active "Include audited costs and reserves for nongrowth replacement and environmental purposes.",
   shareIf active (q.establishedCostThisYear*q.actualAuditorCosts) q.allComplianceCosts]

def firstAlternativeMethod (q : Nat × Nat × Nat × Nat) : List Finding :=
  let (year,first,gain,shift) := q
  let applies := year == first && first >= 1994
  [amountIf applies (Allot.alternative year first gain shift) ++
     instructionIf applies "Subtract qualifying additional non-excess school and ERAF revenue up to remaining 1993 shift.",
   instructionIf true "Use first-year county test.",
   instructionIf (first >= 1994) "County first implements chapter 2 distribution from fiscal 1994.",
   countIf applies first]

def highFireSpending (year all : Nat) : CountyFireBudget :=
  ⟨year,"Madera",183000,true,true,true,⟨1993,11,1⟩,500000,300000,250000,
    3510380,10000,1000000,2000000,all,true⟩

def safetyTopUpExample (all : Nat) :=
  let (n,d) := publicSafetyTopUp (highFireSpending 1995 all)
  n/d

theorem local_and_statewide_limits_both_bind :
    safetyTopUpExample 3200000 = 1500000 ∧
    safetyTopUpExample 6000000 = 1550000 := by decide +kernel

theorem old_public_safety_obeys_same_ceiling :
    Allot.publicSafety.rule.run ⟨some true,(1995,true,3000000,1000000)⟩ =
      SourceReading.Decision.effect
       (1550000,"From education fund to public safety only. Carry forward except where displaced.") := rfl
end TaxLaw.CorporateEarningsLaw
