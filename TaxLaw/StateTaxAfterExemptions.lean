import TaxLaw.IndexedPersonalUnits
import TaxLaw.MeasuredEarnings
import TaxLaw.ItemizedLimits
import TaxLaw.CreditOrCashRefund

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw
deriving instance Repr,ToJson,FromJson for Definitions.StateLimit

def oneFamilyCredit (e : ParentLaw.CareHome × Nat) : List EstimateLine :=
  let (q,year) := e
  let selected := ParentLaw.choice q
  let v := ParentLaw.credit170 q
  let valid := v.isSome && year ≥ 1987
  let child := valid && selected == .jointCustody
  let parent := valid && year ≥ 1988 && selected == .dependentParent
  let any := child || parent
  let calculated := California.percent q.line35 30
  let max2025 := indexed25 592
  let current := year == 2025
  [baseLine (current && valid) ((v.map fun x => x.2.toNat).getD 0) ++
    baseLine (year == 1987 && child) (min 200 calculated.toNat) ++
    missingEstimate (v.isNone || (!current && year ≥ 1988)) "Review household cost and this year's indexed ceiling.",
   taxLine (year == 1987 && child) "Joint custody.",
   taxLine (year ≥ 1988 && any) "One family credit even if both grounds apply.",
   taxLine child "Joint custody.", taxLine parent "Dependent parent.",
   baseLine (year == 1987) 200 ++ baseLine current max2025,
   taxLine (year ≥ 1988) "Index the prior ceiling to the nearest dollar.",
   quarterDate (year ≥ 1988) ⟨year,8,1⟩, [clause current False (.rate 103 100)],baseLine current max2025,
   taxLine child "All custody conditions met.",
   taxLine (q.filing == .single || q.filing == .mfs && q.separateAllYear) "Unmarried or filing separately and apart all year.",
   taxLine (valid && ParentLaw.hasChild q && q.order != .noQualifyingInstrument &&
     q.daysInClaimantsHome ≥ 146 && q.daysInClaimantsHome ≤ 219) "Qualifying custody and principal place of abode.",
   taxLine (Kin.maintains q.household) "Paid more than half of household cost.",
   taxUnless valid q.eligibleForHeadOrSurvivor "Neither head of household nor qualifying surviving spouse.",
   taxLine (ParentLaw.hasChild q) "Qualifying relation and any required dependent credit.",
   taxLine parent "Eligible under the dependent-parent ground.",
   taxLine (q.filing == .mfs) "Married filing separately.",
   taxLine q.separateLastSixMonths "Spouses lived apart the final six months.",
   taxLine ((ParentLaw.parentCost q).total > 0) "Dependent parent's main abode.",
   taxLine (Kin.maintains (ParentLaw.parentCost q)) "Paid more than half of the applicable home's cost.",
   taxUnless valid q.eligibleForHeadOrSurvivor "Neither head of household nor qualifying surviving spouse."]

def seniorHomeRows (x : PersonalCredit.FormerHead) : List EstimateLine :=
  let linked := PersonalCredit.recent x.headYearForSamePerson && PersonalCredit.recent x.deathYear
  let under := x.adjusted ≤ indexed25 95779
  let yes := linked && x.age ≥ 65 && under
  [baseLine true (ParentLaw.formerAmount x).toNat ++
    [clause yes False (.rate 2 100)] ++ taxLine yes "FTB 2025 Form 540 worksheet limit is $1,860.",
   taxLine true "Index the income threshold.",cpiDelivery,indexFactor25,baseLine true (indexed25 95779),
   taxLine yes "Senior head credit eligible.",taxLine (x.age ≥ 65) "Reached age 65.",
   taxLine linked "Recent qualifying head of household and the same person's death.",
   taxLine under "AGI within the indexed limit."]

def partialCreditRows (x : ExchangeGainLaw.Claimed) : List EstimateLine :=
  let n := ExchangeGainLaw.limitClaim x
  [baseLine (x.kind == .normal && n.join.isSome) (n.join.getD 0) ++
    taxLine (x.kind == .otherState || x.kind == .renter) "Apply the section-specific apportionment." ++
    missingEstimate n.isNone "Positive total taxable income is required.",
   baseLine (x.kind == .whollyCalifornia || x.kind == .pte) x.allowableAfterPhaseout]

def disabilityRefundRows (q : Incentives.DisabilityInsurance) : List EstimateLine :=
  let approved := !q.deniedByFTB
  [baseLine approved (min q.entitlementUnderUIC1176 q.taxAfterOther) ++
    baseLine approved (q.entitlementUnderUIC1176-q.taxAfterOther),
   taxLine q.deniedByFTB "Notify claimant. No remedy under this part." ++
     taxUnless q.deniedByFTB q.protestedUnderUIC1176_5 "Final disallowance." ++
     taxLine (q.deniedByFTB && q.protestedUnderUIC1176_5) "Protest before the Director of Employment Development."]

def stateExpenseRows (q : ParentLaw.Earnings) : List EstimateLine :=
  let net := ParentLaw.withAdjustments true q
  let teachers := q.items.any (fun i => match i.basis with | .classroom _ => true | _ => false)
  let fees := q.items.any (fun i => match i.basis with | .proceeding p => Definitions.category21 p.kind | _ => false)
  [[clause net.isSome False (.signedDollars (net.getD 0))] ++
    missingEstimate net.isNone "Verify the state amounts and remove duplicate items.",
   baseLine teachers 0,baseLine fees 0]

def ordinaryBaseRows (q : Definitions.Deductions × Bool) : List EstimateLine :=
  [[clause True False (.signedDollars (ParentLaw.adjustedTaxBase true q.1))],
   taxLine q.2 "Remove qualifying utility-loan interest from the §67(a) 2% floor.",
   baseLine (q.1.individual && !q.1.itemizesByValidElection) (ParentLaw.standardAmount true q.1.facts).toNat]

def standardDeductionRows (x : Definitions.DeductionFacts) : List EstimateLine :=
  let small := California.narrow x.household.filing
  let amount := (ParentLaw.standardAmount true x).toNat
  [baseLine true amount,baseLine small (indexed25 5540),baseLine (!small) (2*indexed25 5540),
   taxLine (amount > 0) "In lieu of deductions other than adjustments to gross income.",
   taxLine true "Use the state amount in place of §63(c) and (f).",
   baseLine (x.household.canBeClaimedAsDependent || x.spouseDependent) amount,
   taxLine true "Index the prior basic amount.",cpiDelivery,indexFactor25,
   baseLine true (indexed25 5540),baseLine true (2*indexed25 5540)]

def stateItemizedLimitRows (x : Definitions.StateLimit) : List EstimateLine :=
  let usable := x.protectedBySpecifiedFederal68c ≥ 0 && x.itemizedAfterOtherLimits ≥ x.protectedBySpecifiedFederal68c
  [baseLine usable (Definitions.reduction x).toNat ++
    missingEstimate (!usable) "Separate the protected items after applying other limits.",
   [clause True False (.rate 6 100)],baseLine true (Definitions.originalCA x.filing),
   baseLine true (indexed25 (priorThreshold x.filing)),
   taxLine true "Do not suspend the limit under §68(f)."]

theorem both_family_grounds :
    ParentLaw.credit170 (ParentLaw.parallelHomes 219) = some (.jointCustody,610) ∧
    ParentLaw.credit170 (ParentLaw.parallelHomes 220) = some (.dependentParent,610) ∧
    ParentLaw.credit170 {(ParentLaw.parallelHomes 220) with dependentParentsPrincipalAbode := .none} = some (.noClaim,0) := by
  decide +kernel
end TaxLaw.IncomeDeductionsLaw
