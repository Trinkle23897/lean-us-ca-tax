import TaxLaw.MarketEntries
import TaxLaw.EarningsAndGroupTax
import TaxLaw.ControlledEmployers
import TaxLaw.ElectionContinuityForS

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
inductive OwnershipRoute where
  | direct | option | partner | trustBeneficiary | grantor | corporate | spouse | youngFamily | extendedFamily
  deriving Repr, DecidableEq, ToJson, FromJson

inductive ExcludedInGroup where
  | regular | preferred | treasury | employeeTrust | officer | principal | restrictedEmployee | exemptControlled
  deriving Repr, DecidableEq, ToJson, FromJson
structure IndirectShares where
  route : OwnershipRoute
  classOf : ExcludedInGroup
  lot : Nat
  capitalBP : Nat
  profitsBP : Nat
  valueOrActuarialBP : Nat
  independentlyOwnedBP : Nat
  relevantAge : Nat
  parentOrFiveBp : Nat
  spousePassiveBp : Nat
  overlappingOption : Bool
  parentTest : Bool
  exemptEmployeeTrust : Bool
  legalSeparation : Bool
  employedManagedDirector : Bool
  spouseRestriction : Bool
  familyAlreadyAttributed : Bool
  adopted : Bool
  eligibleEmployee : Bool
  reciprocalPurchase : Bool
  neededForMembership : Bool
  deriving Repr, ToJson, FromJson

structure FranchisedSeller where
  agreement : Bool
  employeeBuyout : Bool
  reasonablePrice : Bool
  purchaseFromProfits : Bool
  employeeBp : Nat
  inventoryFromGroupBp : Nat
  daysAll : Nat
  deriving Repr, ToJson, FromJson

structure ComponentMembership where
  atCutoff : Bool
  participated : Bool
  exempt : Bool
  nonzeroOrTaxable511 : Bool
  foreign881 : Bool
  life801 : Bool
  separateInsuranceGroup : Bool
  overlapping : Bool
  designatedHere : Bool
  shortYear : Bool
  oneIsPersonalService : Bool
  precedingDays : Nat
  memberDays : Nat
  memberCount : Nat
  index : Nat
  approvedAllocation : Option (List Nat)
  franchise : Option FranchisedSeller
  deriving Repr, ToJson, FromJson

def spouseOutsideGroup (x : IndirectShares) :=
  x.legalSeparation || (x.independentlyOwnedBP == 0 && !x.employedManagedDirector &&
    x.spousePassiveBp ≤ 5000 && !x.spouseRestriction)

def deemedShareBp (x : IndirectShares) : Nat :=
  let entity (b : Nat) := if b ≥ 500 then b else 0
  if x.overlappingOption then 10000 else match x.route with
  | .direct | .option => 10000
  | .partner => entity (max x.capitalBP x.profitsBP)
  | .trustBeneficiary => if x.exemptEmployeeTrust then 0 else entity x.valueOrActuarialBP
  | .grantor => if x.exemptEmployeeTrust then 0 else 10000
  | .corporate => if x.parentTest then 0 else entity x.valueOrActuarialBP
  | .spouse => if x.parentTest || x.familyAlreadyAttributed || spouseOutsideGroup x then 0 else 10000
  | .youngFamily =>
    if !x.parentTest && !x.familyAlreadyAttributed && x.relevantAge < 21 then 10000 else 0
  | .extendedFamily =>
    if !x.parentTest && !x.familyAlreadyAttributed && x.independentlyOwnedBP > 5000 then 10000 else 0

def excludedByControl (x : IndirectShares) :=
  if x.classOf == .preferred || x.classOf == .treasury then true
  else if x.neededForMembership || x.parentOrFiveBp < 5000 then false
  else match x.classOf with
    | .employeeTrust => x.parentTest || x.exemptEmployeeTrust
    | .officer => x.parentTest
    | .principal => x.parentTest && x.independentlyOwnedBP ≥ 500
    | .restrictedEmployee => x.eligibleEmployee && (x.parentTest || !x.reciprocalPurchase)
    | .exemptControlled => true
    | _ => false

def constructiveShare (x : IndirectShares) :=
  if [x.capitalBP,x.profitsBP,x.valueOrActuarialBP,x.independentlyOwnedBP,
        x.parentOrFiveBp,x.spousePassiveBp].any (· > 10000) then none else
  some (if excludedByControl x then 0 else x.lot*deemedShareBp x,10000)

def franchiseExcluded (x : ComponentMembership) :=
  x.franchise.any (fun c => c.agreement && c.employeeBuyout && c.reasonablePrice &&
    c.purchaseFromProfits && c.employeeBp > 2000 && c.inventoryFromGroupBp > 5000 &&
    2*c.daysAll ≥ x.precedingDays)

def controlMember (insuranceElection : Bool) (x : ComponentMembership) : Option Bool :=
  let excluded := (x.exempt && !x.nonzeroOrTaxable511) || x.foreign881 ||
    (x.life801 && !x.separateInsuranceGroup && !insuranceElection) || franchiseExcluded x ||
    (x.overlapping && !x.designatedHere)
  if x.memberDays > x.precedingDays || x.franchise.any (fun t =>
      t.daysAll > x.precedingDays || t.employeeBp > 10000 || t.inventoryFromGroupBp > 10000) then none
  else some (Elections.component x.atCutoff x.participated excluded x.precedingDays x.memberDays)

def apportionedCredit (q : ComponentMembership) : Option (Nat × Nat) :=
  let limit := Elections.oneGroupLimit q.oneIsPersonalService
  if q.memberCount == 0 || q.index ≥ q.memberCount then none
  else if q.shortYear then some (limit,q.memberCount)
  else match q.approvedAllocation with
       | none => some (limit,q.memberCount)
       | some shares => if shares.length == q.memberCount && shares.sum == limit
          then shares[q.index]?.map (fun a => (a,1)) else none

def class1563 : CompanyGroupLaw.CorporateClass → Nat
  | .exempt .. => 26
  | .life _ => 27
  | .foreign => 28
  | .subM => 29
  | .disc => 30
  | .sElection => 31
  | .borderEntity .. => 40
  | _ => 0

structure GroupLedgerInputs where
  memberIndex : Nat := 0
  securityRegulations : Bool := false
  combinedAtCommonParent : Bool := false
  noticeToOne : Bool := false
  reallocation : Bool := false
  chain : Elections.Group
  entities : CompanyGroupLaw.EntitySet
  lots : Option (List CompanyGroupLaw.ClassLot) := none
  former : Option CompanyGroupLaw.FormerExport := none
  procedure : Option CompanyGroupLaw.GroupProcedure := none
  dual : Option CompanyGroupLaw.DualSource := none
  life : Option CompanyGroupLaw.LifePool := none
  account : Option CompanyGroupLaw.ShareAccount := none
  preferred : Option CompanyGroupLaw.SubsidiaryIncome := none
  tax : Option CompanyGroupLaw.Allocations := none
  companies : Option StateCreditLaw.Companies := none
  siblings : Option StateCreditLaw.Siblings := none
  member : Option ComponentMembership := none
  route : Option IndirectShares := none
  deriving Repr, FromJson, ToJson

structure GroupBookTotals where
  chain : Option (Bool × Bool × Bool)
  classes : (List Bool × List String)
  excludedExport : Option Nat
  prescribed : Option Bool
  loss : Option (Nat × Nat)
  life : Option (Nat × Nat × Nat)
  account : Option (Option Int × Nat)
  protectedIncome : Option (Nat × Nat × Nat)
  sharing : Option CompanyGroupLaw.ShareTax
  parent : Option Bool
  sibling : Option Bool
  externalSiblings : Option Bool
  combined : Bool
  component : Option Bool
  indirect : Option (Nat × Nat)
  credit : Option (Nat × Nat)
  deriving Repr, DecidableEq, ToJson

def groupEarnings (x : GroupLedgerInputs) : GroupBookTotals :=
  let classes := CompanyGroupLaw.including x.entities
  let election := x.entities.effectiveElection1504c2
  let first := (x.lots.map CompanyGroupLaw.sharesHeld).getD x.chain.firstDirectLink
  let chain := if classes.1.length != x.chain.others.length+2 ||
      !x.lots.all (List.all · CompanyGroupLaw.validLot) then none else
    CompanyGroupLaw.linkCheck { x.chain with
      firstDirectLink := first, allIncludible := x.chain.allIncludible && classes.1.all id }
  let share := x.tax.bind fun t =>
    if chain.any (fun a => a.2.2) && t.requiredMembers.length == classes.1.length &&
      x.memberIndex < classes.1.length then CompanyGroupLaw.taxShares t else none
  let parent := x.companies.bind (StateCreditLaw.parentChain false)
  let siblings := x.siblings.bind (StateCreditLaw.relatedBusinesses false)
  let member := x.member.bind (controlMember election)
  { chain := chain
    classes := classes
    excludedExport := x.former.map (CompanyGroupLaw.removeDisc)
    prescribed := x.procedure.bind (CompanyGroupLaw.lawForGroup)
    loss := x.dual.map (CompanyGroupLaw.crossLoss)
    life := if election then x.life.bind CompanyGroupLaw.lifeOffset else none
    account := x.account.bind (CompanyGroupLaw.accountAdjustment)
    protectedIncome := x.preferred.bind (CompanyGroupLaw.guardIncome)
    sharing := share
    parent := parent
    sibling := siblings
    externalSiblings := x.siblings.bind (StateCreditLaw.relatedBusinesses true)
    combined := x.combinedAtCommonParent && parent == some true && siblings == some true
    component := member
    indirect := x.route.bind constructiveShare
    credit := if member == some true then x.member.bind apportionedCredit else none }

def applyGroupEarnings (x : GroupLedgerInputs) := some (groupEarnings x)

def cutoffMember : ComponentMembership :=
  ⟨false,true,false,false,false,false,false,false,true,false,false,364,182,3,0,none,none⟩

def ownerChains : GroupLedgerInputs :=
  let block : Elections.Holding := ⟨⟨80,100⟩,⟨80,100⟩⟩
  { chain := ⟨block,[block],true,some 61,false,true,true⟩, entities := ⟨[.domestic,.domestic,.domestic],false⟩,
    tax := some (CompanyGroupLaw.threeMembers none), member := some cutoffMember, reallocation := true,
    companies := some (StateCreditLaw.twoCompanies 8000), dual := some ⟨53000,true,true,false,false,false⟩ }

theorem former_member_at_half_year :
    (groupEarnings ownerChains).credit = some (250000,3) ∧
    controlMember false { cutoffMember with memberDays := 181 } = some false := by decide +kernel

theorem high_vote_without_high_value :
    let holding : Elections.Holding := ⟨⟨80,100⟩,⟨79,100⟩⟩
    let x := { ownerChains with chain := { ownerChains.chain with firstDirectLink := holding } }
    (groupEarnings x).chain = some (false,false,false) ∧ (groupEarnings x).parent = some true :=
  by decide +kernel

def groupMeasuresRows (x : GroupLedgerInputs) : TradeRows :=
  let v := groupEarnings x
  let ok (b : Bool) := traceIf b "Applicable"

  List.flatten
    [[[ok (v.prescribed.any (fun z => z))],
      [traceIf true "Subsection (b) repealed"],
      [centProjection v.life (fun z => z.1)],
      [centProjection v.life (fun z => z.2.2)],
      [cashProjection v.loss (fun z => z.2)],
      [ok (x.dual.any (fun z => z.domestic && z.foreignWorldwideOrResidenceTax))],
      [ok (x.dual.any (fun z => z.domestic && z.foreignWorldwideOrResidenceTax))],
      [ok (x.dual.any (fun z => z.nonForeignOffsetException))],
      [ok (x.dual.any (fun z => z.separateUnitUnderRegulations))],
      [traceIf x.dual.isSome "Apply section 1503(d) regulations"],
      [cashProjection (v.account.bind Prod.fst) id],
      [cashProjection (v.account.bind Prod.fst) id],
      [cashProjection x.account (fun z => z.incomeExcluded108-z.appliedAgainstNonBasisAttributes)]],
     List.replicate 4 [ok (x.account.any (fun z => z.sameGroupPastOrPresentDifferentMembers))],
     [[ok (x.account.any (fun z => z.stockOrSubstitutedBasis))],
      [ok (x.account.any (fun z => z.yearsOfConsolidation))],
      [cashProjection (v.account.bind Prod.fst) id]],
     List.replicate 3 [cashProjection x.account (fun z => z.preConsolidationAnd50cBasisCorrection)],
     [[cashProjection v.account (fun z => z.2)],
      [cashProjection v.protectedIncome (fun z => z.1)],
      [cashProjection v.protectedIncome (fun z => z.2.1)],
      [cashProjection v.protectedIncome (fun z => z.2.2)],
      [cashProjection v.protectedIncome (fun z => z.1)],
      [cashProjection v.protectedIncome (fun z => z.2.1)],
      [ok (x.preferred.any (fun z => z.fromAnotherMember && z.currentOrCarry == .nol172))],
      [ok (x.preferred.any (fun z => z.fromAnotherMember && z.currentOrCarry == .capital1212))],
      [cashProjection v.protectedIncome (fun z => z.2.2)],
      [cashProjection v.protectedIncome (fun z => z.1)],
      [cashProjection v.protectedIncome (fun z => z.1)],
      [cashProjection x.preferred (fun z => CompanyGroupLaw.separateTaxBase z)],
      [cashProjection x.preferred (fun z => z.capitalAnd1231)],
      [cashProjection x.preferred (fun z => z.separateBeforeCapital1231AndCarry)],
      [cashProjection x.preferred (fun z => z.regulatoryAdjustments)],
      [ok (x.preferred.any (fun z => z.groupFilingAndNotCommonParent))],
      [cashProjection x.preferred (fun z => (z.payments.map CompanyGroupLaw.protectedDividend).sum)],
      [ok (x.preferred.any (fun z => z.payments.any (fun a => a.issued.stamp > 19891117)))],
      [ok (x.preferred.any (fun z => z.payments.any CompanyGroupLaw.PreferredPayment.holderOutsideGroup))]],
     List.replicate 4 [checkIf x.preferred.isSome "Check indirect holding and avoidance regulations"]]

def groupChainsRows (x : GroupLedgerInputs) : TradeRows :=
  let v := groupEarnings x
  let ok (b : Bool) := traceIf b "Applicable"
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let first := (x.lots.map CompanyGroupLaw.sharesHeld).getD x.chain.firstDirectLink
  let lots := x.lots.getD []
  let election := x.entities.effectiveElection1504c2
  let anyClass (n : Nat) := x.entities.members.any (fun z => class1563 z == n)

  List.flatten
    [List.replicate 5 [ok (v.chain.any (fun z => z.1))],
     [[ok (Elections.affiliatedShares first)],
      [ok (Elections.eighty first.votes)],
      [ok (Elections.eighty first.value)]],
     List.replicate 3 [num x.chain.returningSameParentMonthAfterExitYear],
     [[ok (v.chain.any (fun z => z.2.1))],
      [ok x.chain.secretaryReentryWaiver],
      [countIf true ((lots.filter CompanyGroupLaw.ignoredClass).length)],
      [ok (lots.any CompanyGroupLaw.ClassLot.noVotingEntitlement)],
      [ok (lots.any CompanyGroupLaw.ClassLot.limitedPreferredNoMaterialGrowth)],
      [ok (lots.any CompanyGroupLaw.ClassLot.liquidationAndRedemptionWithinIssueAndPremium)],
      [ok (lots.any (fun a => !a.convertible))]],
     List.replicate 7 [checkIf x.securityRegulations "Apply warrant, value, timing and voting rules before measuring holdings"],
     [[countIf true ((x.entities.members.filter (CompanyGroupLaw.admitted x.entities)).length)],
      [ok (anyClass 26)],
      [ok (anyClass 27)],
      [ok (anyClass 28)],
      [ok (anyClass 29)],
      [ok (anyClass 30)],
      [ok (anyClass 31)],
      [ok (CompanyGroupLaw.lifeAlone x.entities)],
      [ok (CompanyGroupLaw.lifeAlone x.entities)],
      [ok election]],
     List.replicate 5 [countIf election v.classes.2.length],
     [[ok (anyClass 40)],
      [ok (CompanyGroupLaw.exemptAlone x.entities)],
      [cashProjection v.excludedExport (fun z => z)],
      [cashProjection x.former (fun z => z.unpreviouslyTaxedAccumulatedDistribution)],
      [cashProjection x.former (fun z => z.deemed1984act805b3)]]]

def groupCrossRows (x : GroupLedgerInputs) : TradeRows :=


  [[traceIf x.noticeToOne "Section 6503(a)(1)"],
   [traceIf x.reallocation "Section 482"]]

def groupApportionRows (x : GroupLedgerInputs) : TradeRows :=
  let v := groupEarnings x
  let ok (b : Bool) := traceIf b "Applicable"
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let method : Nat := match (x.tax.bind CompanyGroupLaw.Allocations.firstElectionOrPermittedChange).getD .income with | .income => 1 | .separateTax => 2 | .cappedIncome => 3 | .other .. => 4

  [[num (v.sharing.map (fun z => z.denominator))],
   [fractionProjection (v.sharing.filter (fun _ => method == 1)) (fun z => (((z.memberNumerators[x.memberIndex]?).getD 0 : Nat),z.denominator))],
   [fractionProjection (v.sharing.filter (fun _ => method == 2)) (fun z => (((z.memberNumerators[x.memberIndex]?).getD 0 : Nat),z.denominator))],
   [fractionProjection (v.sharing.filter (fun _ => method == 3)) (fun z => (((z.memberNumerators[x.memberIndex]?).getD 0 : Nat),z.denominator))],
   [fractionProjection (v.sharing.filter (fun _ => method == 4)) (fun z => (((z.memberNumerators[x.memberIndex]?).getD 0 : Nat),z.denominator))],
   [ok (x.tax.any (fun z => z.firstElectionOrPermittedChange.isNone))]]

def groupEarningsCapRows (x : GroupLedgerInputs) : TradeRows :=
  let v := groupEarnings x
  let short := x.member.any ComponentMembership.shortYear

  [[fractionProjection (v.credit.filter (fun _ => !short)) (fun z => ((z.1 : Int),z.2))],
   [fractionProjection (v.credit.filter (fun _ => short)) (fun z => ((z.1 : Int),z.2))]]

def controlByStockRows (x : GroupLedgerInputs) : TradeRows :=
  let v := groupEarnings x
  let ok (b : Bool) := traceIf b "Applicable"
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let election := x.entities.effectiveElection1504c2
  let insurance := x.member.any ComponentMembership.separateInsuranceGroup
  let seller := x.member.bind ComponentMembership.franchise
  let parent := x.route.any IndirectShares.parentTest
  let half := x.route.any (fun z => z.parentOrFiveBp ≥ 5000)
  let exclude (c : ExcludedInGroup) := x.route.any (fun z => excludedByControl z && z.classOf == c)
  let path (k : OwnershipRoute) := fractionProjection (v.indirect.filter (fun _ => x.route.any (fun z => z.route == k))) (fun z => ((z.1 : Int),z.2))

  List.flatten
    [[[ok (v.parent == some true || v.sibling == some true)]],
     List.replicate 3 [ok (v.parent.any (fun z => z))],
     [[ok (v.sibling.any (fun z => z))]],
     List.replicate 3 [ok v.combined],
     [[ok (insurance && !election)],
      [ok (v.component.any (fun z => z))],
      [ok (x.member.any (fun z => z.atCutoff && v.component == some true))],
      [ok (x.member.any (fun z => !z.atCutoff && v.component == some true))],
      [ok (v.component == some false)],
      [ok (x.member.any (fun z => 2*z.memberDays < z.precedingDays))],
      [ok (x.member.any (fun z => z.exempt && !z.nonzeroOrTaxable511))],
      [ok (x.member.any (fun z => z.foreign881))],
      [ok (x.member.any (fun z => z.life801 && !insurance && !election))],
      [ok (x.member.any (fun z => franchiseExcluded z))],
      [ok (x.member.any (fun z => z.participated))],
      [ok (x.member.any (fun z => z.participated))],
      [ok (x.member.any (fun z => !z.atCutoff))],
      [ok (v.component.any (fun z => z))],
      [ok (x.member.any (fun z => !z.atCutoff && v.component == some true))],
      [ok (x.member.any (fun z => z.overlapping && z.designatedHere))],
      [ok (x.route.any (fun z => excludedByControl z))],
      [ok (exclude .preferred)],
      [ok (exclude .treasury)],
      [ok (x.route.any (fun z => excludedByControl z))],
      [ok (parent && half)],
      [ok (parent && half && exclude .employeeTrust)],
      [ok (parent && half && (exclude .officer || exclude .principal))],
      [ok (parent && half && exclude .restrictedEmployee)],
      [ok (parent && half && exclude .exemptControlled)],
      [ok (!parent && half)],
      [ok (!parent && half && exclude .employeeTrust)],
      [ok (!parent && half && exclude .restrictedEmployee)],
      [ok (!parent && half && exclude .exemptControlled)],
      [ok parent],
      [path .direct],
      [ok parent],
      [ok (x.route.isSome && !parent)],
      [path .direct],
      [ok (x.route.isSome && !parent)],
      [path .option],
      [path .partner],
      [path .trustBeneficiary],
      [path .grantor],
      [ok (x.route.any (fun z => z.exemptEmployeeTrust))],
      [path .corporate],
      [path .spouse],
      [ok (x.route.any (fun z => z.independentlyOwnedBP == 0))],
      [ok (x.route.any (fun z => !z.employedManagedDirector))],
      [ok (x.route.any (fun z => z.spousePassiveBp ≤ 5000))],
      [ok (x.route.any (fun z => !z.spouseRestriction))],
      [path .youngFamily],
      [path .extendedFamily],
      [ok (x.route.any (fun z => z.adopted))],
      [ok (x.route.any (fun z => z.eligibleEmployee))],
      [fractionProjection v.indirect (fun z => ((z.1 : Int),z.2))],
      [ok (x.route.any (fun z => z.familyAlreadyAttributed))],
      [ok (x.route.any (fun z => z.overlappingOption))],
      [ok (x.route.any (fun z => z.overlappingOption))],
      [ok (x.member.any (fun z => z.overlapping))],
      [ok (x.route.any (fun z => z.neededForMembership))],
      [ok (x.member.any (fun z => franchiseExcluded z))],
      [ok (seller.any FranchisedSeller.agreement)],
      [ok (seller.any FranchisedSeller.employeeBuyout)],
      [ok (seller.any FranchisedSeller.employeeBuyout)],
      [ok (seller.any FranchisedSeller.reasonablePrice)],
      [ok (seller.any FranchisedSeller.purchaseFromProfits)],
      [ok (seller.any (fun z => z.employeeBp > 2000))],
      [ok (seller.any (fun z => z.inventoryFromGroupBp > 5000))],
      [num (seller.map FranchisedSeller.daysAll)],
      [ok (x.member.any (fun z => franchiseExcluded z))],
      [ok (v.externalSiblings.any (fun z => z))],
      [ok (v.externalSiblings.any (fun z => z))],
      [ok (x.siblings.any (fun z => z.minimumCoveredVoteOrValue ≥ 8000))],
      [ok (v.sibling.any (fun z => z))],
      [ok (v.externalSiblings.any (fun z => z))]]]

def groupTaxLinksCalcRule (k : String) (x : GroupLedgerInputs) : Option (Resolution GroupBookTotals) := do
  guard (["US:1503","US:1504","US:1505","US:1552","US:1561","US:1563"].contains k)
  let r ← applyGroupEarnings x
  return .onlyWhen true r r

theorem groupTaxLinksCalc_exact (k : String) (x : GroupLedgerInputs) (r : GroupBookTotals) :
    resolve (groupTaxLinksCalcRule k) x = some r ↔ permits (groupTaxLinksCalcRule k) x r :=
  prescribed_effect _ _ _

inductive GroupTaxLinksQuestion where
  | groupMeasures (facts : GroupLedgerInputs)
  | groupChains (facts : GroupLedgerInputs)
  | groupCross (facts : GroupLedgerInputs)
  | groupApportion (facts : GroupLedgerInputs)
  | groupEarningsCap (facts : GroupLedgerInputs)
  | controlByStock (facts : GroupLedgerInputs)
  deriving Repr, ToJson, FromJson

def groupTaxLinksPlan : GroupTaxLinksQuestion → Plan TradeEffect
  | .groupMeasures x => ⟨"US:1503",groupMeasuresRows x⟩
  | .groupChains x => ⟨"US:1504",groupChainsRows x⟩
  | .groupCross x => ⟨"US:1505",groupCrossRows x⟩
  | .groupApportion x => ⟨"US:1552",groupApportionRows x⟩
  | .groupEarningsCap x => ⟨"US:1561",groupEarningsCapRows x⟩
  | .controlByStock x => ⟨"US:1563",controlByStockRows x⟩

abbrev groupTaxLinksRule := readPlan groupTaxLinksPlan
theorem groupTaxLinks_cases (k : String) (x : GroupTaxLinksQuestion) (v : Judgments TradeEffect) :
    resolve (groupTaxLinksRule k) x = some v ↔ permits (groupTaxLinksRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
