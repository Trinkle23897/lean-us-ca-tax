import TaxLaw.MarketEntries
import TaxLaw.FormerBuiltInDates

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

def cashProjection {α : Type} (record : Option α) (amount : α → Int) :=
  valueIf record.isSome ((record.map amount).getD 0)

def centProjection {α : Type} (record : Option α) (amount : α → Nat) :=
  ratioIf record.isSome ((record.map amount).getD 0 : Nat) 100

def fractionProjection {α : Type} (record : Option α) (amount : α → Int × Nat) :=
  let v := (record.map amount).getD (0,1)
  ratioIf record.isSome v.1 v.2
inductive BarredInstitution where
  | unspecified | reserveBank | insurance | disc
  deriving Repr, DecidableEq, ToJson, FromJson

def alienOwner : SmallFirm.Shareholder → Bool
  | .individual alien => alien
  | _ => false

def firstEndDate (a b : Option Nat) :=
  match a,b with
  | some x,some y => some (min x y)
  | none,z | z,none => z

structure SElectionFacts where
  filing : SmallFirm.Filing
  asOf : California.Date
  lostOn : Option Nat := none
  priorElection : Bool
  barReason : BarredInstitution
  family : Option SubSLaw.FamilyGroup := none
  branch : Option SubSLaw.Branch := none
  sale : Option SubSLaw.LostSubsidiary := none
  holding : Option SubSLaw.TrustHolding := none
  debt : Option SubSLaw.StraightDebt := none
  charity : Option SubSLaw.CharityHolder := none
  director : Option SubSLaw.Director := none
  reserve : Option SubSLaw.ReserveChange := none
  single : Option SubSLaw.QSST := none
  multiple : Option SubSLaw.MultipleTrust := none
  years : Option SubSLaw.Three := none
  receipts : Option SubSLaw.Receipts := none
  shortYear : Option SubSLaw.BrokenYear := none
  relief : Option SubSLaw.Cure := none
  ballot : Option SmallFirm.Revocation := none
  period : Option SubSLaw.YearClose := none
  revision : Option SubSLaw.Revision := none
  item : Option SubSLaw.CorporateRule := none
  inventory : Option SubSLaw.StockGoods := none
  deriving Repr, FromJson, ToJson

structure SElectionSummary where
  status : Option SmallFirm.Result
  continues : Option Bool
  firstEnd : Option Nat
  endByVote : Option Nat
  endByIncome : Option Nat
  cure : Option (Bool × Bool × Bool)
  countAsOne : Option Bool
  usBranch : Option SubSLaw.CombineSub
  caBranch : Option SubSLaw.CombineSub
  successor : Option (Bool × Nat × Nat × Bool)
  owner : Option SubSLaw.AttributedTo
  charityUS : Option Bool
  debtIgnored : Option Bool
  single : Option (Bool × Bool)
  multiple : Option SubSLaw.TestedTrust
  receipts : Option SubSLaw.Counted
  split : Option SubSLaw.ShortItems
  yearPermitted : Option Bool
  transition : Option SubSLaw.After1982
  item : Option (Bool × Bool × Bool × Bool)
  payments : Option SubSLaw.PaymentPlan
  deriving Repr, DecidableEq, ToJson

def considerSElection (x : SElectionFacts) : SElectionSummary :=
  let remedy := x.relief.map (SubSLaw.cure false)
  let f := { x.filing with lateReliefApproved := x.filing.lateReliefApproved || remedy.any (fun z => z.1) }
  let status := SubSLaw.takesEffect f
  let three := (x.years.bind SubSLaw.noFourth).filter (· > 0)
  let voted := x.ballot.bind SubSLaw.stop
  let revoked := voted.join
  let restored := x.relief.any (fun q => q.kind == .endedForFailureOrIncome && (SubSLaw.cure false q).2.1)
  let stop := firstEndDate revoked (if restored then none else firstEndDate x.lostOn three)
  let missing := !x.asOf.valid2025 || x.asOf.stamp < f.taxYearBegins.stamp ||
    (x.years.isSome && (x.years.bind SubSLaw.noFourth).isNone) || (x.ballot.isSome && voted.isNone)
  let healed := x.relief.any (fun q => q.kind == .invalidOwnerOrConsent && (SubSLaw.cure false q).2.1)
  let continues := if missing then none else status.map fun t =>
    let active := x.priorElection || healed || t.effective == .thisYear
    let current := SmallFirm.small false x.asOf f.company
    let atFiling := x.asOf.stamp < f.filed.stamp || t.qualifiedAtFiling
    active && (healed || restored || (atFiling && current)) && !stop.any (· ≤ x.asOf.stamp)
  { status := status
    continues := continues
    firstEnd := stop
    endByVote := revoked
    endByIncome := three
    cure := remedy
    countAsOne := x.family.bind (SubSLaw.groupAsOne)
    usBranch := x.branch.bind (SubSLaw.inParent false)
    caBranch := x.branch.bind (SubSLaw.inParent true)
    successor := x.sale.bind (SubSLaw.successor)
    owner := x.holding.bind (SubSLaw.whom)
    charityUS := x.charity.map (SubSLaw.organization false)
    debtIgnored := x.debt.map (SubSLaw.disregardedInstrument)
    single := x.single.bind (SubSLaw.trustShares)
    multiple := x.multiple.map (SubSLaw.esbt false)
    receipts := x.receipts.bind (SubSLaw.countReceipts)
    split := x.shortYear.bind (SubSLaw.shortPeriods false)
    yearPermitted := x.period.bind (SubSLaw.acceptable)
    transition := x.revision.bind (SubSLaw.revision false)
    item := x.item.map (SubSLaw.ordinaryItems)
    payments := x.inventory.bind (SubSLaw.installments false) }

def applyConsiderSElection (x : SElectionFacts) := some (considerSElection x)

def ordinaryElection : SElectionFacts :=
  { filing := SmallFirm.trial 17, asOf := ⟨2025,12,31⟩, priorElection := false,
    barReason := .unspecified, inventory := some SubSLaw.closingStock, revision := some SubSLaw.oldHolder,
    period := some ⟨⟨2025,12,31⟩,false,none⟩ }

theorem majority_ends_s_election :
    (considerSElection { ordinaryElection with ballot := some (SubSLaw.ballots 50) }).continues = some true ∧
    (considerSElection { ordinaryElection with ballot := some (SubSLaw.ballots 51) }).continues = some false :=
  by decide +kernel

theorem continuing_election_requires_eligible_company :
    let active := {ordinaryElection with priorElection := true}
    let f := active.filing
    let barred := {f.company with stockClassesExcludingVotesAndStraightDebt := 2}
    (considerSElection active).continues = some true ∧
      (considerSElection {active with filing := {f with company := barred}}).continues = some false :=
  by decide +kernel

theorem earlier_termination_controlling (a b : Nat) :
    firstEndDate (some a) (some b) = some (min a b) := rfl

def qualifyElectionRows (x : SElectionFacts) : TradeRows :=
  let v := considerSElection x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let f := x.filing
  let c := f.company
  let blocked := c.bankReserveInsuranceOrDISC

  List.flatten
    [[[traceIf (v.continues == some true) "S election in force"],
      [traceIf (v.continues == some false) "Corporation outside S status"],
      [ok (SmallFirm.small false f.filed c), checkIf v.status.isNone "Review ownership, dates and federal/state classification"],
      [countIf (SmallFirm.count c > 100) (SmallFirm.count c)],
      [ok (c.owners.any (fun h => !SmallFirm.admits false f.filed h.typeOf))],
      [ok (c.owners.any (fun h => alienOwner h.typeOf))],
      [ok (c.stockClassesExcludingVotesAndStraightDebt > 1)],
      [ok blocked],
      [ok (blocked && x.barReason == .reserveBank)],
      [ok (blocked && x.barReason == .insurance)],
      [ok (blocked && x.barReason == .disc)]],
     List.replicate 3 [ok (v.usBranch.any (fun z => z.itemsLiabilitiesAttributed))],
     [[ok (v.usBranch.any (fun z => z.statusFollowsFederal))],
      [ok (x.branch.any (fun z => z.issued > 0 && z.owned == z.issued))],
      [ok (x.branch.any (fun z => z.validUSQSubElection))],
      [ok (v.successor.any (fun z => z.1))],
      [fractionProjection v.successor (fun z => ((z.2.1 : Int),z.2.2.1))],
      [fractionProjection v.successor (fun z => ((z.2.1 : Int),z.2.2.1))],
      [ok (v.successor.any (fun z => z.2.1 > 0))]],
     List.replicate 4 [ok (v.successor.any (fun z => z.2.2.2))],
     [[ok (x.branch.any (fun z => z.informationReturns61AIII && !z.secretaryExtendsToInformationReturns))],
      [ok (v.countAsOne.any (fun z => z))],
      [ok (x.family.any (fun z => z.spousesOrTheirEstatesOnly))],
      [ok (v.countAsOne.any (fun z => z))],
      [ok (v.countAsOne.any (fun z => z))],
      [ok (x.family.any (fun z => z.allFamilyLinksNow))],
      [ok (x.family.any (fun z => z.pathsToAncestor.any (fun p => p.length > 6)))],
      [num (x.family.map (fun z => SubSLaw.familyDate z))],
      [num (x.family.map (fun z => z.chosen))],
      [num (x.family.map (fun z => z.firstFamilyHolder))],
      [countIf x.family.isSome 20041022],
      [ok (x.family.any (fun z => z.pathsToAncestor.any (fun p => p.contains .adopted || p.contains .lawfulPlacement || p.contains .eligibleFoster)))],
      [ok (v.owner.any (fun z => z != .reject))],
      [ok (v.owner == some .grantor)],
      [ok (v.owner == some .grantorEstate)],
      [ok (v.owner == some .estateOfTestator)],
      [ok (v.owner == some .votingBeneficiaries)],
      [ok (v.multiple.any (fun z => z.eligible))],
      [ok (v.owner == some .accountOwner)],
      [ok (x.holding.any (fun z => z.foreignTrust))],
      [ok (v.owner.any (fun z => z != .reject))],
      [ok (v.owner == some .grantor)],
      [ok (v.owner == some .grantorEstate)],
      [ok (v.owner == some .estateOfTestator)],
      [ok (v.owner == some .votingBeneficiaries)],
      [num (v.multiple.map (fun z => if z.countTrustItself then 1 else z.holdersBeforeGrouping.length))],
      [ok (v.owner == some .accountOwner)],
      [ok (v.owner == some .individualEstate)],
      [traceIf (c.stockClassesExcludingVotesAndStraightDebt == 1) "Disregard voting-only differences"],
      [ok (v.debtIgnored.any (fun z => z))],
      [ok (x.debt.any (fun z => z.writtenUnconditionalDemandOrSpecifiedDateSumCertain))],
      [ok (x.debt.any (fun z => !z.profitBorrowerOrSimilarInterestOrTiming))],
      [ok (x.debt.any (fun z => !z.convertible))],
      [ok (x.debt.any (fun z => z.individualNonAlienEstatePermittedTrust || z.regularActiveLender))],
      [traceIf x.debt.isSome "Review debt regulations"],
      [ok (v.charityUS.any (fun z => z))],
      [ok (x.charity.any (fun z => z.plan401 || z.charity501c3))],
      [ok (x.charity.any (fun z => z.exempt501a))],
      [ok (v.charityUS.any (fun z => z))]],
     List.replicate 3 [ok (v.single.any (fun z => z.1))],
     [[ok (v.single.any (fun z => z.2))],
      [ok (x.single.any (fun z => z.beneficiaryOrRepresentativeByIssuer))],
      [ok (x.single.any (fun z => z.beneficiaryOrRepresentativeByIssuer))],
      [ok (x.single.any (fun z => z.successorRefusedInPrescribedForm))],
      [ok (x.single.any (fun z => z.successorRefusedInPrescribedForm))],
      [ok (x.single.any (fun z => z.revokedWithConsent))],
      [day (x.single.map (fun z => SubSLaw.trustCut z))],
      [ok (x.single.any (fun z => SubSLaw.qsTerm z))],
      [ok (x.single.any (fun z => SubSLaw.qsTerm z))],
      [ok (x.single.any (fun z => z.initiallySingleBeneficiary))],
      [ok (x.single.any (fun z => z.corpusOnlyToThatBeneficiary))],
      [ok (x.single.any (fun z => z.interestEndsAtEarlierDeathOrTrustEnd))],
      [ok (x.single.any (fun z => z.allAssetsOnLifetimeTermination))],
      [ok (x.single.any (fun z => z.initiallyAllIncomeCurrentOneUSIndividual))],
      [ok (x.single.any (fun z => z.domesticOneShare))],
      [num (x.single.bind SubSLaw.QSST.termsFailed)],
      [num (x.single.bind SubSLaw.QSST.firstYearAfterIncomeFailure)],
      [ok (v.multiple.any (fun z => z.eligible))],
      [ok (v.multiple.any (fun z => z.eligible))],
      [ok (x.multiple.any (fun z => z.persons.all (SubSLaw.eligibleRecipient z.disposedOfAllInIssuer)))],
      [ok (x.multiple.any (fun z => !z.purchasedBasis1012))],
      [ok (x.multiple.any (fun z => SubSLaw.trustee false z))],
      [ok (x.multiple.any (fun z => z.electedQSSTForAnyCompany || z.exemptFederal || z.charitableRemainder664d))],
      [ok (x.multiple.any (fun z => z.electedQSSTForAnyCompany))],
      [ok (x.multiple.any (fun z => z.exemptFederal))],
      [ok (x.multiple.any (fun z => z.charitableRemainder664d))],
      [ok (x.multiple.any (fun z => z.purchasedBasis1012))],
      [num (v.multiple.map (fun z => z.holdersBeforeGrouping.length))],
      [ok (x.multiple.any (fun z => SubSLaw.trustee false z))],
      [ok (v.multiple.any (fun z => z.mustCheck641c))],
      [ok (x.director.any (fun z => SubSLaw.restrictedStock z))],
      [ok (x.director.any (fun z => SubSLaw.restrictedStock z))],
      [ok (x.director.any (fun z => z.holdsToServeUnderLaw))],
      [ok (x.director.any (fun z => z.repurchaseAgreementWithIssuerOrControl368c && z.mustSellAtOriginalPriceUponLeaving))],
      [cashProjection x.director (fun z => (SubSLaw.bankPayout z).2.1)],
      [cashProjection x.reserve (fun z => (SubSLaw.accelerate481 z).2)]]]

def selectElectionRows (x : SElectionFacts) : TradeRows :=
  let v := considerSElection x
  let ok (b : Bool) := traceIf b "Applicable"
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let f := x.filing
  let c := f.company
  let next := v.status.any (fun z => z.effective == .earliestNextYear)

  List.flatten
    [[[ok (v.status.any (fun z => z.qualifiedAtFiling))],
      [ok (c.owners.all SmallFirm.Owner.allConsent)],
      [num (v.status.map (fun z => z.lastBusinessDayStamp))],
      [ok (f.filed.stamp < f.taxYearBegins.stamp && v.status.any (fun z => z.effective == .thisYear))],
      [num (v.status.map (fun z => z.lastBusinessDayStamp))]],
     List.replicate 6 [ok (next && !f.earlierInYearSmallAndAllPriorConsents)],
     List.replicate 4 [ok (next && v.status.any (fun z => z.lastBusinessDayStamp < f.filed.stamp))],
     [[num (v.status.map (fun z => z.lastBusinessDayStamp))]],
     List.replicate 4 [ok (f.lateReliefApproved || v.cure.any (fun z => z.1))],
     [[ok (v.continues.any (fun z => z))],
      [num v.endByVote],
      [ok (x.ballot.any (fun z => z.consent ≤ z.shares && 2*z.consent > z.shares))],
      [num v.endByVote],
      [ok (x.ballot.any (fun z => z.requestedEffective.isNone && v.endByVote == some z.yearBegins))],
      [ok (x.ballot.any (fun z => z.requestedEffective.isNone && v.endByVote == some z.nextBegins))],
      [num (x.ballot.bind (fun z => if z.requestedEffective.isSome then v.endByVote else none))],
      [num x.lostOn],
      [num x.lostOn],
      [num v.endByIncome],
      [ok (x.years.any (fun z => z.consecutiveFederal.all SubSLaw.OnTest.hasAccumulatedEP))],
      [ok (x.years.any (fun z => z.consecutiveFederal.all SubSLaw.quarter))],
      [num v.endByIncome],
      [ok (x.years.any (fun z => z.consecutiveFederal.any (fun t => !t.wasS)))],
      [cashProjection v.receipts (fun z => z.gross)],
      [cashProjection x.receipts (fun z => z.capitalExceptSecuritiesNet.toNat)],
      [cashProjection x.receipts (fun z => (z.stockAndSecuritySales.map Int.toNat).sum)],
      [cashProjection v.receipts (fun z => z.investment)],
      [cashProjection x.receipts (fun z => z.ordinaryInventoryCreditInterest)],
      [cashProjection x.receipts (fun z => SubSLaw.fromFinance z (z.activeFinanceDividendsRemaining+z.directlyFromActiveFinanceRents+z.activeFinanceInterestNotOnInventory))],
      [cashProjection x.receipts (fun z => z.subsidiaryActiveDividendsMeeting1504)],
      [ok (x.receipts.any (fun z => z.bankOrDepository))],
      [cashProjection x.receipts (fun z => if z.bankOrDepository then z.interest else 0)],
      [cashProjection x.receipts (fun z => if z.bankOrDepository then z.requiredBankDividendsRemaining else 0)],
      [ok v.split.isSome],
      [fractionProjection v.split (fun z => (z.sNumerator,z.denominator))],
      [fractionProjection v.split (fun z => (z.cNumerator,z.denominator))]],
     List.replicate 5 [fractionProjection (v.split.filter (fun z => !z.separate)) (fun z => (z.sNumerator,z.denominator))],
     [[ok (x.shortYear.any (fun z => z.elect))],
      [ok (x.shortYear.any (fun z => z.allDuringSAndFirstCDayConsent))],
      [ok v.split.isSome],
      [fractionProjection (v.split.bind SubSLaw.ShortItems.federalAnnualizedIncomeAndTaxRatios) (fun z => ((z.2.1 : Int),z.2.2))],
      [fractionProjection (v.split.bind SubSLaw.ShortItems.federalAnnualizedIncomeAndTaxRatios) (fun z => ((z.2.1 : Int),z.2.2))],
      [ok (v.split.any (fun z => !z.sYearCountsForCarry))],
      [ok (v.split.any (fun z => !z.sYearCountsForCarry))],
      [num (v.split.map (fun z => z.sReturnDue))],
      [ok (x.shortYear.any (fun z => z.item338))],
      [ok (x.shortYear.any (fun z => z.transferredBP ≥ 5000))],
      [ok x.relief.isSome],
      [ok x.relief.isSome],
      [ok (x.relief.any (fun z => z.kind == .invalidOwnerOrConsent || z.kind == .invalidOrTerminatedSubsidiary))],
      [ok (x.relief.any (fun z => z.kind == .endedForFailureOrIncome || z.kind == .invalidOrTerminatedSubsidiary))],
      [ok (x.relief.any (fun z => z.inadvertenceDetermined))]],
     List.replicate 3 [ok (x.relief.any (fun z => z.promptlyQualifiedOrGotConsent))],
     [[ok (x.relief.any (fun z => z.companyAndEveryOwnerAgreedAdjustments))],
      [ok (v.cure.any (fun z => z.2.1))],
      [ok (SmallFirm.barred f.taxableYearsSincePreviousTermination f.reelectPermission)]]]

def effectElectionRows (x : SElectionFacts) : TradeRows :=
  let v := considerSElection x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)

  [[val (v.continues == some true) 0],
   [ok (v.item.any (fun z => z.1))],
   [ok (v.item.any (fun z => z.2.2.2))],
   [ok (x.item.any (fun z => z.denial703a2))],
   [ok (x.item.any (fun z => z.expense248))],
   [ok (v.item.any (fun z => z.2.1))],
   [ok (v.item.any (fun z => !z.2.2.1))],
   [ok (v.item.any (fun z => z.2.2.1))],
   [ok (x.item.any (fun z => z.electionNumber == 617))],
   [ok (x.item.any (fun z => z.electionNumber == 901))],
   [ok v.payments.isSome],
   [ok (x.inventory.any (fun z => z.wasCBeforeFirstS))],
   [ok (x.inventory.any (fun z => z.used472))],
   [cashProjection v.payments (fun z => z.incomeAndInventoryBasisIncrease)],
   [centProjection v.payments (fun z => z.eachCents)],
   [num (v.payments.map (fun z => z.dueUnextended.length))],
   [num (v.payments.map (fun z => z.interestUnder))],
   [cashProjection v.payments (fun z => z.incomeAndInventoryBasisIncrease)],
   [cashProjection x.inventory (fun z => SubSLaw.firstIn z)],
   [cashProjection x.inventory (fun z => z.lifo)],
   [cashProjection x.inventory (fun z => SubSLaw.firstIn z)],
   [ok (x.inventory.any (fun z => z.inventoryAssetUnder471))],
   [ok (x.inventory.any (fun z => z.used472))],
   [ok (x.inventory.any (fun z => z.inventoryAssetUnder471))],
   [cashProjection x.inventory (fun z => SubSLaw.firstIn z)],
   [cashProjection x.inventory (fun z => if z.retail then z.retailFIFO else 0)],
   [cashProjection x.inventory (fun z => if !z.retail then min z.cost z.market else 0)],
   [ok (v.payments.any (fun z => z.noAffiliation))],
   [ok (v.payments.any (fun z => z.exceptions1367a2DAnd1371c1))]]

def chosenSYearRows (x : SElectionFacts) : TradeRows :=
  let v := considerSElection x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok (v.yearPermitted.any (fun z => z))],
   [ok (v.yearPermitted.any (fun z => z))],
   [ok (x.period.any (fun z => z.last.month == 12 && z.last.day == 31))],
   [ok (x.period.any (fun z => z.otherBusinessPurposeAccepted == some true && !z.shareholderDelayOnly))],
   [ok (x.period.any (fun z => z.shareholderDelayOnly))]]

def preEnactmentChoiceRows (x : SElectionFacts) : TradeRows :=
  let v := considerSElection x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)

  [[ok (v.transition.any (fun z => z.countsAs1362))],
   [ok (v.transition.any (fun z => z.includesCorrespondingOldProvision))],
   [ok (v.transition.any (fun z => z.former1375dfContinue))],
   [cashProjection v.transition (fun z => z.treatedAsNewYear)],
   [ok v.transition.isSome],
   [day (x.revision.map (fun z => z.lastAndFirstStarts.1))],
   [day (x.revision.map (fun z => z.lastAndFirstStarts.2))]]

def electingSCalcRule (k : String) (x : SElectionFacts) : Option (Resolution SElectionSummary) := do
  guard (["US:1361","US:1362","US:1363","US:1378","US:1379"].contains k)
  let r ← applyConsiderSElection x
  return .onlyWhen true r r

theorem electingSCalc_exact (k : String) (x : SElectionFacts) (r : SElectionSummary) :
    resolve (electingSCalcRule k) x = some r ↔ permits (electingSCalcRule k) x r :=
  prescribed_effect _ _ _

inductive ElectingSQuestion where
  | qualifyElection (facts : SElectionFacts)
  | selectElection (facts : SElectionFacts)
  | effectElection (facts : SElectionFacts)
  | chosenSYear (facts : SElectionFacts)
  | preEnactmentChoice (facts : SElectionFacts)
  deriving Repr, ToJson, FromJson

def electingSPlan : ElectingSQuestion → Plan TradeEffect
  | .qualifyElection x => ⟨"US:1361",qualifyElectionRows x⟩
  | .selectElection x => ⟨"US:1362",selectElectionRows x⟩
  | .effectElection x => ⟨"US:1363",effectElectionRows x⟩
  | .chosenSYear x => ⟨"US:1378",chosenSYearRows x⟩
  | .preEnactmentChoice x => ⟨"US:1379",preEnactmentChoiceRows x⟩

abbrev electingSRule := readPlan electingSPlan
theorem electingS_cases (k : String) (x : ElectingSQuestion) (v : Judgments TradeEffect) :
    resolve (electingSRule k) x = some v ↔ permits (electingSRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
