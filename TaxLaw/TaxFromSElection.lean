import TaxLaw.MarketEntries
import TaxLaw.ElectionContinuityForS

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

def relatedOpeningAsset : SubSLaw.EntryProof → Bool
  | .substitutedFor _ _ => true
  | _ => false

def noOpeningAsset : SubSLaw.EntryProof → Bool
  | .notPresent => true
  | _ => false

def openingValues : SubSLaw.EntryProof → Option (Nat × Nat)
  | .substitutedFor a b | .presentWithValues a b => some (a,b)
  | _ => none

/-- P.L. 119-21 §§70513(b)(3)(B)(i), (g)(1). -/
def investmentRecaptureReference (start : Nat) := if start > 20250704 then 6 else 5

structure SMemberLiabilities where
  ordinaryUS : Int
  ordinaryCA : Int
  usPersonal : Int
  caPersonal : Int
  caFirm : Nat
  combined : Int
  deriving Repr, DecidableEq, ToJson

def memberLiabilities (x : SubSLaw.SoleS) : Option SMemberLiabilities := do
  let r ← (SubSLaw.activeS x).toOption
  return ⟨SubSLaw.flows false x,SubSLaw.flows true x,r.owner.federal.line.netTax,
    r.owner.california.netTax,r.dueByFirm,r.bothTaxpayers⟩

structure SOwnerBooks where
  installment : Bool := false
  carryLossIntoBasis : Nat := 0
  report : Option SubSLaw.ReportItem := none
  opening : Option SmallFirm.Basis := none
  items : Option SubSLaw.BasisItems := none
  later : Option SubSLaw.Deferred := none
  special : Option SubSLaw.SpecialItem := none
  inheritance : Option SubSLaw.AtDeath := none
  distribution : Option SubSLaw.Payout := none
  account : Option SubSLaw.Account := none
  share : Option (Nat × Nat × Nat) := none
  director : Option SubSLaw.Director := none
  interaction : Option SubSLaw.CrossRules := none
  carry : Option SubSLaw.Carry := none
  transition : Option SubSLaw.Window := none
  cash : Option SubSLaw.OldCash := none
  fringe : Option SubSLaw.Holding := none
  abroad : Option SubSLaw.Foreign := none
  asset : Option SubSLaw.AssetResult := none
  pool : Option SubSLaw.SpecialPool := none
  investment : Option SubSLaw.InvestmentTax := none
  transfer : Option SmallFirm.Schedule := none
  books : Option SubSLaw.BookElection := none
  singleMember : Option SubSLaw.SoleS := none
  deriving Repr, FromJson, ToJson

structure MemberTaxation where
  inclusion : Option SubSLaw.Inclusion
  basisItems : Option SubSLaw.BeforeLimit
  limits : Option SmallFirm.Movement
  suspended : Option SubSLaw.AfterYear
  usSlice : Option (Bool × String × Nat × Nat)
  inherited : Option (Bool × Nat)
  distributed : Option SubSLaw.Amounts
  running : Option SubSLaw.Running
  drawShare : Option (Nat × Nat)
  coord : Option SubSLaw.AsC
  window : Option (Bool × Nat × Nat × Nat)
  oldCash : Option SubSLaw.CoveredCash
  perks : Option (Bool × Bool × Bool)
  international : Option (Bool × Bool)
  recognizedGain : Option Int
  openingAsset : Option (Nat × Nat)
  builtIn : Option SmallFirm.Special
  stateBuiltIn : Option SmallFirm.Special
  passive : Option SubSLaw.ExtraIncomeTax
  statePassive : Option SubSLaw.ExtraIncomeTax
  split : Option SmallFirm.Allocation
  soleBusinessAndIndividual : Option SMemberLiabilities
  deriving Repr, DecidableEq, ToJson

def ownerBookReturn (x : SOwnerBooks) : MemberTaxation :=
  let items := x.items.bind SubSLaw.countedItems
  let adjusted := x.opening.bind fun initial =>
    if x.items.isSome then items.map fun b =>
      { initial with increases := b.increase, nondeductible := b.initialExpenses,
                     eligibleLossesAndCarry := b.testsAgainstBasis+x.carryLossIntoBasis }
    else some initial
  let move := adjusted.bind fun b =>
    SubSLaw.move { b with distribution := (x.distribution.map SubSLaw.statement).getD b.distribution }
  let payout := x.distribution.bind fun p =>
    if x.opening.isNone then some (SubSLaw.actualCash p) else do
      let cost ← adjusted
      let ledger ← move
      return SubSLaw.actualCash
        { p with basisAfterIncomeAdjustments := cost.paidInOrOpening + cost.increases - ledger.debtRestored }
  let tr := x.transfer.map fun t =>
    match x.books with
    | none => t
    | some b => { t with allAffectedAndCompanyConsented := SubSLaw.separateBooks b }
  { inclusion := x.report.map (SubSLaw.onOwner)
    basisItems := items
    limits := move
    suspended := x.later.map (SubSLaw.inLaterYear)
    usSlice := x.special.bind (SubSLaw.shareSpecial false)
    inherited := x.inheritance.bind (SubSLaw.onInheritance false)
    distributed := payout
    running := x.account.bind (SubSLaw.accumulate)
    drawShare := x.share.bind (SubSLaw.distributeAAA)
    coord := x.interaction.map (SubSLaw.cTreatment false)
    window := x.transition.bind (SubSLaw.windows false)
    oldCash := x.cash.bind (SubSLaw.afterYears false)
    perks := x.fringe.bind (SubSLaw.benefits false)
    international := x.abroad.map (SubSLaw.abroad false)
    recognizedGain := x.asset.bind (SubSLaw.recognized)
    openingAsset := x.asset.bind (fun q => openingValues q.how)
    builtIn := x.pool.bind (SubSLaw.corporateGains false)
    stateBuiltIn := x.pool.bind (SubSLaw.corporateGains true)
    passive := x.investment.bind (SubSLaw.investmentDue false)
    statePassive := x.investment.bind (SubSLaw.investmentDue true)
    split := tr.bind SubSLaw.proRated
    soleBusinessAndIndividual := x.singleMember.bind memberLiabilities }

def applyOwnerBookReturn (x : SOwnerBooks) := some (ownerBookReturn x)

def sOwnerLedger : SOwnerBooks :=
  { items := some SubSLaw.amounts, opening := some ⟨15000,5000,3000,0,⟨0,0,0,false⟩,0,0,0⟩,
    distribution := some ⟨9000,1000,8800,0,false,[1],[]⟩, report := some SubSLaw.finalReport,
    interaction := some (SubSLaw.choice338 true), fringe := some (SubSLaw.finalShares 2001),
    abroad := some ⟨3,"A",true,true⟩, pool := some (SubSLaw.windowFrom none),
    investment := some (SubSLaw.onIncome true), books := some (SubSLaw.ordinarySeller false) }

def oneMemberReturn : SOwnerBooks := { singleMember := some (SubSLaw.sProperty 48000 20000) }

theorem entry_years_differ_after_five :
    let r := ownerBookReturn sOwnerLedger
    r.builtIn.any (fun a => !a.withinPeriod) && r.stateBuiltIn.any (fun a => a.withinPeriod) :=
  by decide +kernel

theorem k_one_does_not_count_property_appreciation :
    let r := ownerBookReturn sOwnerLedger
    (r.basisItems.map SubSLaw.BeforeLimit.outsideLossLimitation) = some 6000 ∧
    (r.distributed.map SubSLaw.Amounts.saleOrExchange) = some 0 :=
  by decide +kernel

theorem investment_reference_in_calendar_2025 :
    investmentRecaptureReference 20250101 = 5 ∧ investmentRecaptureReference 20250705 = 6 :=
  by decide +kernel

def memberItemsRows (x : SOwnerBooks) : TradeRows :=
  let v := ownerBookReturn x
  let ok (b : Bool) := traceIf b "Applicable"
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)

  [[num (v.inclusion.map (fun z => z.year))],
   [cashProjection (v.inclusion.bind SubSLaw.Inclusion.suppliedSeparate) Prod.snd],
   [cashProjection v.inclusion (fun z => z.ordinary)],
   [cashProjection (v.inclusion.bind SubSLaw.Inclusion.suppliedSeparate) Prod.snd],
   [cashProjection v.inclusion (fun z => z.ordinary)],
   [cashProjection (v.inclusion.bind SubSLaw.Inclusion.suppliedSeparate) Prod.snd],
   [cashProjection v.inclusion (fun z => z.gross)],
   [cashProjection v.limits (fun z => z.basisAllowed)],
   [cashProjection v.limits (fun z => z.closingStock)],
   [cashProjection v.limits (fun z => z.closingLoanBasis)],
   [cashProjection v.limits (fun z => z.heldOver)],
   [cashProjection v.suspended (fun z => z.nextYearForTransferee)],
   [cashProjection v.suspended (fun z => z.asOfWindowEnd)],
   [cashProjection v.suspended (fun z => z.asOfWindowEnd)],
   [cashProjection v.suspended (fun z => z.stockLeft)],
   [cashProjection v.suspended (fun z => z.riskWindowCeiling)],
   [cashProjection v.basisItems (fun z => z.outsideLossLimitation)],
   [cashProjection x.items (fun z => z.eligibleGift)],
   [cashProjection x.items (fun z => z.giftBasis)],
   [ok (v.inclusion.any (fun z => z.adjustmentRequired))],
   [ok (v.inclusion.any (fun z => z.excluded34))],
   [fractionProjection (v.usSlice.filter (fun z => z.1)) (fun z => ((z.2.2.1 : Int),z.2.2.2))],
   [fractionProjection (v.usSlice.filter (fun z => !z.1)) (fun z => ((z.2.2.1 : Int),z.2.2.2))],
   [cashProjection x.special (fun z => z.amountGivingTax)],
   [cashProjection x.special (fun z => z.taxableItemsOfThisKind)]]

def memberBasisRows (x : SOwnerBooks) : TradeRows :=
  let v := ownerBookReturn x
  let ok (b : Bool) := traceIf b "Applicable"

  List.flatten
    [List.replicate 3 [cashProjection v.basisItems (fun z => z.increase)],
     [[cashProjection x.items (fun z => z.excessDepletion)],
      [cashProjection v.limits (fun z => z.closingStock)],
      [cashProjection v.distributed (fun z => z.excludedAgainstStock)],
      [cashProjection v.basisItems (fun z => z.testsAgainstBasis)],
      [cashProjection v.basisItems (fun z => z.testsAgainstBasis)],
      [cashProjection x.items (fun z => z.nonCapitalDisallowedCosts)],
      [cashProjection x.items (fun z => min z.oilGasDeduction z.oilGasShareOfBasis)],
      [cashProjection x.items (fun z => z.giftBasis)],
      [cashProjection x.items (fun z => min z.taxableRequired (z.originallyReturned+z.redetermination).toNat)],
      [cashProjection v.limits (fun z => z.closingLoanBasis)],
      [cashProjection v.limits (fun z => z.debtRestored)],
      [ok (v.basisItems.any (fun z => z.beforeWorthlessDeduction))],
      [ok (v.inherited.any (fun z => z.1))],
      [cashProjection v.inherited (fun z => z.2)]]]

def memberDrawsRows (x : SOwnerBooks) : TradeRows :=
  let v := ownerBookReturn x
  let ok (b : Bool) := traceIf b "Applicable"
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)

  List.flatten
    [[[ok v.distributed.isSome],
      [ok (x.distribution.any (fun z => z.accumulatedEP == 0))],
      [cashProjection v.distributed (fun z => z.excludedAgainstStock)],
      [cashProjection v.distributed (fun z => z.saleOrExchange)],
      [ok (x.distribution.any (fun z => z.accumulatedEP > 0))],
      [cashProjection x.distribution (fun z => min z.allocatedAAA (z.value-(SubSLaw.actualCash z).dividend))],
      [cashProjection v.distributed (fun z => z.dividend)],
      [cashProjection x.distribution (fun z => z.value-(SubSLaw.actualCash z).dividend-z.allocatedAAA)],
      [fractionProjection v.drawShare (fun z => ((z.1 : Int),z.2))],
      [ok v.distributed.isSome],
      [cashProjection v.basisItems (fun z => z.increase)]],
     List.replicate 4 [cashProjection v.running (fun z => z.eligibleBeforeNetNegative)],
     [[fractionProjection v.running (fun z => (z.remainingNumerator,z.denominator))],
      [cashProjection v.running (fun z => z.postponedNetNegative)],
      [cashProjection v.running (fun z => z.postponedNetNegative)],
      [cashProjection x.account (fun z => z.reductionsOtherThanDistributions)],
      [cashProjection x.account (fun z => z.taxableIncreases)],
      [num (v.running.map (fun z => z.periodBeginsNoEarlier))],
      [ok (v.distributed.any (fun z => z.dividendsFirst))],
      [num (x.distribution.map (fun z => z.recipientsInYear.length))],
      [cashProjection x.director (fun z => (SubSLaw.bankPayout z).2.1)],
      [cashProjection x.director (fun z => (SubSLaw.bankPayout z).2.1)],
      [cashProjection x.director (fun z => (SubSLaw.bankPayout z).2.2)]]]

def sCorporateInteractionRows (x : SOwnerBooks) : TradeRows :=
  let v := ownerBookReturn x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)

  [[ok (v.coord.any (fun z => z.cRulesGenerally))],
   [val x.carry.isSome 0],
   [val x.carry.isSome 0],
   [ok (x.carry.any (fun z => !z.shortByEndingS))],
   [ok (v.coord.any (fun z => !z.epAdjustmentUnderException))],
   [ok (x.interaction.any (fun z => z.transactionOfCChapter))],
   [ok (x.interaction.any (fun z => z.dividend1368c2))],
   [num (x.interaction.map (fun z => investmentRecaptureReference z.yearBegin))],
   [cashProjection v.coord (fun z => z.remainsLiableUnder1371d)],
   [ok (v.coord.any (fun z => z.remainsLiableUnder1371d > 0))],
   [cashProjection v.window (fun z => z.2.1)],
   [ok (x.transition.any (fun z => z.dates.optOutWithConsents))],
   [fractionProjection v.oldCash (fun z => ((z.basisRecovered : Int),z.denominator)), fractionProjection v.oldCash (fun z => ((z.dividendFromAccumulated : Int),z.denominator))]]

def sBenefitOwnershipRows (x : SOwnerBooks) : TradeRows :=
  let v := ownerBookReturn x
  let ok (b : Bool) := traceIf b "Applicable"

  [[ok (v.perks.any (fun z => z.1))],
   [ok (v.perks.any (fun z => z.1))],
   [ok (v.perks.any (fun z => z.2.1))],
   [ok (v.perks.any (fun z => z.2.1))]]

def sCrossBorderRows (x : SOwnerBooks) : TradeRows :=
  let v := ownerBookReturn x
  let ok (b : Bool) := traceIf b "Applicable"

  List.flatten
    [List.replicate 3 [ok (v.international.any (fun z => z.1))],
     [[ok (v.international.any (fun z => z.2))]]]

def sEntryGainRows (x : SOwnerBooks) : TradeRows :=
  let v := ownerBookReturn x
  let ok (b : Bool) := traceIf b "Applicable"
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let transferred := x.pool.any (fun z => z.transferredCBasisOn.isSome)

  List.flatten
    [[[cashProjection v.builtIn (fun z => z.imposed)],
      [cashProjection v.builtIn (fun z => z.imposed)],
      [cashProjection v.builtIn (fun z => z.usedNOL)],
      [cashProjection x.pool (fun z => z.credit34)],
      [cashProjection x.pool (fun z => z.cYear39Allowance)],
      [ok (x.pool.any (fun z => !z.previouslyCIncludingPredecessor && z.transferredCBasisOn.isNone))],
      [cashProjection x.pool (fun z => SubSLaw.ceiling z.values)],
      [cashProjection x.pool (fun z => (z.values.totalEntryFMV+z.values.adjustmentsOldAccrualItems-z.values.totalBasisAtEntry).toNat)],
      [cashProjection x.pool (fun z => z.values.netRecognizedEarlier)],
      [ok x.pool.isSome],
      [cashProjection x.pool (fun z => (z.values.totalEntryFMV+z.values.adjustmentsOldAccrualItems-z.values.totalBasisAtEntry).toNat)],
      [cashProjection x.pool (fun z => z.values.totalEntryFMV)],
      [cashProjection x.pool (fun z => z.values.totalBasisAtEntry)],
      [cashProjection v.builtIn (fun z => z.recognized)],
      [cashProjection x.pool (fun z => z.gainsAndCarry-z.losses)],
      [cashProjection x.pool (fun z => z.taxableLimit)],
      [cashProjection v.builtIn (fun z => z.deferredByIncomeLimit)],
      [cashProjection v.recognizedGain (fun z => z.toNat)],
      [ok (x.asset.any (fun z => noOpeningAsset z.how))],
      [cashProjection v.openingAsset (fun z => z.1-z.2)],
      [cashProjection v.openingAsset (fun z => z.1)],
      [cashProjection v.openingAsset (fun z => z.2)],
      [cashProjection v.recognizedGain (fun z => (-z).toNat)],
      [ok v.openingAsset.isSome],
      [cashProjection v.openingAsset (fun z => z.2-z.1)],
      [cashProjection v.openingAsset (fun z => z.2)],
      [cashProjection v.openingAsset (fun z => z.1)],
      [cashProjection x.asset (fun z => z.arisingPreviouslyWithoutSale.toNat)],
      [cashProjection x.asset (fun z => (-z.arisingPreviouslyWithoutSale).toNat)],
      [cashProjection x.pool (fun z => z.values.adjustmentsOldAccrualItems)]],
     List.replicate 3 [ok (x.asset.any (fun z => relatedOpeningAsset z.how))],
     [[day (x.pool.map (fun z => SubSLaw.untilDay false z))],
      [ok (x.pool.any (fun z => x.installment && (SubSLaw.corporateGains false z).any (fun a => a.withinPeriod)))]],
     List.replicate 3 [ok (x.pool.any (fun z => z.transferredCBasisOn.isSome))],
     [[cashProjection (v.builtIn.filter (fun _ => transferred)) (fun z => z.imposed)]],
     List.replicate 3 [day (x.pool.bind SubSLaw.SpecialPool.transferredCBasisOn)],
     [[day (x.pool.map (fun z => z.latestUS))],
      [traceIf x.pool.isSome "Successor and partnership regulations"]]]

def sPassiveIncomeRows (x : SOwnerBooks) : TradeRows :=
  let v := ownerBookReturn x
  let ok (b : Bool) := traceIf b "Applicable"
  let qpass (z : SubSLaw.InvestmentTax) := z.thisYear.receipt.investment - z.thisYear.builtInIncluded

  List.flatten
    [[[ok (x.investment.any (fun z => qpass z * 4 > z.thisYear.receipt.gross))],
      [cashProjection x.investment (fun z => z.thisYear.applicableEP)],
      [ok (x.investment.any (fun z => qpass z * 4 > z.thisYear.receipt.gross))],
      [cashProjection v.passive (fun z => z.net)],
      [fractionProjection v.passive (fun z => ((z.baseNumerator : Int),z.denominator))],
      [fractionProjection v.passive (fun z => ((z.baseNumerator : Int),z.denominator))],
      [fractionProjection x.investment (fun z => (((qpass z * 4 - z.thisYear.receipt.gross : Nat) : Int),4))],
      [cashProjection x.investment (fun z => qpass z)]],
     List.replicate 3 [fractionProjection v.passive (fun z => ((z.baseNumerator : Int),z.denominator))],
     [[cashProjection x.investment (fun z => qpass z-z.thisYear.relatedExpenseExcludingBuiltInAnd172AndPartVIII)],
      [cashProjection x.investment (fun z => qpass z)],
      [cashProjection x.investment (fun z => z.thisYear.relatedExpenseExcludingBuiltInAnd172AndPartVIII)],
      [cashProjection x.investment (fun z => z.thisYear.receipt.gross)],
      [cashProjection x.investment (fun z => z.thisYear.builtInIncluded)],
      [cashProjection x.investment (fun z => z.permittedSection34Credit)],
      [ok (x.investment.any (fun z => z.noEPDeterminationInGoodFaith && z.distributedWithinReasonablePeriod && z.competentAuthorityWaived))],
      [ok (x.investment.any (fun z => z.noEPDeterminationInGoodFaith))],
      [ok (x.investment.any (fun z => z.distributedWithinReasonablePeriod))],
      [ok (x.investment.any (fun z => z.noEPDeterminationInGoodFaith && z.distributedWithinReasonablePeriod && z.competentAuthorityWaived))]]]

def sProRataAndWindowRows (x : SOwnerBooks) : TradeRows :=
  let v := ownerBookReturn x
  let ok (b : Bool) := traceIf b "Applicable"
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)

  List.flatten
    [[[cashProjection v.split (fun z => z.departing)],
      [cashProjection v.split (fun z => z.departing)],
      [num (v.split.map (fun z => z.firstDays))],
      [cashProjection v.split (fun z => z.incoming)],
      [ok (v.split.any (fun z => z.closeBooks))],
      [num (x.books.map (fun z => (SubSLaw.affected z).length))],
      [ok v.window.isSome],
      [ok (x.transition.any (fun z => SmallFirm.ordinaryWindow z.dates))],
      [num (x.transition.map (fun z => z.dates.anniversary))],
      [num (x.transition.map (fun z => z.dates.dueWithExtension))],
      [ok (x.transition.any (fun z => z.audit && SmallFirm.specialWindow false z.dates))],
      [ok (x.transition.any (fun z => z.dates.wasTerminatedEarlier && SmallFirm.specialWindow false z.dates))]],
     List.replicate 3 [ok (x.transition.any (fun z => z.dates.determination == .federal1313orIRSAgreement))],
     [[ok (v.window.any (fun z => z.1))],
      [cashProjection x.transition (fun z => z.dates.auditIncreasesRemaining)],
      [ok (x.books.any (fun z => z.prescribedManner))]]]

def sOwnersTaxCalcRule (k : String) (x : SOwnerBooks) : Option (Resolution MemberTaxation) := do
  guard (["US:1366","US:1367","US:1368","US:1371","US:1372","US:1373","US:1374","US:1375","US:1377"].contains k)
  let r ← applyOwnerBookReturn x
  return .onlyWhen true r r

theorem sOwnersTaxCalc_exact (k : String) (x : SOwnerBooks) (r : MemberTaxation) :
    resolve (sOwnersTaxCalcRule k) x = some r ↔ permits (sOwnersTaxCalcRule k) x r :=
  prescribed_effect _ _ _

inductive SOwnersTaxQuestion where
  | memberItems (facts : SOwnerBooks)
  | memberBasis (facts : SOwnerBooks)
  | memberDraws (facts : SOwnerBooks)
  | sCorporateInteraction (facts : SOwnerBooks)
  | sBenefitOwnership (facts : SOwnerBooks)
  | sCrossBorder (facts : SOwnerBooks)
  | sEntryGain (facts : SOwnerBooks)
  | sPassiveIncome (facts : SOwnerBooks)
  | sProRataAndWindow (facts : SOwnerBooks)
  deriving Repr, ToJson, FromJson

def sOwnersTaxPlan : SOwnersTaxQuestion → Plan TradeEffect
  | .memberItems x => ⟨"US:1366",memberItemsRows x⟩
  | .memberBasis x => ⟨"US:1367",memberBasisRows x⟩
  | .memberDraws x => ⟨"US:1368",memberDrawsRows x⟩
  | .sCorporateInteraction x => ⟨"US:1371",sCorporateInteractionRows x⟩
  | .sBenefitOwnership x => ⟨"US:1372",sBenefitOwnershipRows x⟩
  | .sCrossBorder x => ⟨"US:1373",sCrossBorderRows x⟩
  | .sEntryGain x => ⟨"US:1374",sEntryGainRows x⟩
  | .sPassiveIncome x => ⟨"US:1375",sPassiveIncomeRows x⟩
  | .sProRataAndWindow x => ⟨"US:1377",sProRataAndWindowRows x⟩

abbrev sOwnersTaxRule := readPlan sOwnersTaxPlan
theorem sOwnersTax_cases (k : String) (x : SOwnersTaxQuestion) (v : Judgments TradeEffect) :
    resolve (sOwnersTaxRule k) x = some v ↔ permits (sOwnersTaxRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
