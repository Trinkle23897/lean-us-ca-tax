import TaxLaw.ExcessFund
import TaxLaw.SaleDebtRates

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

structure FundReserves where
  applicable : Nat
  reported : Nat
  legallyRequired : Nat
  regulationCeiling : Nat
  deriving Repr, ToJson, FromJson

def reserveCap (v : FundReserves) :=
  min v.applicable (min (min v.reported v.legallyRequired) v.regulationCeiling)

structure InsurerStatement where
  assets : Nat
  lossesAdjustment : FundReserves
  lifeHealthWithoutExcludedReserves : FundReserves
  deriving Repr, ToJson, FromJson

structure InsuranceTest where
  subjectL : Bool
  statutoryRegulatorAndPeriod : Bool
  gaap : Option InsurerStatement := none
  international : Option InsurerStatement := none
  prescribedAnnual : Option InsurerStatement := none
  alternativeElected : Bool := false
  predominant : Bool := false
  solelyRunoffOrRating : Bool := false
  deriving Repr, ToJson, FromJson

def applicableStatement (i : InsuranceTest) :=
  i.gaap <|> i.international <|> i.prescribedAnnual

def insurerFits (i : InsuranceTest) : Bool :=
  let elected := i.alternativeElected && i.predominant && i.solelyRunoffOrRating
  i.statutoryRegulatorAndPeriod && (applicableStatement i).any (fun f =>
    Markets.qualifyingInsurer i.subjectL elected
      (reserveCap f.lossesAdjustment+reserveCap f.lifeHealthWithoutExcludedReserves) f.assets)

structure FundLease where
  personalProperty : Bool
  beginning : California.Date
  months : Nat
  payments : List FutureInstallment
  measuredUnamortizedPV : Nat
  passive : Bool
  relatedLessor : Bool := false
  avoidance : Bool := false
  deriving Repr, ToJson, FromJson

def countedLease (l : FundLease) :=
  l.personalProperty && l.months ≥ 12 && !l.relatedLessor && !l.avoidance

def leaseInitialPV (l : FundLease) : Option Nat := do
  let r ← spotAFR l.beginning l.months
  guard (!l.payments.isEmpty && lastInstallment l.payments ≤ 100 &&
    lastInstallment l.payments * 6 ≤ l.months)
  let (n,d) := installmentPrice l.payments r.ordinary
  return (n+d/2)/d

def pfLeaseAsset (l : FundLease) : Option Nat := do
  if !countedLease l then return 0
  let start ← leaseInitialPV l
  guard (l.measuredUnamortizedPV ≤ start)
  return l.measuredUnamortizedPV

structure FundLayer where
  passiveIncome : Nat
  gross : Nat
  passiveAssets : Nat
  assets : Nat
  deriving Repr, ToJson, FromJson

def validLayer (l : FundLayer) := l.passiveIncome ≤ l.gross && l.passiveAssets ≤ l.assets

/-- One company's own figures are in dollars. The accumulator uses
    ten-thousandths of a dollar so fractional subsidiary interests
    enter both denominators before comparison. -/
def plusInterest (a b : FundLayer) (bp : Nat) : FundLayer :=
  ⟨a.passiveIncome+b.passiveIncome*bp,a.gross+b.gross*bp,
   a.passiveAssets+b.passiveAssets*bp,a.assets+b.assets*bp⟩

structure FundSubsidiary where
  byValueBP : Nat
  earningsAndMeasuredAssets : FundLayer
  domestic : Bool := false
  qualifiedDomesticCStock : Nat := 0
  passiveFromQualifiedStock : Nat := 0
  deriving Repr, ToJson, FromJson

def reachesQuarter (s : FundSubsidiary) :=
  Markets.lookThrough25 ⟨s.byValueBP,10000⟩

def includeSub (tax531 : Bool) (a : FundLayer) (s : FundSubsidiary) : FundLayer :=
  let l := s.earningsAndMeasuredAssets
  let part := if tax531 && s.domestic then
    {l with passiveAssets := l.passiveAssets-s.qualifiedDomesticCStock,
            passiveIncome := l.passiveIncome-s.passiveFromQualifiedStock} else l
  if reachesQuarter s then plusInterest a part s.byValueBP else a

inductive FundOwnerLink where
  | company (pficWithoutOverlap : Bool)
  | flowThrough
  | optionWithinRegulations
  deriving Repr, DecidableEq, ToJson, FromJson

structure FundOwnerStep where
  fractionBP : Nat
  link : FundOwnerLink
  fromUSHolderWithoutRegulatoryException : Bool := false
  deriving Repr, ToJson, FromJson

def effectiveFraction (s : FundOwnerStep) :=
  let corporate := match s.link with
    | .company p => Markets.attributeViaCompany p ⟨s.fractionBP,10000⟩
    | _ => true
  if s.fromUSHolderWithoutRegulatoryException || !corporate then 0 else s.fractionBP

/-- One attribution path, from the tested stock up to the US holder. -/
def attributedFund (links : List FundOwnerStep) : Nat × Nat :=
  links.foldl (fun (a : Nat × Nat) x => (a.1*effectiveFraction x,a.2*10000)) (1,1)

structure FundClassification where
  status : Markets.ForeignTest
  regularNational : Bool
  regularApproved : Bool := false
  passiveKindAndGross : Nat × Nat
  licensedOrPrescribedActiveBank : Nat := 0
  activeInsurance : Nat := 0
  relatedAllocableNonpassive : Nat := 0
  export971 : Nat := 0
  insurer : InsuranceTest := ⟨false,false,none,none,none,false,false,false⟩
  valuePassiveTotal : Nat × Nat
  basisPassiveTotal : Nat × Nat
  lease : Option FundLease := none
  researchAndReimbursementNewestFirst : List (Nat × Nat) := []
  activeLicense367d : Nat := 0
  relatedForeignLicensor : Bool := false
  avoidanceLicense : Bool := false
  subject531OrWaivedTreaty : Bool := false
  subsidiaries : List FundSubsidiary := []
  usOwner : Bool := true
  chain : List FundOwnerStep := []
  nonQefTaint : Bool := false
  purgedPriorYearGain : Bool := false
  endedQualifiedPeriodAfter1997 : Bool := false
  pficBeforeQualifiedPeriod : Bool := false
  firstGrossYear : Bool := false
  pficPredecessor : Bool := false
  everPficBefore : Bool := false
  proceedsOfActiveBusinessFinding : Bool := false
  secretaryExpectsTwoClearYears : Bool := false
  nextTwoVerifiedClear : Option Bool := none
  segregatedClass : Bool := false
  indirectDisposition : Bool := false
  indirectDistribution : Nat := 0
  pledgedWithoutException : Bool := false
  included951a1b : Nat := 0
  pooledFund : Bool := false
  deductible642c3 : Bool := false
  reportingException : Bool := false
  valuationIncomeAndEliminationVerified : Bool
  deriving Repr, ToJson, FromJson

def insuranceExclusion (x : FundClassification) :=
  if insurerFits x.insurer then x.activeInsurance else 0

def exceptedIncome (x : FundClassification) :=
  x.licensedOrPrescribedActiveBank+insuranceExclusion x+x.relatedAllocableNonpassive+x.export971

def adjustedFund (x : FundClassification) :=
  Markets.basisAssets {x.status with publiclyTraded := x.regularNational || x.regularApproved}

def researchAsset (x : FundClassification) :=
  ((x.researchAndReimbursementNewestFirst.take 3).map (fun r => r.1-r.2)).sum

def licenseAsset (x : FundClassification) :=
  if x.relatedForeignLicensor || x.avoidanceLicense then 0 else 3*x.activeLicense367d

def startupFinding (x : FundClassification) :=
  x.firstGrossYear && !x.pficPredecessor && x.secretaryExpectsTwoClearYears

def changedBusinessFinding (x : FundClassification) :=
  !x.everPficBefore && !x.pficPredecessor &&
    x.proceedsOfActiveBusinessFinding && x.secretaryExpectsTwoClearYears

def assembleForeignHistory (x : FundClassification) : Option Markets.FundHistory := do
  let i := x.passiveKindAndGross
  let a := if adjustedFund x then x.basisPassiveTotal else x.valuePassiveTotal
  guard (x.valuationIncomeAndEliminationVerified && x.status.foreign && i.1 ≤ i.2 &&
    exceptedIncome x ≤ i.1 && a.1 ≤ a.2 &&
    x.chain.all (fun p => p.fractionBP ≤ 10000) &&
    x.subsidiaries.all (fun s =>
      let l := s.earningsAndMeasuredAssets
      s.byValueBP ≤ 10000 && validLayer l && s.qualifiedDomesticCStock ≤ l.passiveAssets &&
        s.passiveFromQualifiedStock ≤ l.passiveIncome))
  let lease := (← x.lease.mapM pfLeaseAsset).getD 0
  let leasedPassive := if x.lease.any (·.passive) then lease else 0
  let extra := if adjustedFund x && x.status.controlled then researchAsset x+licenseAsset x else 0
  let own : FundLayer := ⟨i.1-exceptedIncome x,i.2,a.1+leasedPassive,a.2+lease+extra⟩
  let all := x.subsidiaries.foldl (includeSub x.subject531OrWaivedTreaty)
    (plusInterest ⟨0,0,0,0⟩ own 10000)
  guard (all.assets > 0)
  let p := {x.status with
    publiclyTraded := x.regularNational || x.regularApproved,
    passivePartGross := ⟨all.passiveIncome,all.gross⟩,passiveAssetShare := ⟨all.passiveAssets,all.assets⟩}
  return ⟨p,x.nonQefTaint,x.purgedPriorYearGain,startupFinding x || changedBusinessFinding x,
    x.nextTwoVerifiedClear⟩

def shareholderStatus (x : FundClassification) :=
  (assembleForeignHistory x).bind Markets.fundNow

def companyFundRows (x : FundClassification) : TradeRows :=
  let h := assembleForeignHistory x
  let ok := h.isSome
  let p := (h.map (·.current)).getD x.status
  let income := p.passivePartGross
  let assets := p.passiveAssetShare
  let overlap := Markets.cfcOverlap2025 p
  let adj := adjustedFund x
  let sub := x.subsidiaries.any reachesQuarter
  let reset := x.endedQualifiedPeriodAfter1997 && (!x.pficBeforeQualifiedPeriod || x.purgedPriorYearGain)
  let i := x.insurer
  let statement := applicableStatement i
  let s := statement.getD ⟨0,⟨0,0,0,0⟩,⟨0,0,0,0⟩⟩
  let r := reserveCap s.lossesAdjustment+reserveCap s.lifeHealthWithoutExcludedReserves
  let reported := i.statutoryRegulatorAndPeriod && statement.isSome
  let alt := reported && 4*r ≤ s.assets && i.subjectL && i.alternativeElected
  [[traceIf (ok && Markets.annualFund p) "Annual PFIC test met for shareholder",
    checkIf (!ok) "Check eliminated intercompany amounts, regulatory measurements and asset denominator"],
   [ratioIf (ok && income.total>0 && 4*income.owned ≥ 3*income.total) income.owned income.total],
   [ratioIf (ok && 2*assets.owned ≥ assets.total) assets.owned assets.total],
   [ratioIf ok income.owned 10000],
   [valueIf ok x.passiveKindAndGross.1],[valueIf ok (exceptedIncome x)],
   [valueIf ok x.licensedOrPrescribedActiveBank],[valueIf ok (insuranceExclusion x)],
   [valueIf ok x.relatedAllocableNonpassive],[valueIf ok x.export971],
   [traceIf (x.relatedAllocableNonpassive>0) "Foreign-corporation §954(d)(3) relationship and eligible payment"],
   [countIf (ok && sub) (x.subsidiaries.filter reachesQuarter).length],
   [ratioIf (ok && sub) assets.total 10000],[ratioIf (ok && sub) income.total 10000],
   [traceIf (ok && overlap) "Suspend PFIC during qualified period"],
   [traceIf (ok && overlap) "Apply to this shareholder's holding period"],
   [traceIf overlap "Period after 1997"],[traceIf (p.controlled && p.is951bShareholder) "CFC and US shareholder"],
   [traceIf reset "PFIC holding period resumes with day following qualified portion"],
   [traceIf (x.endedQualifiedPeriodAfter1997 && !reset) "Retain holding period for prior PFIC without purge"],
   [traceIf p.onlyOptionWithoutProof "No overlap relief until taxable US ownership under §958(a) established"],
   [valueIf (ok && !adj) x.valuePassiveTotal.2],[traceIf p.publiclyTraded "Public value measurement"],
   [traceIf (!adj && !p.publiclyTraded) "Default value measurement"],
   [valueIf (ok && adj) x.basisPassiveTotal.2],[traceIf (adj && p.controlled) "CFC E&P basis"],
   [traceIf (adj && p.adjustedBasisElection) "Elected E&P basis"],
   [traceIf p.adjustedBasisElection "Consent required for revocation"],
   [traceIf (x.regularNational || x.regularApproved) "Regular trading"],
   [traceIf x.regularNational "Registered exchange or national market"],[traceIf x.regularApproved "Approved market"],
   [valueIf (ok && insurerFits i) x.activeInsurance],[traceIf (insurerFits i) "Qualifying insurer"],
   [traceIf i.subjectL "Domestic analogue taxed under subchapter L"],
   [ratioIf (reported && 4*r>s.assets) r s.assets],
   [traceIf (alt && insurerFits i) "Alternative shareholder election qualifies"],
   [ratioIf (alt && 10*r ≥ s.assets) r s.assets],
   [traceIf (alt && i.predominant && i.solelyRunoffOrRating) "Alternative circumstances"],
   [traceIf (alt && i.predominant) "Predominant insurance business"],
   [traceIf (alt && i.solelyRunoffOrRating) "Runoff or ratings sole cause"],
   [valueIf reported r],[valueIf reported r],
   [valueIf reported (reserveCap s.lossesAdjustment)],
   [valueIf reported (reserveCap s.lifeHealthWithoutExcludedReserves)],
   [valueIf reported r],[valueIf reported (min s.lossesAdjustment.reported s.lossesAdjustment.legallyRequired),
     valueIf reported (min s.lifeHealthWithoutExcludedReserves.reported s.lifeHealthWithoutExcludedReserves.legallyRequired)],
   [valueIf reported s.lossesAdjustment.regulationCeiling,
     valueIf reported s.lifeHealthWithoutExcludedReserves.regulationCeiling],
   [traceIf reported "Last qualifying year ending within or with tested year"],
   [valueIf reported s.assets],[traceIf i.gaap.isSome "GAAP"],
   [traceIf (i.gaap.isNone && i.international.isSome) "IFRS"],
   [traceIf (reported && i.gaap.isNone && i.international.isNone) "Prescribed annual statement"],
   [traceIf i.statutoryRegulatorAndPeriod "Licensing or regulating body established by law"]]

def investorFundRows (x : FundClassification) : TradeRows :=
  let s := shareholderStatus x
  let share := attributedFund x.chain
  let owner := x.usOwner && share.1>0 && s == some true
  let indirect := owner && !x.chain.isEmpty
  let link := fun (t : FundOwnerLink) => x.chain.any (fun p => p.link == t)
  let startup := startupFinding x
  let change := changedBusinessFinding x
  let clear := x.nextTwoVerifiedClear == some true
  let dom := x.subsidiaries.any (fun q => q.domestic && reachesQuarter q)
  let pooled := owner && x.pooledFund
  let lease := x.lease.getD ⟨false,⟨2025,1,1⟩,0,[],0,false,false,false⟩
  let applyLease := countedLease lease
  let rate := spotAFR lease.beginning lease.months
  let extra := x.status.controlled && adjustedFund x
  [[ratioIf owner share.1 share.2],[traceIf indirect "US indirect ownership"],
   [ratioIf indirect share.1 share.2],
   [traceIf (x.chain.any (·.fromUSHolderWithoutRegulatoryException)) "Stop attribution at US holder"],
   [ratioIf (indirect && link (.company false)) share.1 share.2],
   [traceIf (link (.company true)) "Disregard overlap and 50% limit for PFIC intermediary"],
   [ratioIf (indirect && link .flowThrough) share.1 share.2],
   [ratioIf (indirect && link .optionWithinRegulations) share.1 share.2],
   [countIf indirect x.chain.length],
   [traceIf owner "PFIC stock", checkIf s.isNone "Verify company measurements or next two years"],
   [traceIf (owner && x.nonQefTaint && !x.purgedPriorYearGain) "Prior non-QEF taint",
     traceIf x.purgedPriorYearGain "Gain purge on last day of last PFIC year"],
   [traceIf (startup && clear) "Start-up exception"],[traceIf (x.firstGrossYear && !x.pficPredecessor) "Clean predecessor"],
   [traceIf startup "Two-year finding"],[traceIf (startup && clear) "Two following years clear"],
   [traceIf (change && clear) "Change-of-business exception"],
   [traceIf (!x.everPficBefore && !x.pficPredecessor) "Clean company and predecessors"],
   [traceIf change "Required findings"],[traceIf x.proceedsOfActiveBusinessFinding "Substantially all from active dispositions"],
   [traceIf (change && x.secretaryExpectsTwoClearYears) "Two clear years expected"],
   [traceIf (change && clear) "Two clear years realized"],
   [traceIf x.segregatedClass "Apply rules as separate corporation for this class"],
   [traceIf indirect "Attribute indirect transaction"],[traceIf (indirect && x.indirectDisposition) "Deemed disposition"],
   [valueIf indirect x.indirectDistribution],
   [traceIf (indirect && (x.indirectDisposition || x.indirectDistribution>0)) "Treat as shareholder event"],
   [traceIf indirect "Coordinate prior inclusions and §959(b)"],
   [traceIf (owner && x.pledgedWithoutException) "Collateral deemed disposed"],
   [traceIf (dom && x.subject531OrWaivedTreaty) "Qualified domestic stock rule"],
   [traceIf x.subject531OrWaivedTreaty "§531 applies or treaty waived"],
   [traceIf dom "At least 25% of domestic corporation by value"],
   [traceIf (dom && x.subject531OrWaivedTreaty) "Remove qualified domestic stock and income from passive amounts"],
   [traceIf dom "Domestic C stock excluding RIC and REIT"],
   [valueIf owner x.included951a1b],[traceIf pooled "Pooled income fund"],
   [traceIf (pooled && x.deductible642c3) "Exclude disposition gain from §1291"],
   [traceIf pooled "No §1293 inclusion"],[traceIf pooled "Test distribution without §1291(d)"],
   [traceIf applyLease "Include leased property"],
   [countIf applyLease lease.months],[valueIf (applyLease && (pfLeaseAsset lease).isSome) lease.measuredUnamortizedPV],
   [valueIf (applyLease && (leaseInitialPV lease).isSome) ((leaseInitialPV lease).getD 0)],
   [dateIf applyLease lease.beginning],
   [ratioIf (applyLease && rate.isSome) ((rate.map (·.ordinary)).getD 0) 10000],
   [countIf applyLease lease.months],[traceIf applyLease "Use spot AFR for lease term"],
   [traceIf (lease.relatedLessor || lease.avoidance) "Exclude lease"],
   [traceIf lease.relatedLessor "Related lessor"],[traceIf lease.avoidance "Avoidance purpose"],
   [valueIf extra (researchAsset x+licenseAsset x)],[valueIf extra (researchAsset x)],
   [valueIf extra (licenseAsset x)],[traceIf (extra && (x.relatedForeignLicensor || x.avoidanceLicense)) "Exclude license"],
   [traceIf (extra && x.relatedForeignLicensor) "Related foreign payee"],
   [traceIf (extra && x.avoidanceLicense) "Avoidance purpose"],
   [traceIf x.status.controlled "§957(a) controlled corporation"],
   [traceIf (owner && !x.reportingException) "File annual PFIC report"],
   [checkIf (!x.valuationIncomeAndEliminationVerified) "Confirm regulations on each class and intermediary"]]

def ownershipPfic (bp : Nat) : FundClassification :=
  {status := (Markets.ordinaryTest 75 0).current,regularNational := true,
   passiveKindAndGross := (75,100),valuePassiveTotal := (10,100),basisPassiveTotal := (60,100),
   subsidiaries := [⟨bp,⟨0,100,0,100⟩,false,0,0⟩],valuationIncomeAndEliminationVerified := true}

theorem percent_by_value_changes_status :
    shareholderStatus (ownershipPfic 2499) = some true ∧
    shareholderStatus (ownershipPfic 2500) = some false ∧
    shareholderStatus {(ownershipPfic 2500) with nonQefTaint := true} = some true :=
  by decide +kernel

theorem indirect_fund_skips_half_test :
    effectiveFraction ⟨4999,.company false,false⟩ = 0 ∧
    attributedFund [⟨4999,.company true,false⟩,⟨2500,.flowThrough,false⟩] = (12497500,100000000) :=
  by decide +kernel

def oneYearLease (months : Nat) : FundLease :=
  ⟨true,⟨2025,1,1⟩,months,[⟨10000,2⟩],9500,false,false,false⟩

theorem fund_basis_and_lease_term :
    pfLeaseAsset (oneYearLease 11) = some 0 ∧
    pfLeaseAsset (oneYearLease 12) = some 9500 ∧
    leaseInitialPV (oneYearLease 12) = some 9585 ∧
    researchAsset {(ownershipPfic 0) with researchAndReimbursementNewestFirst :=
      [(111,10),(50,20),(80,15),(300,0)]} = 196 :=
  by decide +kernel

inductive FundDefinition where
  | company (facts : FundClassification)
  | shareholder (facts : FundClassification)
  deriving Repr, ToJson, FromJson

def fundDefinitionsPlan : FundDefinition → Plan TradeEffect
  | .company x => ⟨"US:1297",companyFundRows x⟩
  | .shareholder x => ⟨"US:1298",investorFundRows x⟩

abbrev fundDefinitionsRule := readPlan fundDefinitionsPlan
theorem fundDefinitions_cases (k : String) (x : FundDefinition) (v : Judgments TradeEffect) :
    resolve (fundDefinitionsRule k) x = some v ↔ permits (fundDefinitionsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
