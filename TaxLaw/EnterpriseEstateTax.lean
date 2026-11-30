import TaxLaw.MarketEntries
import TaxLaw.FamilyInstallments

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
open California (Date)
open California.Statute (plusDays)
open Procedure (months)
inductive LendingSource where
  | none | loans | receivables | leasing | ordinaryFacilities | relatedServices
  deriving Repr, DecidableEq, ToJson, FromJson

inductive OwnershipFlow where
  | direct | community | jointSpouses | indirect | family
  deriving Repr, DecidableEq, ToJson, FromJson

inductive EstateSaleKind where
  | sale | withdrawal | redemption | reorganization | inheritance | holdingSale | holdingWithdrawal | subsidiarySale | subsidiaryWithdrawal
  deriving Repr, DecidableEq, ToJson, FromJson
structure ActiveLender where
  managers : Nat
  operationalNonowners : Nat
  gross : Nat
  deriving Repr, ToJson, FromJson

structure EstateSale where
  kind : EstateSaleKind
  disposedValue : Nat
  cashAndProperty : Nat
  estateTaxPaidByEarlierDeadline : Nat
  qualifyingExchangeOrTransfer : Bool
  deriving Repr, ToJson, FromJson

structure FamilyInterest where
  facts : Additions.Inheritance
  owners : OwnershipFlow := .direct
  aggregateAdjustedShares : List Nat := []
  farmResidenceThresholdOnly : Nat := 0
  familyElection : Bool := false
  additionalDeemedBps : Nat := 0
  holdingElection : Bool := false
  nontradableHolding : Bool := false
  nontradableBusiness : Bool := true
  stockInside : Nat := 0
  separateStockQualified : Bool := false
  voteThroughHolding : Bool := false
  subsidiaryBps : Nat := 0
  subsidiaryPersons : Nat := 0
  eachCompanyOperatingBps : Nat := 0
  financeElection : Bool := false
  lending : LendingSource := .none
  substantialActivity : Bool := false
  priorFive : List ActiveLender := []
  anyTradabilityThreeYears : Bool := false
  financingAmount : Nat := 0
  test2035 : Bool := true
  directSkipTax : Nat := 0
  deriving Repr,ToJson,FromJson

structure EstateInstallments where
  interest : FamilyInterest
  death : Date
  paymentDue : Date
  electionDue : Date
  elected : Date
  deficiency : Nat := 0
  negligence : Bool := false
  deficiencyOnly : Bool := false
  notice : Option Date := none
  assessment : Option Date := none
  selectedInitial : Option Nat := none
  sales : List EstateSale := []
  missedAmount : Nat := 0
  lateMonthsOrParts : Nat := 0
  paidWithinSix : Bool := false
  incomeYearEnd : Option Date := none
  incomeDeadline : Option Date := none
  distributable : Nat := 0
  deemedDividends : Nat := 0
  distributions : Nat := 0
  incomeTax : Nat := 0
  taxAndInterestExcludingSweep : Nat := 0
  paidPrincipal : Nat := 0
  deriving Repr,ToJson,FromJson

def qualifyingLenderYears (i : FamilyInterest) :=
  (i.priorFive.filter fun y => y.managers ≥ 1 && y.operationalNonowners ≥ 10 && y.gross ≥ 5000000).length
def activeFinanceBusiness (i : FamilyInterest) :=
  i.lending != .none && !i.anyTradabilityThreeYears && (i.substantialActivity ||
    (i.priorFive.length ≤ 5 && qualifyingLenderYears i ≥ 3))
def combinedFamilyCompanies (i : FamilyInterest) :=
  (i.subsidiaryBps ≥ 2000 || (i.subsidiaryPersons > 0 && i.subsidiaryPersons ≤ 45)) &&
    i.eachCompanyOperatingBps ≥ 8000
def reducedFamilyRate (i : FamilyInterest) := !(i.familyElection || i.holdingElection)
def immediateFamilyFirst (i : FamilyInterest) := !reducedFamilyRate i || i.financeElection
def estateShares (i : FamilyInterest) :=
  i.aggregateAdjustedShares.isEmpty ||
    (i.aggregateAdjustedShares.length ≥ 2 && i.aggregateAdjustedShares.all (fun n => 2000 ≤ n && n ≤ 10000))
/-- The initial passive value includes the separate stock and financing amounts.
    Count qualifying exclusions once. The farm addend is solely for the threshold. -/
def normalizedFamily (i : FamilyInterest) : Additions.Inheritance :=
  let activeStock := combinedFamilyCompanies i || (i.holdingElection && i.separateStockQualified)
  let activeFinance := i.financeElection && activeFinanceBusiness i
  let extra := if i.familyElection || (i.holdingElection && i.voteThroughHolding) then i.additionalDeemedBps else 0
  {i.facts with
   includedCapitalOrVotingBps := i.facts.includedCapitalOrVotingBps+extra
   tax2001AfterCredits := i.facts.tax2001AfterCredits+i.directSkipTax
   passivePortion := i.facts.passivePortion - (if activeStock then i.stockInside else 0) -
     (if activeFinance then i.financingAmount else 0)
   selectedMonthsDelay := if immediateFamilyFirst i then 0 else i.facts.selectedMonthsDelay}

def familyInstallmentCount (i : FamilyInterest) : Nat :=
  if i.financeElection || (i.holdingElection && !i.nontradableBusiness) then 5 else 10
def enterpriseQualifies (i : FamilyInterest) : Bool :=
  let f := normalizedFamily i
  let testValue := {f with estateBusinessValue := f.estateBusinessValue+i.farmResidenceThresholdOnly}
  (Additions.estatePostpone testValue).toOption.any (·.qualified) && estateShares i && i.test2035 &&
    i.facts.passivePortion ≤ i.facts.estateBusinessValue &&
    i.stockInside + i.financingAmount ≤ i.facts.passivePortion &&
    (!i.familyElection || f.asBusiness == .partnership ||
       (f.asBusiness == .votingCorporation && i.nontradableBusiness)) &&
    (!i.holdingElection || i.nontradableHolding) &&
    (!i.financeElection || activeFinanceBusiness i) && f.installments ≤ familyInstallmentCount i

def electionBy6166 (x : EstateInstallments) :=
  if x.deficiencyOnly then x.notice.map (plusDays 60) else some x.electionDue
def electedInstallments (x : EstateInstallments) :=
  x.death.valid2025 && x.paymentDue.valid && x.elected.valid && x.elected.stamp ≥ x.death.stamp &&
    (electionBy6166 x).any (fun d => d.stamp ≥ x.elected.stamp) && enterpriseQualifies x.interest &&
    (!x.deficiencyOnly || (!x.negligence && x.deficiency > 0 &&
      x.notice.any (fun d => d.stamp ≤ x.elected.stamp)))
def firstEstatePayment (x : EstateInstallments) :=
  months x.paymentDue (normalizedFamily x.interest).selectedMonthsDelay
def estateCeilingFor (x : EstateInstallments) (amount : Nat) :=
  let i := normalizedFamily x.interest
  min amount (amount*Additions.activeValue i / Additions.adjusted i)
def initialEstateSelected (x : EstateInstallments) :=
  let top := estateCeilingFor x (normalizedFamily x.interest).tax2001AfterCredits
  if x.deficiencyOnly || !electedInstallments x then 0 else min top (x.selectedInitial.getD top)
def estateDeficiencySelected (x : EstateInstallments) :=
  if x.negligence || !electedInstallments x then 0 else
    let top := estateCeilingFor x x.deficiency
    if x.deficiencyOnly then min top (x.selectedInitial.getD top) else top
def remainingEstate (x : EstateInstallments) :=
  initialEstateSelected x + estateDeficiencySelected x - x.paidPrincipal
def estateRedemption (q : EstateSale) :=
  q.kind == .redemption && q.qualifyingExchangeOrTransfer && q.estateTaxPaidByEarlierDeadline ≥ q.cashAndProperty
def excludedEstateSale (q : EstateSale) :=
  estateRedemption q || (q.qualifyingExchangeOrTransfer && (q.kind == .reorganization || q.kind == .inheritance))
def relevantEstateSale (x : EstateInstallments) (s : EstateSale) :=
  !excludedEstateSale s && (x.interest.holdingElection ||
    ![EstateSaleKind.holdingSale,.holdingWithdrawal,.subsidiarySale,.subsidiaryWithdrawal].contains s.kind)
def estateDisposals (x : EstateInstallments) :=
  x.interest.facts.netDispositionsAndWithdrawalsAfterExceptions +
    ((x.sales.filter (relevantEstateSale x)).map (·.disposedValue)).sum
def comparableInterest (x : EstateInstallments) :=
  x.interest.facts.estateBusinessValue - ((x.sales.filter estateRedemption).map (·.disposedValue)).sum
def estateSoldEnough (x : EstateInstallments) :=
  estateDisposals x > 0 && 2*estateDisposals x ≥ comparableInterest x
def annualUndistributed (x : EstateInstallments) :=
  x.distributable + (if x.interest.holdingElection then x.deemedDividends else 0) -
    (x.distributions+x.incomeTax+x.taxAndInterestExcludingSweep)
def incomeSweep (x : EstateInstallments) :=
  if x.incomeYearEnd.any (fun d => d.stamp ≥ (firstEstatePayment x).stamp) then
    min (annualUndistributed x) (remainingEstate x) else 0
def missedEstatePayment (x : EstateInstallments) :=
  x.missedAmount > 0 && x.lateMonthsOrParts > 0
def estateCure (x : EstateInstallments) :=
  missedEstatePayment x && x.paidWithinSix && x.lateMonthsOrParts ≤ 6
def estateLateCharge (x : EstateInstallments) :=
  if electedInstallments x && estateCure x then
    (Additions.lateEstate x.missedAmount x.lateMonthsOrParts).2.1 else 0
def estateAcceleration (x : EstateInstallments) :=
  estateSoldEnough x || (missedEstatePayment x && !estateCure x)
def estateDates (x : EstateInstallments) :=
  if electedInstallments x then
    (List.range x.interest.facts.installments).map (fun i => months (firstEstatePayment x) (12*i)) else []
def dueDeficiencyCount (x : EstateInstallments) :=
  let d := if x.deficiencyOnly then some x.elected else x.assessment
  ((estateDates x).filter fun t => d.any (fun k => k.stamp ≥ t.stamp)).length
/-- Rev. Proc. 2024-40, §2.52. The $1.9M slice is in the 40% marginal estate bracket. -/
def estateOriginalCheapPortion (x : EstateInstallments) :=
  if reducedFamilyRate x.interest then min 760000 (initialEstateSelected x + estateDeficiencySelected x) else 0
structure InstallmentEstateResult where
  eligible : Bool
  selected : Nat
  deficiency : Nat
  dates : List Date
  arrivedDeficiencyNumerator : Nat
  twoPercentOriginally : Nat
  dueOnDemand : Nat
  incomePayment : Nat
  incomePaymentDue : Option Date
  lateChargeCents : Nat
  deriving Repr,DecidableEq,ToJson
def estatePaymentResult (x : EstateInstallments) : Option InstallmentEstateResult := do
  guard (x.death.valid2025 && x.elected.valid && x.electionDue.valid && x.paymentDue.valid)
  let demand := if estateAcceleration x then remainingEstate x else 0
  let sweep := if demand > 0 then 0 else incomeSweep x
  return ⟨electedInstallments x,initialEstateSelected x,estateDeficiencySelected x,
    estateDates x,estateDeficiencySelected x*dueDeficiencyCount x,estateOriginalCheapPortion x,
    demand,sweep,if sweep > 0 then x.incomeDeadline else none,estateLateCharge x⟩
def inheritedFirm : EstateInstallments :=
  {interest := {facts := Additions.familyValue 0 0}, death := ⟨2025,1,15⟩,
   paymentDue := ⟨2025,10,15⟩,electionDue := ⟨2025,10,15⟩,elected := ⟨2025,10,14⟩}
theorem strict_family_estate_test :
    !enterpriseQualifies {facts := Additions.familyValue 1500000 0} ∧
    enterpriseQualifies {facts := Additions.familyValue 1499999 0} := by decide +kernel
theorem initial_family_ceiling :
    initialEstateSelected inheritedFirm = 2000000 ∧
    estateOriginalCheapPortion inheritedFirm = 760000 ∧
    firstEstatePayment inheritedFirm = ⟨2030,10,15⟩ := by decide +kernel
theorem estate_half_withdrawn :
    estateSoldEnough {inheritedFirm with sales := [⟨.withdrawal,6000000,0,0,false⟩]} ∧
    !estateSoldEnough {inheritedFirm with sales := [⟨.withdrawal,5999999,0,0,false⟩]} := by decide +kernel

def estateFirmPaymentRows (x : EstateInstallments) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let pay (b : Bool) (n : Nat) := ratioIf b n 100
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let i := x.interest
  let f := normalizedFamily i
  let v := Additions.activeValue f
  let t := electedInstallments x
  let d := estateDeficiencySelected x
  let b := f.asBusiness == .partnership && f.carryingOn
  let c := f.asBusiness == .votingCorporation && f.carryingOn
  let k := t && i.familyElection
  let h := t && i.holdingElection
  let w := t && i.financeElection
  let s (kind : EstateSaleKind) := t && x.sales.any (fun q => q.kind == kind)

  List.flatten
    [[[ok t],
      [val t (initialEstateSelected x)],
      [val t v],
      [val t (Additions.adjusted f)],
      [dateIf t (firstEstatePayment x)],
      [ok (Additions.closely f)],
      [ok (f.asBusiness == .sole && f.carryingOn)],
      [ok b],
      [ok (b && f.includedCapitalOrVotingBps ≥ 2000)],
      [countIf (b && f.countedOwners ≤ 45) f.countedOwners],
      [ok c],
      [ok (c && f.includedCapitalOrVotingBps ≥ 2000)],
      [countIf (c && f.countedOwners ≤ 45) f.countedOwners],
      [ok (Additions.closely f)],
      [ok (Additions.closely f)],
      [countIf (i.owners == .community || i.owners == .jointSpouses) 1],
      [ok (i.owners == .community)],
      [ok (i.owners == .jointSpouses)],
      [countIf (i.owners == .community || i.owners == .jointSpouses) 1],
      [ok (i.owners == .indirect)],
      [ok (i.owners == .family)],
      [val (i.farmResidenceThresholdOnly > 0) (v+i.farmResidenceThresholdOnly)],
      [val t f.estateBusinessValue],
      [val t v],
      [val t (Additions.adjusted f)],
      [countIf k i.additionalDeemedBps],
      [countIf k i.additionalDeemedBps],
      [dateIf k (firstEstatePayment x)],
      [val k (estateOriginalCheapPortion x)],
      [ok (k && i.nontradableBusiness)],
      [val h i.stockInside],
      [val h i.stockInside],
      [dateIf h (firstEstatePayment x)],
      [val h (estateOriginalCheapPortion x)],
      [ok (h && i.nontradableBusiness)],
      [countIf (h && !i.nontradableBusiness) (familyInstallmentCount i)],
      [countIf (h && i.voteThroughHolding) i.additionalDeemedBps]],
     List.replicate 3 [ok h],
     [[val t v]],
     List.replicate 3 [val t f.passivePortion],
     [[ok h],
      [ok (h && i.separateStockQualified)],
      [ok (combinedFamilyCompanies i)],
      [ok (i.subsidiaryBps ≥ 2000 || (i.subsidiaryPersons > 0 && i.subsidiaryPersons ≤ 45))],
      [ok (i.eachCompanyOperatingBps ≥ 8000)],
      [ok (combinedFamilyCompanies i)],
      [val w i.financingAmount],
      [val w i.financingAmount],
      [dateIf w (firstEstatePayment x)],
      [countIf w (familyInstallmentCount i)],
      [ok (activeFinanceBusiness i)],
      [ok (activeFinanceBusiness i)],
      [ok (w && i.substantialActivity)],
      [countIf w (qualifyingLenderYears i)],
      [ok (i.lending != .none)],
      [ok (i.lending == .loans)],
      [ok (i.lending == .receivables)],
      [ok (i.lending == .leasing)],
      [ok (i.lending == .ordinaryFacilities)],
      [ok (i.lending == .relatedServices)],
      [traceIf i.anyTradabilityThreeYears "Lending election unavailable"],
      [countIf (!i.aggregateAdjustedShares.isEmpty && estateShares i) i.aggregateAdjustedShares.length],
      [dateIf (!x.deficiencyOnly) x.electionDue],
      [ratioIf (t && !x.deficiencyOnly && !x.negligence) (d * dueDeficiencyCount x) f.installments],
      [val t (estateOriginalCheapPortion x)],
      [traceIf (t && f.selectedMonthsDelay > 0) "Annual interest during deferral"],
      [countIf t f.installments],
      [ok (t && d > 0 && dueDeficiencyCount x > 0)],
      [countIf (t && f.selectedMonthsDelay < 60) f.selectedMonthsDelay],
      [val (t && estateSoldEnough x) (estateDisposals x)],
      [ok (s .sale)],
      [ok (s .withdrawal)],
      [val (t && estateSoldEnough x) (estateDisposals x)],
      [val (t && estateSoldEnough x) (remainingEstate x)],
      [ok (x.sales.any estateRedemption)],
      [ok (x.sales.any estateRedemption)],
      [val (x.sales.any estateRedemption) (comparableInterest x)],
      [ok (x.sales.any estateRedemption)],
      [ok (x.sales.any fun a => a.kind == .reorganization && excludedEstateSale a)],
      [ok (x.sales.any fun a => a.kind == .inheritance && excludedEstateSale a)],
      [ok (h && (s .holdingSale || s .holdingWithdrawal))],
      [ok (h && s .holdingSale)],
      [ok (h && s .holdingWithdrawal)],
      [ok (h && (s .holdingSale || s .holdingWithdrawal))],
      [ok (h && (s .subsidiarySale || s .subsidiaryWithdrawal))],
      [ok (h && s .subsidiarySale)],
      [ok (h && s .subsidiaryWithdrawal)],
      [ok (h && (s .subsidiarySale || s .subsidiaryWithdrawal))],
      [val (t && !estateAcceleration x) (incomeSweep x)],
      [val t (annualUndistributed x)],
      [val t x.distributions],
      [val t x.incomeTax],
      [val t x.taxAndInterestExcludingSweep],
      [val h x.deemedDividends],
      [val (t && missedEstatePayment x && !estateCure x) (remainingEstate x)],
      [ok (t && estateCure x)],
      [ok (t && estateCure x)],
      [traceIf (t && estateCure x) "Ordinary rate during delinquency"],
      [pay (t && estateCure x) (estateLateCharge x)],
      [pay (t && estateCure x) (5*x.missedAmount)],
      [countIf (t && estateCure x) x.lateMonthsOrParts],
      [pay (t && estateCure x) (estateLateCharge x)],
      [ok (t && x.deficiencyOnly)],
      [val x.deficiencyOnly x.deficiency],
      [ok (enterpriseQualifies i)],
      [ok (t && x.deficiencyOnly)],
      [ok (t && x.deficiencyOnly)],
      [day (if x.deficiencyOnly then electionBy6166 x else none)],
      [ratioIf (t && x.deficiencyOnly) (d*dueDeficiencyCount x) f.installments],
      [val t i.directSkipTax],
      [checkIf t "Regulations"],
      [checkIf t "6165"],
      [checkIf t "6324A"],
      [checkIf t "6503"],
      [val t (estateOriginalCheapPortion x)],
      [ok i.test2035]]]

def familyEstatePaymentCalcRule (k : String) (x : EstateInstallments) : Option (Resolution InstallmentEstateResult) := do
  guard (["US:6166"].contains k)
  let r ← estatePaymentResult x
  return .onlyWhen true r r

theorem familyEstatePaymentCalc_exact (k : String) (x : EstateInstallments) (r : InstallmentEstateResult) :
    resolve (familyEstatePaymentCalcRule k) x = some r ↔ permits (familyEstatePaymentCalcRule k) x r :=
  prescribed_effect _ _ _

inductive FamilyEstatePaymentQuestion where
  | estateFirmPayment (facts : EstateInstallments)
  deriving Repr, ToJson, FromJson

def familyEstatePaymentPlan : FamilyEstatePaymentQuestion → Plan TradeEffect
  | .estateFirmPayment x => ⟨"US:6166",estateFirmPaymentRows x⟩

abbrev familyEstatePaymentRule := readPlan familyEstatePaymentPlan
theorem familyEstatePayment_cases (k : String) (x : FamilyEstatePaymentQuestion) (v : Judgments TradeEffect) :
    resolve (familyEstatePaymentRule k) x = some v ↔ permits (familyEstatePaymentRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
