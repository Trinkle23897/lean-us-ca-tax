import TaxLaw.MarketEntries
import TaxLaw.ElectionContinuityForS
import TaxLaw.ReserveConversion
import TaxLaw.ExchangeOfAPooledFund
import TaxLaw.OrdinaryIssuer

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

def custodian : FiduciaryLaw.Capacity584 → Bool
  | .custodian .. => true
  | _ => false

structure LoanInstitution where
  reserve : DamageLaw.Reserve
  size : Option DamageLaw.Banksize := none
  distress : Option DamageLaw.Distress := none
  period : Option DamageLaw.Transition := none
  retain : Option DamageLaw.Runoff := none
  debt : Option DamageLaw.GivenDebt := none
  other : Option DamageLaw.OtherBank := none
  disposition : Option DamageLaw.LoanSale := none
  deposits : Option DamageLaw.Savings := none
  savings : Option EnterpriseLaw.SeparateBooks := none
  participant : Option FiduciaryLaw.Participant584 := none
  reorganization : Option FiduciaryLaw.Reorganization584 := none
  companyValues : Option (List Nat) := none
  company : Option Financial.Bank := none
  owner : Option Financial.Client := none
  deriving Repr, FromJson, ToJson

structure InstitutionalIncome where
  large : Bool
  usReserve : Option (Bool × Nat)
  caReserve : Option (Bool × Nat)
  delay : Option Bool
  cutoff : Option (Nat × Nat × Nat)
  conversion : Option (Nat × Nat)
  debt : Option (DebtCost.Character × Nat)
  nonCapitalBankShares : Option Bool
  ordinary : Option Bool
  ordinaryState : Option Bool
  interest : Option (Bool × Nat)
  departments : Option Nat
  pass : Option FiduciaryLaw.FundShare
  exchanged : Option FiduciaryLaw.Carries584
  byCompany : Option (List Nat × Nat)
  companyTaxes : Option (Int × Int)
  ownerTaxes : Option (Int × Int)
  deriving Repr, DecidableEq, ToJson

def accountForBank (x : LoanInstitution) : InstitutionalIncome :=
  let size := x.size.map fun c =>
    ((c.present::c.previous).filter (fun t => t.taxableYearBegan > 19861231)).foldl
      (fun m t => max m (DamageLaw.aggregate t)) 0
  let p := x.reserve.loans
  let maximum := max p.maximumAverageAssetBasisOfSelfOrControlledGroupSince1987 (size.getD 0)
  let report := { x.reserve with loans := { p with maximumAverageAssetBasisOfSelfOrControlledGroupSince1987 := maximum } }
  let large := Financial.large report.loans
  let pause := x.distress.bind DamageLaw.postpone
  let cut := if large then x.retain.bind DamageLaw.retainReserve else none
  let conversion := x.period.bind fun t =>
    if !large || cut.isSome || t.firstMemberBP < 1000 || t.firstMemberBP > 10000 ||
       (x.distress.isSome && pause.isNone) ||
       x.distress.any (fun d => d.inDisqualificationYear && d.firstYearElectionBP != t.firstMemberBP)
    then none else some (DamageLaw.installments { t with suspendedNow := pause.getD t.suspendedNow })
  let exchange := x.reorganization.bind FiduciaryLaw.amounts584
  { large := large
    usReserve := DamageLaw.addReserve false report
    caReserve := DamageLaw.addReserve true report
    delay := pause
    cutoff := cut
    conversion := conversion
    debt := x.debt.map (DamageLaw.badLoan false)
    nonCapitalBankShares := x.other.bind (DamageLaw.bankShares)
    ordinary := x.disposition.map (DamageLaw.bankDisposition false)
    ordinaryState := x.disposition.map (DamageLaw.bankDisposition true)
    interest := x.deposits.map (DamageLaw.accounts)
    departments := x.savings.bind EnterpriseLaw.sumInstead
    pass := x.participant.bind FiduciaryLaw.shares584
    exchanged := exchange
    byCompany := exchange.bind (fun e => x.companyValues.bind (fun a => FiduciaryLaw.perCompany (e.fundGain,a)))
    companyTaxes := x.company.bind (fun k => (Financial.bankTax k).toOption.map (fun v => (v.corporation.federal.netTax,v.corporation.california.tax)))
    ownerTaxes := x.owner.bind (fun k => (Financial.shareTax k).toOption.map (fun v => (v.owner.federal.line.netTax,v.owner.california.netTax))) }

def applyAccountForBank (x : LoanInstitution) := some (accountForBank x)

def institutionBook : LoanInstitution :=
  { reserve := DamageLaw.fundReserve 500000000, participant := some FiduciaryLaw.fundQuarter,
    reorganization := some (FiduciaryLaw.pooledShares 400), companyValues := some [200,500],
    deposits := some ⟨true,false,false,false,false,80000,true⟩,
    savings := some ⟨true,true,true,true,true,6000,1800⟩, disposition := some (DamageLaw.overseasBank false) }

def pairedBankAndParticipant : LoanInstitution :=
  { institutionBook with company := some (Financial.loanBook 500000000), owner := some (Financial.pooledShare true) }

theorem group_excess_precludes_changes_to_reserve :
    let z := institutionBook
    (accountForBank z).usReserve = some (true,30000) ∧
    (accountForBank { z with
      size := some ⟨⟨20250101,500000000,some 509000001,9000000⟩,[],true⟩ }).usReserve = some (false,0) :=
  by decide +kernel

theorem pooled_uplift_allocated_by_market_value :
    (accountForBank institutionBook).byCompany = some ([21000,52500],700) := by decide +kernel

def financialAssetsRows (x : LoanInstitution) : TradeRows :=
  let v := accountForBank x
  let ok (b : Bool) := traceIf b "Applicable"

  [[cashProjection (v.debt.filter (fun _ => x.debt.any DamageLaw.GivenDebt.bank582a)) (fun z => z.2)],
   [ok (v.nonCapitalBankShares.any (fun z => z))],
   [ok (v.ordinary.any (fun z => z))],
   [ok (x.disposition.any (fun z => DamageLaw.qualifiesLender z))],
   [ok (x.disposition.any (fun z => z.bank581 || z.bankExceptForeignStatus))],
   [ok (x.disposition.any (fun z => z.institution591))],
   [ok (x.disposition.any (fun z => z.smallInvestor1958))],
   [ok (x.disposition.any (fun z => z.createdByStateActForEconomyAndIndustryRegionalOrStatewide && z.primarilyForBusinessLoansNotOrdinarilyMadeExceptParticipation))],
   [ok (x.disposition.any (fun z => z.createdByStateActForEconomyAndIndustryRegionalOrStatewide && z.primarilyForBusinessLoansNotOrdinarilyMadeExceptParticipation))],
   [ok (x.disposition.any (fun z => z.bankExceptForeignStatus && z.effectivelyConnectedUSBanking))]]

def fundParticipantRows (x : LoanInstitution) : TradeRows :=
  let v := accountForBank x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let fund := (x.participant.map FiduciaryLaw.Participant584.fund).orElse (fun _ => x.reorganization.map FiduciaryLaw.Reorganization584.fund)
  let capacities := (fund.map FiduciaryLaw.Pool.capacities).getD []
  let common := fund.any FiduciaryLaw.common584

  List.flatten
    [[[ok common],
      [ok (fund.any FiduciaryLaw.collective584)],
      [ok (capacities.any (fun c => FiduciaryLaw.accepted584 c && !custodian c))]],
     List.replicate 3 [ok (capacities.any (fun c => custodian c && FiduciaryLaw.accepted584 c))],
     [[ok (fund.any FiduciaryLaw.Pool.conformsToFRBorOCC)],
      [ok (fund.any (fun z => z.affiliatedOthersContribute && z.withinAffiliationPeriodMemberTrusteeOrCotrustees))],
      [val common 0],
      [ok v.pass.isSome],
      [cashProjection v.pass (fun z => z.participant.short)],
      [cashProjection v.pass (fun z => z.participant.long)],
      [cashProjection v.pass (fun z => z.participant.ordinary)],
      [cashProjection v.pass (fun z => z.qualifiedIncluded)],
      [ok v.pass.isSome],
      [cashProjection x.participant (fun z => z.shortTerm+z.longTerm)],
      [cashProjection v.pass (fun z => z.participant.ordinary)],
      [cashProjection x.participant (fun z => (z.nonCapitalGross-z.allowedExcept170And172 : Nat))],
      [cashProjection x.participant (fun z => (z.allowedExcept170And172-z.nonCapitalGross : Nat))],
      [cashProjection x.participant (fun z => z.allowedExcept170And172)],
      [cashProjection v.pass (fun z => z.participant.separateWithdrawal)],
      [day (x.participant.map (fun z => z.participantYearEnd))],
      [cashProjection x.participant (fun z => z.allowedExcept170And172)],
      [ok (x.reorganization.any (fun z => FiduciaryLaw.exchange584 z))],
      [ok (x.reorganization.any (fun z => z.substantiallyAllToRICsStockOnlyIgnoringAssumptions))],
      [ok (x.reorganization.any (fun z => z.distributeSolelyInExchangeForFundInterests))],
      [cashProjection v.exchanged (fun z => z.participantExchangeGainLoss)],
      [cashProjection v.exchanged (fun z => z.acquiredAssetsBasis)],
      [cashProjection v.exchanged (fun z => z.basisStock)],
      [cashProjection x.reorganization (fun z => z.liabilities357d)],
      [cashProjection v.exchanged (fun z => z.fundGain)],
      [cashProjection v.exchanged (fun z => z.fundGain)],
      [cashProjection v.exchanged (fun z => z.acquiredAssetsBasis)],
      [cashProjection x.reorganization (fun z => z.participantBasisAfterPreExchangeGainAdjustment)],
      [num (v.byCompany.map (fun z => z.1.length))],
      [cashProjection x.reorganization (fun z => z.liabilities357d)],
      [cashProjection x.reorganization (fun z => z.liabilities357d)],
      [ok (x.reorganization.any (fun z => FiduciaryLaw.exchange584 z))],
      [dateIf common ⟨2025,12,31⟩]]]

def institutionReservesRows (x : LoanInstitution) : TradeRows :=
  let v := accountForBank x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let num (t : Option Nat) := countIf t.isSome (t.getD 0)
  let p := x.reserve.loans
  let live := v.usReserve.any Prod.fst
  let retaining := v.cutoff.isSome
  let history := p.current :: p.preceding

  List.flatten
    [[[cashProjection v.usReserve (fun z => z.2)],
      [ok (Financial.institution p.charter)],
      [ok (Financial.institution p.charter)],
      [ok x.reserve.domesticExceptForForeignAndRestrictedToECI],
      [cashProjection v.usReserve (fun z => z.2)],
      [val live (Financial.estimate p)],
      [ratioIf live (((history.map Financial.Loans.losses).sum-(history.map Financial.Loans.recoveries).sum : Nat)*p.current.closing) ((history.map Financial.Loans.closing).sum)],
      [val live p.reserveBase],
      [val live p.reserveBase],
      [ratioIf (live && p.current.closing < p.loansBase) (p.reserveBase*p.current.closing) p.loansBase],
      [countIf live 1987],
      [traceIf live "Use regulatory loan definition and recovery data"],
      [ok v.large],
      [ok v.large],
      [cashProjection x.size (fun z => z.present.ownBasis)],
      [cashProjection x.size (fun z => DamageLaw.aggregate z.present)]],
     List.replicate 3 [ok (v.large && !retaining)],
     [[cashProjection v.conversion (fun z => z.2)],
      [cashProjection x.period (fun z => (Financial.newMethod z.net481a z.firstMemberBP).headD 0)],
      [cashProjection v.conversion (fun z => z.2)]],
     List.replicate 3 [ok (v.delay.any (fun z => z))],
     [[ok (x.distress.any (fun z => z.inDisqualificationYear && z.firstYearElectionBP > 1000))],
      [ok (x.distress.any (fun z => 4*DamageLaw.impaired z > 3*DamageLaw.capital z))],
      [fractionProjection x.distress (fun z => ((DamageLaw.impaired z : Int),DamageLaw.capital z))],
      [cashProjection x.distress (fun z => DamageLaw.impaired z)],
      [cashProjection x.distress (fun z => DamageLaw.capital z)],
      [ok (x.size.any (fun z => z.present.group1563a1Average?.isSome))],
      [ok (x.size.any (fun z => z.present.group1563a1Average?.isSome))],
      [cashProjection x.distress (fun z => DamageLaw.impaired z)],
      [cashProjection x.distress (fun z => DamageLaw.capital z)],
      [num (x.distress.map (fun z => z.lastDayOfYearOrPrescribedInstallmentDate))],
      [ok retaining],
      [ok retaining],
      [cashProjection v.cutoff (fun z => z.1)],
      [val retaining 0],
      [cashProjection v.cutoff (fun z => z.2.1)],
      [ok (x.size.any (fun z => (DamageLaw.disqualified z).2))],
      [ok (x.size.any (fun z => z.present.group1563a1Average?.isSome))],
      [ok (x.size.any (fun z => (DamageLaw.disqualified z).2))],
      [cashProjection x.size (fun z => z.present.intercompanyInterestNotEliminated)]]]

def accountsWithdrawableRows (x : LoanInstitution) : TradeRows :=
  let v := accountForBank x
  let ok (b : Bool) := traceIf b "Applicable"

  [[cashProjection v.interest (fun z => z.2)],
   [ok (v.interest.any (fun z => z.1))],
   [ok (x.deposits.any (fun z => z.sharesSubjectToAndOperatesUnderMutualLaw))],
   [ok (x.deposits.any (fun z => z.sharesSubjectToAndOperatesUnderMutualLaw))]]

def savingsSeparateLifeRows (x : LoanInstitution) : TradeRows :=
  let v := accountForBank x
  let ok (b : Bool) := traceIf b "Applicable"

  [[cashProjection v.departments (fun z => z)],
   [cashProjection x.savings (fun z => z.businessPartialTaxWithoutDepartment)],
   [cashProjection x.savings (fun z => z.departmentOnlyTaxUnderL)],
   [ok (x.savings.any (fun z => z.wouldBeLifeCompany816))]]

def regulatedBanksCalcRule (k : String) (x : LoanInstitution) : Option (Resolution InstitutionalIncome) := do
  guard (["US:582","US:584","US:585","US:591","US:594"].contains k)
  let r ← applyAccountForBank x
  return .onlyWhen true r r

theorem regulatedBanksCalc_exact (k : String) (x : LoanInstitution) (r : InstitutionalIncome) :
    resolve (regulatedBanksCalcRule k) x = some r ↔ permits (regulatedBanksCalcRule k) x r :=
  prescribed_effect _ _ _

inductive RegulatedBanksQuestion where
  | financialAssets (facts : LoanInstitution)
  | fundParticipant (facts : LoanInstitution)
  | institutionReserves (facts : LoanInstitution)
  | accountsWithdrawable (facts : LoanInstitution)
  | savingsSeparateLife (facts : LoanInstitution)
  deriving Repr, ToJson, FromJson

def regulatedBanksPlan : RegulatedBanksQuestion → Plan TradeEffect
  | .financialAssets x => ⟨"US:582",financialAssetsRows x⟩
  | .fundParticipant x => ⟨"US:584",fundParticipantRows x⟩
  | .institutionReserves x => ⟨"US:585",institutionReservesRows x⟩
  | .accountsWithdrawable x => ⟨"US:591",accountsWithdrawableRows x⟩
  | .savingsSeparateLife x => ⟨"US:594",savingsSeparateLifeRows x⟩

abbrev regulatedBanksRule := readPlan regulatedBanksPlan
theorem regulatedBanks_cases (k : String) (x : RegulatedBanksQuestion) (v : Judgments TradeEffect) :
    resolve (regulatedBanksRule k) x = some v ↔ permits (regulatedBanksRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
