import TaxLaw.PartBasis
import TaxLaw.IncomeSitus

namespace TaxLaw.Conform
open Lean SourceReading

/-- Classification of an eligible business entity starting in 1997.
    The grandfathered election is applied before the exceptions
    to disregarding an entity. Civil liability is never changed. -/
inductive Form where
  | corporate | partnership | ignored
  deriving Repr, DecidableEq, ToJson, FromJson

structure Eligible where
  federal : Form
  corporateDuringPrior60Months : Bool
  businessIncomeOrResidentOwnerDuringPeriod : Bool
  electedAlignment : Bool
  purpose : String
  deriving Repr, ToJson, FromJson

def carryClass (s : Eligible) :=
  s.corporateDuringPrior60Months && s.businessIncomeOrResidentOwnerDuringPeriod && !s.electedAlignment
def entityClass (s : Eligible) := if carryClass s then Form.corporate else s.federal
def separateFor (sectionNo : String) :=
  ["17941","17942","18633.5","17039","23036"].contains sectionNo

structure Status where
  recognized : Form
  generallySeparate : Bool
  separateForPurpose : Bool
  purpose : String
  deriving Repr, ToJson, DecidableEq

def status (s : Eligible) : Status :=
  let ordinary := entityClass s != .ignored
  ⟨entityClass s,ordinary,ordinary || separateFor s.purpose,s.purpose⟩

def corporateStatus : Article "CA:23038" := ⟨direct (fun _ => true) status⟩

theorem llc_return (z : Eligible) (s : entityClass z = .ignored) (k : z.purpose = "18633.5") :
    (status z).generallySeparate = false ∧ (status z).separateForPurpose = true := by
  simp [status,s,k,separateFor]

def operator (k : String) : Eligible := ⟨.ignored,false,true,false,k⟩

def banks : Article "CA:23039" :=
  ⟨includes (fun x : Bool × Bool × Bool => x.1 || (x.2.1 && x.2.2))
    "national association or bank under court appointee or assignment for creditors"⟩

inductive Institution where
  | commercial (caPrincipal organizedAndOperatingUSorCA : Bool)
  | foreignUSBranchAgency | edge | agreement | other

def coveredInstitution : Institution → Bool
  | .commercial a b => a && b
  | .other => false
  | _ => true

def facility : Article "CA:23044" :=
  ⟨includes (fun z : Institution × Bool × Bool => coveredInstitution z.1 && z.2.1 && z.2.2)
    "international banking facility with separate books and only Reg D time deposits and extensions"⟩

/-- Amounts in a common fixed unit, including the same-year
    outstanding-asset average if elected. -/
structure Savings where
  domesticAssociationSupervised : Bool
  publicSavingsAndLoansPrincipal : Bool
  eligibleDirect : Nat
  remic : Nat
  qualifyingRemicBps : Nat
  all : Nat

def savings (p : Savings) :=
  let ratio := if p.qualifyingRemicBps ≥ 9500 then 10000 else p.qualifyingRemicBps
  p.domesticAssociationSupervised && p.publicSavingsAndLoansPrincipal &&
    6000*p.all ≤ p.eligibleDirect*10000 + ratio*p.remic

def earnedResidentialTreatment (plannedMultifamilyBps : Nat) (assurance actuallyWithin3 : Bool) :=
  (decide (plannedMultifamilyBps > 8000),assurance && actuallyWithin3)

def mortgageLender : Article "CA:17020.9" :=
  ⟨direct (fun p => p.all > 0 && p.eligibleDirect+p.remic ≤ p.all && p.qualifyingRemicBps ≤ 10000) savings⟩
def companyLender : Article "CA:23045.5" := ⟨mortgageLender.rule⟩

structure MortgagePool where
  remicOrDomesticBuildingAndLoan : Bool
  substantiallyAllDebt : Bool
  mortgageDebt : Nat
  totalDebtHeld : Nat
  maturitiesIssued : Nat
  paymentsLinked : Bool
  reitOrQualifiedSubsidiary : Bool

def pool (m : MortgagePool) :=
  !m.remicOrDomesticBuildingAndLoan && m.substantiallyAllDebt &&
    m.mortgageDebt ≤ m.totalDebtHeld && 2*m.mortgageDebt > m.totalDebtHeld &&
    2 ≤ m.maturitiesIssued && m.paymentsLinked

def mortgagePool : Article "CA:23048" :=
  ⟨direct pool (fun m => ("Separate corporation, not includible in consolidated return",m.reitOrQualifiedSubsidiary))⟩

theorem mortgage_thresholds :
    savings ⟨true,true,0,60,9500,100⟩ = true ∧
    savings ⟨true,true,0,60,9499,100⟩ = false ∧
    pool ⟨false,true,50,100,2,true,false⟩ = false ∧
    pool ⟨false,true,51,100,2,true,false⟩ = true := by decide +kernel

inductive Investment where
  | partner (ratios : Situs.Ratios) (asset : Situs.Asset)
    (interestDividendsOrSaleGains managesOrUnitaryManager : Bool)
  | alien (stockOrSecurities exclusivelyOwnAccount dealer : Bool)
  | other

structure CompanySource where
  propertyHereOrBusinessSitus : Bool
  activitiesHere : Bool
  otherLocalIncomeSelfOrRelevantUnitaryMember : Bool
  investment : Investment

def localIncome (s : CompanySource) := s.propertyHereOrBusinessSitus || s.activitiesHere

def alienTrading : Investment → Bool
  | .alien stock own dealer => stock && own && !dealer
  | _ => false

def investmentHere (s : CompanySource) :=
  !s.otherLocalIncomeSelfOrRelevantUnitaryMember &&
    match s.investment with
    | .partner r a kind manages => Situs.consistent r && Situs.investmentEntity r &&
      Situs.qualifying a && kind && !manages
    | q => alienTrading q

def caSource : Article "CA:23040" :=
  ⟨includes localIncome "Within-state source before specific exclusions"⟩
def investmentSource : Article "CA:23040.1" :=
  ⟨direct (fun _ : CompanySource => true)
    (fun x => (investmentHere x,alienTrading x.investment))⟩

theorem management_overrides (src : CompanySource) (i : Situs.Ratios) (a : Situs.Asset) (k : Bool) :
    investmentHere {src with investment := .partner i a k true} = false := by simp [investmentHere]

end TaxLaw.Conform
