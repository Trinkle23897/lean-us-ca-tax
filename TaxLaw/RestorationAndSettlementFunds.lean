import TaxLaw.DeferredSaleInterest
import TaxLaw.ReserveTax
namespace TaxLaw.EntityIncomeLaw
open Lean
deriving instance Repr, ToJson, FromJson for Accounts.Reserve

def mine (s : Accounts.Reserve) :=
    if s.electedQualifiedAssetsAndPortion && !s.completionRevocationDisposal
    then some (Accounts.reserveAmounts s) else none

theorem reserve_closure (s : Accounts.Reserve) (r : Nat × Nat × Nat) :
    mine s=some r ↔ s.electedQualifiedAssetsAndPortion ∧ ¬s.completionRevocationDisposal ∧
     let start := if s.firstYear then 0 else s.opening+s.interestCompoundedAtApplicableRates
     let expense := s.closingOrReclamationCash
     let allowed := s.currentCostDisturbedOrProducedThisYear
     r.1 = max allowed (expense-start) ∧ start+r.1=expense+r.2.1+r.2.2 ∧
       r.2.2≤s.totalEligibleCurrentCosts ∧ (r.2.1=0 ∨ r.2.2=s.totalEligibleCurrentCosts) := by
    rcases r with ⟨_,_,_⟩
    by_cases he : s.electedQualifiedAssetsAndPortion <;> by_cases hd : s.completionRevocationDisposal <;>
      simp [mine,Accounts.reserveAmounts,he,hd]
    omega

structure FundGross where
    contributionsIncludedBeforeExclusion : Nat
    otherFundGross : Nat
    deductible468AorQualified468BContributions : Nat
    operatingExpensesDeductibleByCorporationAndPermittedForFund : Nat
    electedQualifiedFundAmountsConfirmed : Bool
    deriving Repr,ToJson,FromJson

/-- For §468A the expense input excludes payments to the taxpayer.
    For §468B the fund must be designated. The rate replaces other
    taxation of this income. Monetary items and rates are for 2025. -/
def targetedRate (nuclear ca : Bool) :=
    if ca then SmallFirm.cRate true false else if nuclear then 2000 else 3700

def modifiedGross (p : FundGross) :=
    p.contributionsIncludedBeforeExclusion-p.deductible468AorQualified468BContributions+
       p.otherFundGross-p.operatingExpensesDeductibleByCorporationAndPermittedForFund

def fundTaxable (p : FundGross) :=
    p.electedQualifiedFundAmountsConfirmed &&
       p.deductible468AorQualified468BContributions ≤ p.contributionsIncludedBeforeExclusion

structure ReplacementTax where
    income : Nat
    rateBP : Nat
    replacesOtherTaxOnTheIncome : Bool
    amount : Nat
    deriving Repr,ToJson,DecidableEq

def replacementTax (nuclear ca : Bool) (p : FundGross) : ReplacementTax :=
    let rate := targetedRate nuclear ca
    ⟨modifiedGross p,rate,true,DRD.ratio rate 10000 (modifiedGross p)⟩

def fundCharge (nuclear ca : Bool) (p : FundGross) :=
   if fundTaxable p then some (replacementTax nuclear ca p) else none

theorem taxes_in_lieu (nuclear ca : Bool) (p : FundGross) (r : ReplacementTax) :
    fundCharge nuclear ca p=some r ↔ fundTaxable p ∧
    r.income=p.contributionsIncludedBeforeExclusion+p.otherFundGross-
          (p.deductible468AorQualified468BContributions+p.operatingExpensesDeductibleByCorporationAndPermittedForFund) ∧
    r.replacesOtherTaxOnTheIncome ∧
    r.rateBP=(if ca then 884 else if nuclear then 2000 else 3700) ∧
    r.amount=DRD.ratio r.rateBP 10000 r.income := by
   cases r; simp [fundCharge,fundTaxable,replacementTax,modifiedGross,targetedRate,SmallFirm.cRate]; grind

structure PairedFunds where
    nuclear : Bool
    federal : FundGross
    california : FundGross
    deriving Repr,ToJson,FromJson

structure FundLiability where
    federal : ReplacementTax
    california : ReplacementTax
    total : Nat
    deriving Repr,ToJson,DecidableEq

def bothFunds (s : PairedFunds) : Except String FundLiability :=
   match fundCharge s.nuclear false s.federal, fundCharge s.nuclear true s.california with
   | some a,some b => .ok ⟨a,b,a.amount+b.amount⟩
   | _,_ => .error "Resolve the fund's statutory status, allowable expenses and qualification of payments under each code."

theorem same_fund_both_returns (s : PairedFunds) (b : FundLiability) :
   bothFunds s = .ok b ↔
      fundCharge s.nuclear false s.federal = some b.federal ∧
      fundCharge s.nuclear true s.california = some b.california ∧
      b.total=b.federal.amount+b.california.amount := by
   cases b; unfold bothFunds; split <;> grind

def fundAmounts : FundGross := ⟨100000,22000,100000,2000,true⟩
def pairedFunds (nuclear : Bool) : PairedFunds := ⟨nuclear,fundAmounts,fundAmounts⟩

structure DecommissionCatchup where
   taxableYear : Nat
   balanceBefore : Nat
   targetWithAllowed1985and1986 : Nat
   additionalContributed : Nat
   deriving Repr,ToJson,FromJson

def nuclearCatchup (r : DecommissionCatchup) :=
   if r.taxableYear==1987 then min r.additionalContributed
      (r.targetWithAllowed1985and1986-r.balanceBefore) else 0

theorem historical_nuclear_catchup (x : DecommissionCatchup) (n : Nat) :
    some (nuclearCatchup x)=some n ↔
     let need := x.targetWithAllowed1985and1986-x.balanceBefore
     (x.taxableYear≠1987 ∧ n=0) ∨
     (x.taxableYear=1987 ∧ n≤need ∧ n≤x.additionalContributed ∧ (n=need ∨ n=x.additionalContributed)) := by
    simp [nuclearCatchup]; grind
end TaxLaw.EntityIncomeLaw
