import TaxLaw.PaymentsByInvestmentFunds
import TaxLaw.DistributionReturn
namespace TaxLaw.EntityIncomeLaw
open Lean
/-- A fund and one single California resident. Ordinary dividends
    and capital gain dividends are separately reported amounts.
    The holder has one lot, wages and the common 2025 distributions.
    Exclude retained-gain credits, 199A dividends, special gains,
    credits, other deductions and an investment-interest election. -/
structure Shareholder where
    company : Funds.Return
    wages : Nat
    ordinary : Funds.Dividend
    capitalGainDividend2025 : Nat
    holding : Taxable.Holding
    attributionAndSimplifiedReturnConfirmed : Bool
    deriving Repr,ToJson,FromJson

/-- An ordinary §855 payment in 2026 deducted by the fund for
    2025 can count here only with the December record-date rule. -/
def currentPayout (s : Funds.Return) :=
    s.ordinaryPaid2025+((s.ordinarySpill.map (fun x =>
         if x.deemedDecemberOnRecordDateRule then x.eligiblePaid else 0)).getD 0)

theorem spill_separated (p : Funds.Return) (s : Funds.Spill) (was : p.ordinarySpill=some s)
    (deemed : s.deemedDecemberOnRecordDateRule=false) : currentPayout p=p.ordinaryPaid2025 := by
    simp [currentPayout,was,deemed]

def participation (s : Shareholder) :=
    s.attributionAndSimplifiedReturnConfirmed && s.wages≥60000 &&
     s.wages+s.ordinary.total+s.capitalGainDividend2025≤200000 &&
     !s.ordinary.gainDividend && s.ordinary.adjustedGross>0 &&
     s.ordinary.qualifiedReported≤s.ordinary.total &&
     s.ordinary.total≤currentPayout s.company && s.capitalGainDividend2025≤s.company.gainsPaid

def ownerStatement (x : Shareholder) : Taxable.DividendInput :=
    let a := (Funds.eligible x.ordinary).2
    ⟨Payout.ordinaryOwner x.wages true x.capitalGainDividend2025 0,
      ⟨⟨true,false,false,false,false,false⟩,x.holding,x.ordinary.total,a,false,0⟩,true⟩

structure TwoReturns where
    companyFederal : Funds.Bill
    companyState : Funds.Bill
    companyBoth : Nat
    shareholder : Taxable.DividendResult
    deriving Repr,ToJson

def companyAndHolder (s : Shareholder) : Except String TwoReturns :=
    if !participation s then .error "Review shareholder distribution year, character, fund reports, taxable income and special items."
    else match ricBill false s.company,ricBill true s.company with
    | some f,some c => match Taxable.dividendReturn (ownerStatement s) with
       | .error m => .error m
       | .ok h => .ok ⟨f,c,f.total+c.total,h⟩
    | _,_ => .error "Establish special company treatment, distribution requirements and allowable deductions for both returns."

theorem paired_filing (x : Shareholder) (v : TwoReturns) :
    companyAndHolder x = .ok v ↔ participation x ∧
      ricBill false x.company=some v.companyFederal ∧ ricBill true x.company=some v.companyState ∧
      v.companyBoth=v.companyFederal.total+v.companyState.total ∧
      Taxable.dividendReturn (ownerStatement x) = .ok v.shareholder := by
    cases v
    unfold companyAndHolder
    split
    · simp_all
    · split
      · split <;> grind
      · grind

def fundOwner (oneExtra : Bool) : Shareholder :=
    ⟨gainsRetained 20000,120000,⟨false,10000,0,7800,1000000,900000⟩,500,
        (Taxable.exampleLot oneExtra).item.holding,true⟩

theorem before_and_after_holding :
     Taxable.preferential (ownerStatement (fundOwner false)).item=0 ∧
     Taxable.preferential (ownerStatement (fundOwner true)).item=7800 := by decide +kernel
end TaxLaw.EntityIncomeLaw
