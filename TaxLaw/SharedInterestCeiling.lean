import TaxLaw.AcquisitionDebtAndRetests
namespace TaxLaw.CompanyGroupLaw
open Lean
structure AcquisitionInterest where
   thisDebt : TestYear
   liableAsIssuerGuarantorEndorserIndemnitorOrByAssumption : Bool
   interestOnThisDebt : Nat
   otherClassifiedInterest : Nat
   otherReducingInterest : Nat
   unclassifiedInterestOnThisWouldMeetA2 : Bool
   deriving Repr,ToJson,FromJson

def classifiedInterest (x : AcquisitionInterest) (on : Bool) :=
   x.otherClassifiedInterest + if on && x.liableAsIssuerGuarantorEndorserIndemnitorOrByAssumption
      then x.interestOnThisDebt else 0

def reducingInterest (x : AcquisitionInterest) (on : Bool) :=
   x.otherReducingInterest + if !on && x.unclassifiedInterestOnThisWouldMeetA2 then
     x.interestOnThisDebt else 0

def groupInterest (x : AcquisitionInterest) (on : Bool) :=
    let book : Overhead.AcquisitionDebt :=
       ⟨false,false,false,false,true,0,0,0,0,classifiedInterest x on,reducingInterest x on⟩
    Overhead.excessInterest book

def ceiling (s : Bool) (x : AcquisitionInterest) : Option (Nat × DebtState) :=
    (testAtClose s x.thisDebt).map fun k => (groupInterest x k.1,k.2)

theorem one_limit_on_interest (s : Bool) (x : AcquisitionInterest) (v : Nat × DebtState) :
    ceiling s x=some v ↔ ∃ current, testAtClose s x.thisDebt=some (current,v.2) ∧
     v.1=min (classifiedInterest x current)
       (classifiedInterest x current+reducingInterest x current-5000000) := by
   have amount (k : Bool) : groupInterest x k=min (classifiedInterest x k)
      (classifiedInterest x k+reducingInterest x k-5000000) := by
       simp [groupInterest,Overhead.excessInterest,Overhead.remains];omega
   rcases v with ⟨n,m⟩
   cases h : testAtClose s x.thisDebt with
   | none => simp [ceiling,h]
   | some k =>
     rcases k with ⟨i,j⟩
     cases i <;> simp [ceiling,h,amount,eq_comm,and_comm]

/-- Lending-business adjustment for one corporation. Interest is
    in debt-denominator units, preserving the statutory ratio;
    aggregate each period's reductions separately for earnings. -/
structure FinanceBalance where
    bankOrPrincipallyLoansOrPurchasedDiscountedReceivables : Bool
    lendingReceivables : Nat
    assets : Nat
    debt : Nat
    interest : Nat
    deriving Repr,ToJson,FromJson

def lenderAssets (b : FinanceBalance) : Option (Nat × Nat × Nat × Nat) :=
   if !b.bankOrPrincipallyLoansOrPurchasedDiscountedReceivables || b.debt=0 ||
       b.lendingReceivables>b.assets || b.lendingReceivables>b.debt then none
   else some (b.assets-b.lendingReceivables,b.debt-b.lendingReceivables,
              b.interest*b.lendingReceivables,b.debt)

theorem excluded_loans_preserve_equity (b : FinanceBalance) (v : Nat × Nat × Nat × Nat) :
   lenderAssets b=some v ↔ b.bankOrPrincipallyLoansOrPurchasedDiscountedReceivables ∧
     v.1+b.lendingReceivables=b.assets ∧ v.2.1+b.lendingReceivables=b.debt ∧
     (v.1:Int)-v.2.1=(b.assets:Int)-b.debt ∧
     v.2.2.1=b.interest*b.lendingReceivables ∧ v.2.2.2=b.debt ∧ v.2.2.2>0 := by
    rcases v with ⟨a,k,m,n⟩
    simp [lenderAssets];grind

def nearRelease (p : DebtState) : AcquisitionInterest :=
   ⟨closeOn p false,true,1850000,600000,4000000,true⟩
end TaxLaw.CompanyGroupLaw
