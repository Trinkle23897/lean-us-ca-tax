import TaxLaw.TransportRevenues
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
open TraderRights
/-- Each branch assumes the stated source and relevant appropriation.
    Statutory shares precede city- or county-specific eligibility. -/
structure TransportShares where
  congestion : Nat
  transit99315 : Nat
  transit99314 : Nat
  transit99313 : Nat
  capital : Nat
  county : Nat
  city : Nat
  deriving Repr, DecidableEq, ToJson

def TransportShares.total (x : TransportShares) :=
  x.congestion+x.transit99315+x.transit99314+x.transit99313+x.capital+x.county+x.city

/-- Thousandths of dollars. No recognition of a fractional cent
    payment. For 2003-08 the statutory first tranche must be funded. -/
def earlyShares (accelerated : Bool) (total first : Nat) : TransportShares :=
  let b := total-first
  if accelerated then ⟨1000*first,100*b,50*b,50*b,800*b,0,0⟩
  else ⟨1000*first,100*b,50*b,50*b,400*b,200*b,200*b⟩

def laterShares (year b : Nat) : TransportShares :=
  if transportAll year then ⟨0,200*b,0,0,400*b,200*b,200*b⟩
  else ⟨0,50*b,75*b,75*b,400*b,200*b,200*b⟩

theorem money_in_all_six_programs (y funds first : Nat) (early : Bool) (covered : first≤funds) :
   (earlyShares early funds first).total=1000*funds ∧
   (laterShares y funds).total=1000*funds := by
  constructor
  · unfold earlyShares; split <;> simp [TransportShares.total] <;> omega
  · unfold laterShares; split <;> simp [TransportShares.total] <;> omega

inductive Infrastructure where
 | quarter (date : Date) (investmentFundDollars : Nat)
 | missingAllocation (suspendedXIXB noLocalAllocationAsResult : Bool)
 | budgeting (fiscalYear : Nat) (financeOrder : Bool) (revolvingCash : Nat)
 | succession (dollarsAssets dollarsLiabilities : Nat)
 | appropriated (totalAllocatedInterestDollars : Nat)
 | generalTransfer (originFiscalYear : Nat)
 deriving Repr, ToJson, FromJson

inductive FundInstructions where
 | outside
 | grossSharesThousandthsOfDollar (parts : TransportShares)
 | noLocalMaintenanceRequirementHere
 | excludeAccrualsForBudget (optional2011Data : Bool) (deemCash : Nat)
 | stateHighwaySuccessor (byDate : Date) (assets liabilities : Nat)
 | deferredPrincipalDollars (retained city county publicTransit proportionalInterest congestionRelief : Nat)
 | appropriateContinuouslyPerMarch2002
 deriving Repr, ToJson, DecidableEq

def deferredFunds (funds unit interest : Nat) :=
 FundInstructions.deferredPrincipalDollars (2*unit) unit unit unit interest (funds-5*unit-interest)

theorem no_unassigned_appropriation (f u i : Nat) (h : 5*u+i≤f)
    (a b c d e t : Nat) (result : deferredFunds f u i = .deferredPrincipalDollars a b c d e t) :
    a+b+c+d+e+t=f := by simp [deferredFunds] at result; omega

def investmentRule (k : String) : ProcedureRule Infrastructure FundInstructions
 | .quarter day amount => do
   guard (day.valid)
   let year := if day.month≥7 then day.year else day.year-1
   if k="7104" then
     let active := year≥2003 && year<2008
     let first := if day.stamp≥20080401 then 93400000 else 169500000
     guard (!active || first≤amount)
     return .onlyWhen active .outside
       (.grossSharesThousandthsOfDollar (earlyShares (year≥2006) amount first))
   guard (k=="7104.2")
   return .onlyWhen (year≥2008) .outside (.grossSharesThousandthsOfDollar (laterShares year amount))
 | .missingAllocation suspended missing => do
   guard (k=="7104.1")
   return .onlyWhen (suspended && missing) .outside .noLocalMaintenanceRequirementHere
 | .budgeting year order cash => do
   guard (k=="7104.3")
   return .onlyWhen (order && (year≥2013 || year==2011)) .outside
     (.excludeAccrualsForBudget (year==2011) cash)
 | .succession asset debt => do
   guard (k=="7104.4" || k=="7105.1")
   let last : Date := if k="7104.4" then ⟨2016,6,30⟩ else ⟨2020,1,1⟩
   return .onlyWhen true .outside (.stateHighwaySuccessor last asset debt)
 | .appropriated interest => do
   guard (k=="7105" || k=="7106")
   let (funds,unit) := if k="7105" then (495000000,96000000) else (720000000+200000000,116000000)
   guard (5*unit+interest≤funds)
   return .onlyWhen true .outside (deferredFunds funds unit interest)
 | .generalTransfer year => do
   guard (k=="7107")
   return .onlyWhen (2005≤year && year≤2007) .outside .appropriateContinuouslyPerMarch2002

theorem last_quarter_and_restored_local_shares :
  resolve (investmentRule "7104") (.quarter ⟨2008,6,30⟩ 93401000) =
    some (.grossSharesThousandthsOfDollar ⟨93400000000,100000,50000,50000,800000,0,0⟩) ∧
  resolve (investmentRule "7104.2") (.quarter ⟨2008,7,1⟩ 1000) =
    some (.grossSharesThousandthsOfDollar ⟨0,50000,75000,75000,400000,200000,200000⟩) :=
    by decide +kernel

theorem infrastructure_use (k : String) (x : Infrastructure) (v : FundInstructions) :
    resolve (investmentRule k) x=some v ↔ permits (investmentRule k) x v :=
  prescribed_effect (investmentRule k) x v
end TaxLaw.ReturnsAndCollectionLaw
