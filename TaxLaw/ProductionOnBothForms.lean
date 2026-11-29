import TaxLaw.RefundableProductionYear
namespace TaxLaw.StateCreditLaw
open Lean
open Incentives (Route Show Filed)

/-- One direct Program 4.0 certificate issued in 2025; distinct tax
    periods govern any subsequent taxable recovery. Scope is a single
    standard-deduction wage return, zero net production income and no
    same-year taxable recovery, other credits, arrears or group claims. -/
structure ScreenOwner where
   wages : Nat
   certificate : ScreenGrant
   election : Route
   paidQualifiedSales : Nat
   offsetQualifiedSales : Nat
   incomeRecoveryAndElectionVerified : Bool
   deriving Repr,ToJson,FromJson

structure ProductionForms where
   election : Filed
   owner : Personal.Output
   stateSalesAfterCashAndOffsets : Nat
   deriving Repr,ToJson

def isolatedOwner (x : ScreenOwner) :=
   x.incomeRecoveryAndElectionVerified && x.wages≥60000 && x.wages≤300000 &&
   screenGrant .fourth x.certificate==some x.certificate.charges.certified &&
   x.certificate.charges.certified≤5000000

def electionAmount (x : ScreenOwner) (pre : Personal.Output) : Show :=
  ⟨x.certificate.charges,x.election,pre.california.creditsUsed.left.toNat,0,0,
     x.paidQualifiedSales,x.offsetQualifiedSales,0,true⟩

def productionInput (x : ScreenOwner) (b : Filed) : Personal.Input :=
  let p := wagesB x.wages b.incomeUsed
  let state := p.base.california
  let claims := {state.claims with otherRefundable:=(b.periodicRefundCents+50)/100}
  {p with base:={p.base with california:={state with claims:=claims}}}

def balancedElection (x : ScreenOwner) (b : Filed) (p : Personal.Output) :=
  b.salesCash≤x.paidQualifiedSales && b.salesUsed≤x.offsetQualifiedSales &&
  p.california.creditsUsed.belowTMT==b.incomeUsed &&
  p.california.otherRefundable==(b.periodicRefundCents+50)/100

def filmOwner (x : ScreenOwner) : Except String ProductionForms := do
  if !isolatedOwner x then
     throw "Check 2025 certificate, costs, timing, wage-only return, recovery year and election."
  let before ← Personal.calculate (wagesB x.wages 0)
  let b ← Incentives.filing (electionAmount x before)
  let p ← Personal.calculate (productionInput x b)
  if !balancedElection x b p then throw "Review election limits and tax already offset."
  return ⟨b,p,x.paidQualifiedSales+x.offsetQualifiedSales-b.salesCash-b.salesUsed⟩

def screenOwner (dest : Route) : ScreenOwner :=
  let costs : Incentives.Production := ⟨.feature,1200000,0,0,0,0,7500,8500,true,420000,true⟩
  let category := {producer 0 with kind:=.feature,budgetPerFeatureOrEpisode:=1800000}
  let schedule := {locationExample 175 with budgetWithQualifiedExpenditures:=1200000,daysHereBP:=7500,costsHereBP:=8500}
  ⟨180000,⟨costs,category,schedule,0⟩,dest,55000,73000,true⟩
end TaxLaw.StateCreditLaw
