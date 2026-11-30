import TaxLaw.FundAnnualCharge

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

structure QefExclusion where
  ordinary : Nat
  capital : Nat
  effectiveRateBP : Nat
  usSource : Bool
  effectivelyConnected : Bool
  noTreatyReduction : Bool
  proven : Bool
  deriving Repr, ToJson, FromJson

def highExclusion (i : QefExclusion) := i.proven && i.effectiveRateBP > 1890
def connectedExclusion (i : QefExclusion) :=
  i.proven && i.usSource && i.effectivelyConnected && i.noTreatyReduction

structure QefParticipation where
  election : Markets.ElectionQ
  usOwner : Bool
  indirect : Bool := false
  fundStart : Date
  fundEnd : Date
  -- Each run gives the number of days and the allocable fraction
  -- of the pro rata distribution, in basis points.
  ownershipRuns : List (Nat × Nat)
  fundEarnings312 : Nat
  netCapital : Nat
  cfcUsShareholder : Bool := false
  domesticCompanyFormer902 : Bool := false
  exclusions : List QefExclusion := []
  openingBasisUS : Nat
  openingBasisCA : Nat
  provenPreviouslyIncluded : Nat
  treatedLoanFromIncluded : Nat := 0
  accountingPeriodAndNoDuplicatesVerified : Bool
  deriving Repr, ToJson, FromJson

def qefActual (e : Markets.ElectionQ) := e.pficThisYear && Markets.electedQ e

def validElectionRows (q : Markets.ElectionQ) : TradeRows :=
  [[traceIf (qefActual q) "Treat as QEF for this taxpayer"],
   [traceIf (q.byExtendedDueDateOrLateRelief || q.continuingElection) "Election made for company"],
   [traceIf q.companyInformation "Company meets regulations"],
   [traceIf q.companyInformation "Statement supports ordinary and capital allocation"],
   [checkIf (!q.companyInformation) "Establish compliance with information and access requirements"],
   [traceIf (q.continuingElection && !q.validRevocation) "Continue election",
    traceIf q.validRevocation "Consent to revoke"],
   [traceIf q.byExtendedDueDateOrLateRelief "By extended due date or authorized reasonable-belief relief"]]

def qefShare (x : QefParticipation) :=
  ((x.ownershipRuns.map (fun p => p.1*p.2)).sum,10000*(civilDay x.fundEnd+1-civilDay x.fundStart))

def excludedQef (x : QefParticipation) :=
  x.exclusions.filter (fun i => x.cfcUsShareholder && (highExclusion i || connectedExclusion i))

def calculateQefEarnings (x : QefParticipation) : Option Markets.EarningsQ := do
  let (share,total) := qefShare x
  guard (qefActual x.election && x.usOwner && x.accountingPeriodAndNoDuplicatesVerified &&
    x.fundStart.valid && x.fundEnd.valid2025 && x.fundStart.stamp ≤ x.fundEnd.stamp &&
    (x.ownershipRuns.map Prod.fst).sum*10000 == total && share > 0 &&
    x.ownershipRuns.all (fun p => p.1 > 0 && p.2 ≤ 10000))
  let ordinary := x.fundEarnings312-x.netCapital
  let capital := min x.fundEarnings312 x.netCapital
  let omitItems := excludedQef x
  let o := (omitItems.map (·.ordinary)).sum
  let c := (omitItems.map (·.capital)).sum
  guard (o ≤ ordinary && c ≤ capital)
  let ep := Markets.scaled (x.fundEarnings312-o-c) share total
  let cg := Markets.scaled (capital-c) share total
  let pt := if x.cfcUsShareholder then 0 else x.provenPreviouslyIncluded
  let loan := if x.cfcUsShareholder then 0 else x.treatedLoanFromIncluded
  guard (pt+loan ≤ x.openingBasisUS+ep)
  return ⟨x.openingBasisUS,x.openingBasisCA,ep,cg,pt,loan⟩

def qefInclusionRows (x : QefParticipation) : TradeRows :=
  let a := calculateQefEarnings x
  let ok := a.isSome
  let p := a.getD ⟨0,0,0,0,0,0⟩
  let n := Markets.netQ p
  let fraction := qefShare x
  let items := excludedQef x
  let connected := ok && items.any connectedExclusion
  let cfc := ok && x.cfcUsShareholder
  [[impactIf ok n,checkIf (qefActual x.election && !ok) "Verify period, earnings, PTEP and daily ownership"],
   [valueIf ok n.ordinary],[valueIf ok n.capital.long],[dateIf ok x.fundEnd],
   [ratioIf ok fraction.1 fraction.2],
   [valueIf (ok && !cfc) (Markets.ptQ p),traceIf cfc "Apply §959 as §951(a)(1)(A) inclusion"],
   [valueIf ok (Markets.closingQ p)],[valueIf ok p.attributableEP],[valueIf ok (Markets.ptQ p)],
   [traceIf (ok && x.indirect) "Adjust conduit property basis too"],
   [valueIf ok x.fundEarnings312],[valueIf ok (x.fundEarnings312-x.netCapital : Nat)],
   [valueIf ok (min x.fundEarnings312 x.netCapital)],
   [traceIf ok "Omit §312(n)(4) through (6) except prior-distribution adjustment"],
   [traceIf ok "Apply §960 coordination"],[valueIf ok p.attributableEP],[valueIf ok (Markets.ptQ p)],
   [traceIf (ok && x.domesticCompanyFormer902) "Treat domestic corporation as US shareholder of CFC for §960"],
   [valueIf cfc ((items.map (fun i => (i.ordinary+i.capital : Nat))).sum)],
   [traceIf cfc "CFC and US shareholder"],[countIf cfc items.length],
   [ratioIf (ok && items.any highExclusion) 1890 10000],
   [traceIf connected "Fully taxed US ECI"],[traceIf connected "US source"],
   [traceIf connected "Connected to US trade or business"],[traceIf connected "No treaty reduction"],
   [checkIf (!x.accountingPeriodAndNoDuplicatesVerified) "Eliminate duplicate inclusions"]]

structure QefAccumulation where
  year : Nat
  earnings : Nat
  unpaid : Nat
  periods : List Reciprocal.Span
  deriving Repr, ToJson, FromJson

structure QefExtensions where
  income1293 : Nat
  exemptActual : Nat
  exemptLoanOrGuarantee : Nat
  disposedIncomeExcludingDistributed : Nat
  electionByExtendedDueDate : Bool
  included951 : Bool
  chapterOne : Nat
  withoutUndistributed : Nat
  newestFirst : List QefAccumulation
  stockTransferredOrPledged : Bool
  regulatoryNonrecognitionSuccessor : Bool
  ceased : Bool
  jeopardy : Bool
  unextendedDue : Date
  accountsAndPeriodsVerified : Bool
  deriving Repr, ToJson, FromJson

def paidOutQ (x : QefExtensions) := x.exemptActual+x.exemptLoanOrGuarantee
def undistributedQ (x : QefExtensions) :=
  x.income1293-paidOutQ x-x.disposedIncomeExcludingDistributed

def transferTerminates (x : QefExtensions) :=
  x.stockTransferredOrPledged && !x.regulatoryNonrecognitionSuccessor

def amountDeferredQ (x : QefExtensions) :=
  let elect := x.electionByExtendedDueDate && undistributedQ x>0 && !x.ceased &&
    !x.jeopardy && !transferTerminates x
  Markets.deferQ ⟨elect,x.included951,x.chapterOne,x.withoutUndistributed⟩

structure QRelease where
  year : Nat
  distributed : Nat
  taxDue : Nat
  interestCents : Nat
  earningsLeft : Nat
  unpaid : Nat
  deriving Repr, DecidableEq, ToJson

def oneRelease (allDue : Bool) (total : Nat) (b : QefAccumulation) : QRelease :=
  let paid := if allDue then b.earnings else min b.earnings total
  let tax := min b.unpaid (Markets.scaled b.unpaid paid b.earnings)
  ⟨b.year,paid,tax,Reciprocal.interestCents (100*tax) b.periods,b.earnings-paid,b.unpaid-tax⟩

def lifoReleases (allDue : Bool) (total : Nat) : List QefAccumulation → List QRelease
  | [] => []
  | a::rest => oneRelease allDue total a :: lifoReleases allDue (total-a.earnings) rest

def releaseTaxes (x : QefExtensions) : Option (List QRelease) := do
  guard (x.accountsAndPeriodsVerified && x.unextendedDue.valid && x.unextendedDue.year == 2026 &&
    x.disposedIncomeExcludingDistributed ≤ x.income1293-paidOutQ x &&
    x.newestFirst.all (fun a => a.year < 2025 && a.earnings > 0) &&
    x.newestFirst.Pairwise (fun a b => b.year < a.year))
  return lifoReleases (transferTerminates x || x.ceased || x.jeopardy)
    (paidOutQ x-x.income1293) x.newestFirst

def extensionRows (x : QefExtensions) : TradeRows :=
  let bill := releaseTaxes x
  let ok := bill.isSome
  let years := bill.getD []
  let release := (years.map (·.taxDue)).sum
  let termination := transferTerminates x || x.ceased
  [[valueIf ok (amountDeferredQ x),checkIf (!ok) "Verify all earnings tranches and interest through due date"],
   [traceIf x.included951 "Ineligible for extension"],[valueIf ok (undistributedQ x)],
   [valueIf ok (x.chapterOne-x.withoutUndistributed : Nat)],
   [valueIf ok x.chapterOne],[valueIf ok x.withoutUndistributed],
   [valueIf ok (x.income1293-paidOutQ x : Nat)],[valueIf ok x.income1293],[valueIf ok (paidOutQ x)],
   [dateIf (ok && release>0 && !x.jeopardy) x.unextendedDue],
   valueIf ok release :: years.map (fun y => valueIf ok y.distributed),
   [traceIf termination "End outstanding extensions"],[traceIf (transferTerminates x) "Stock disposed of"],
   [traceIf x.ceased "No longer QEF"],
   [valueIf (ok && termination) release,
    traceIf (x.stockTransferredOrPledged && x.regulatoryNonrecognitionSuccessor) "Transferee succeeds"],
   [traceIf x.jeopardy "Immediate assessment and demand"],
   [traceIf x.electionByExtendedDueDate "Election timely"],[traceIf (amountDeferredQ x>0) "§6165 bond authority"],
   [valueIf ok x.exemptLoanOrGuarantee],[ratioIf ok (years.map (·.interestCents)).sum 100]]

def annualShareExample : QefParticipation :=
  {election := ⟨true,true,false,false,true⟩,usOwner := true,
   fundStart := ⟨2025,1,1⟩,fundEnd := ⟨2025,12,31⟩,ownershipRuns := [(180,400),(185,800)],
   fundEarnings312 := 365000,netCapital := 91250,openingBasisUS := 100000,openingBasisCA := 100000,
   provenPreviouslyIncluded := 0,accountingPeriodAndNoDuplicatesVerified := true}

def extensionExample (distribution : Nat) : QefExtensions :=
  ⟨2000,distribution,0,0,true,false,22000,21500,
   [⟨2024,20000,5000,Markets.charge2024⟩],false,false,false,false,⟨2026,4,15⟩,true⟩

theorem daily_share_and_top_rate :
    (calculateQefEarnings annualShareExample).map (fun b => (b.attributableEP,b.attributableNetCapital)) =
      some (22000,5500) ∧
    highExclusion ⟨12,4,1890,false,false,false,true⟩ = false ∧
    highExclusion ⟨12,4,1891,false,false,false,true⟩ = true :=
  by decide +kernel

theorem distributed_fund_releases_latest_first :
    ((releaseTaxes (extensionExample 14200)).map (fun r => (r.map (·.taxDue)).sum)) = some 3050 ∧
    (lifoReleases false 12000 [⟨2024,10000,2500,[]⟩,⟨2023,8000,1600,[]⟩]).map (·.unpaid) =
      [0,1200] := by decide +kernel

theorem lifo_release_never_overpays (b : QefAccumulation) (allDue : Bool) (n : Nat) :
    (oneRelease allDue n b).taxDue+(oneRelease allDue n b).unpaid = b.unpaid := by
  simp only [oneRelease]
  omega

inductive ElectingFundRead where
  | earnings (facts : QefParticipation)
  | payment (facts : QefExtensions)
  | election (facts : Markets.ElectionQ)
  deriving Repr, ToJson, FromJson

def qefObligationsPlan : ElectingFundRead → Plan TradeEffect
  | .earnings x => ⟨"US:1293",qefInclusionRows x⟩
  | .payment x => ⟨"US:1294",extensionRows x⟩
  | .election x => ⟨"US:1295",validElectionRows x⟩

abbrev qefObligationsRule := readPlan qefObligationsPlan
theorem qefObligations_cases (k : String) (x : ElectingFundRead) (v : Judgments TradeEffect) :
    resolve (qefObligationsRule k) x = some v ↔ permits (qefObligationsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
