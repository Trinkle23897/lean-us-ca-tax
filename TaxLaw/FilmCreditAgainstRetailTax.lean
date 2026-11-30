import TaxLaw.ProductionSalesElection
import TaxLaw.SoundstageSeason
import TaxLaw.MultiTaxRefundWindows
import TaxLaw.HiringCreditsOnRetailReturns

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure MovieElection where
  program : Incentives.Program
  work : Incentives.Production
  season : Option StateCreditLaw.Season
  corporate : Bool
  assignedToAffiliates : Nat
  assignedToClaimant : Option Nat
  corporateAffiliateWithDocumentedSubdivisionCAssignment : Bool
  amountPreviouslySoldOrElectedForOtherTaxes : Nat
  incomeCreditYearBegan : Date
  window : StateCreditLaw.ProductionRefundWindow
  productionEnded : Date
  lastReturnPeriodEnded : Date
  declaredRemittancesInWindow : Nat
  operativeDayForSubdivisionN : Date
  deriving Repr, ToJson, FromJson
def productionFace (x : MovieElection) : Option Nat := do
  if let some s := x.season then
    guard (x.program == .third && Incentives.stateEligible x.work)
    let (_,_,amount) ← StateCreditLaw.stageAward s
    return 100 * min amount x.work.certified
  guard (Incentives.productionTest x.program x.work)
  return 100 * (Incentives.filmUnder x.program x.work).earned
def claimantPortion (x : MovieElection) : Option Nat := do
  let total ← productionFace x
  guard ((x.assignedToAffiliates == 0 || x.corporate) &&
    x.assignedToAffiliates+x.amountPreviouslySoldOrElectedForOtherTaxes ≤ total)
  if let some amount := x.assignedToClaimant then
    guard (x.corporate && x.corporateAffiliateWithDocumentedSubdivisionCAssignment && amount ≤ x.assignedToAffiliates)
    return amount
  return total-x.assignedToAffiliates-x.amountPreviouslySoldOrElectedForOtherTaxes
def filmElects (x : MovieElection) :=
  (claimantPortion x).any (· > 0) && (StateCreditLaw.cashWindow x.window).isSome &&
    withinProgram x.window.started x.window.election x.productionEnded &&
    x.lastReturnPeriodEnded.valid && x.lastReturnPeriodEnded.stamp ≤ x.window.lastReturnDue.stamp &&
    x.incomeCreditYearBegan.valid && x.operativeDayForSubdivisionN.valid
inductive FilmUseRoute where
  | initialRefund | laterOffset | excess2021 (cash : Bool) | excessFrom2022
  | excess2024To2026 (cash : Bool) | excessFrom2027
  deriving Repr, ToJson, FromJson, DecidableEq
def oldFilmExcess : FilmUseRoute → Bool
  | .excess2021 _ | .excessFrom2022 => true | _ => false
def recentFilmExcess : FilmUseRoute → Bool
  | .excess2024To2026 _ | .excessFrom2027 => true | _ => false
def filmRefund : FilmUseRoute → Bool
  | .initialRefund | .excess2021 true | .excess2024To2026 true => true | _ => false
structure RelatedFilmClaim where
  route : FilmUseRoute
  creditYear : Nat
  calendarYear : Nat
  thisClaimant : Bool
  thisClaimantsShareOfSameCertificate : Bool
  appliedCents : Nat
  deriving Repr, ToJson, FromJson
structure ProductionTaxPeriod where
  first : Date
  last : Date
  salesAndUseTax : Nat
  excludesLocalDistrictArtXIII35And6051_2_5And6201_2_5 : Nat
  otherTaxIntroducedAfterOperativeDay : Nat
  eligibleCentsAlreadyPaid : Nat
  paid : Option Date
  samePeriodAmountAlreadyUsed : Nat
  refundClock : Option RefundWindow
  deriving Repr, ToJson, FromJson
-- In each restricted year assign ordinary claims to the group limit in
-- filing order. Count each unsuccessfully allocated dollar at most once.
structure RestrictedFilmClaim where
  year : Nat
  nominalDollarsInCents : Nat
  earlierGroupUse : Nat
  reliefUnderSubdivisionM : Bool
  deriving Repr, ToJson, FromJson
structure FilmUseRequest where
  election : MovieElection
  route : FilmUseRoute
  claimDay : Date
  amountRequested : Nat
  period : ProductionTaxPeriod
  previousUsesIncludingAffiliates : List RelatedFilmClaim
  documentedOrdinaryTranches2024To2026 : List RestrictedFilmClaim
  financeMultiyearSufficiency : Bool
  legislationInBudgetActForClaimYear : Bool
  recovery : RetailRecoupment
  deriving Repr, ToJson, FromJson
def eligibleFilmTaxes (p : ProductionTaxPeriod) :=
  p.salesAndUseTax-p.excludesLocalDistrictArtXIII35And6051_2_5And6201_2_5-p.otherTaxIntroducedAfterOperativeDay
def filmRefundTerms : PeriodTerms :=
  ⟨"6902",.next,"5",[2,3,4],["6481","6511","6536"],some "6488",true⟩
def filmClaimTimely (x : FilmUseRequest) :=
  !filmRefund x.route || x.period.refundClock.any fun q =>
    !q.credit && q.periodEndOrAssessmentYear == x.period.last && q.filed == some x.claimDay &&
      q.overpaid == x.period.paid && windowValid filmRefundTerms q && priorExciseClaim filmRefundTerms q q.disability
def filmOlderLimit (x : MovieElection) :=
  x.window.election.stamp ≥ 20200629 && (x.incomeCreditYearBegan.year == 2020 || x.incomeCreditYearBegan.year == 2021) &&
    x.program != .fourth
def reliefForMovieYear (x : FilmUseRequest) :=
  x.financeMultiyearSufficiency && x.legislationInBudgetActForClaimYear
def filmModernLimit (x : FilmUseRequest) :=
  StateCreditLaw.restrictedYear ⟨⟨true,0,0,0,0⟩,x.claimDay.year,
    decide (x.election.window.election.stamp < x.election.operativeDayForSubdivisionN.stamp),reliefForMovieYear x⟩
def filmPeriodFits (x : FilmUseRequest) :=
  let e := x.election
  let p := x.period
  let w := e.window
  let span := fun a b => a ≤ p.first.year && p.last.year ≤ b
  let afterAmendment := decide (w.election.stamp ≥ e.operativeDayForSubdivisionN.stamp)
  match x.route with
  | .initialRefund => w.concurrentRefundClaim && x.claimDay == w.election &&
      p.paid.any (withinProgram (quarterStart (quarterNumber w.started-1)) w.lastReturnDue) &&
      p.eligibleCentsAlreadyPaid ≤ e.declaredRemittancesInWindow
  | .laterOffset => p.first.stamp > e.lastReturnPeriodEnded.stamp &&
      p.last.stamp ≤ (Procedure.months e.lastReturnPeriodEnded 60).stamp
  | .excess2021 _ => filmOlderLimit e && span 2021 2021
  | .excessFrom2022 => filmOlderLimit e && span 2022 2026
  | .excess2024To2026 _ => afterAmendment && span 2024 2026
  | .excessFrom2027 => afterAmendment && span 2027 2031

def filmUsed (x : FilmUseRequest) (check : RelatedFilmClaim → Bool) :=
  ((x.previousUsesIncludingAffiliates.filter check).map (·.appliedCents)).sum
def annualFilmUsed (x : FilmUseRequest) :=
  filmUsed x fun u => u.calendarYear == x.claimDay.year &&
    if x.claimDay.year == 2021 then u.thisClaimant else !oldFilmExcess u.route
def fiveMillionCents : Nat := 500000000
def disallowedFilmTranche (x : FilmUseRequest) (u : RestrictedFilmClaim) : Option Nat := do
  guard (x.election.window.election.year ≤ u.year && u.year ≤ x.claimDay.year &&
    x.election.operativeDayForSubdivisionN.stamp ≤ x.election.window.election.stamp &&
    2024 ≤ u.year && u.year ≤ 2026 && u.earlierGroupUse ≤ fiveMillionCents)
  let relief := if u.year == x.claimDay.year then reliefForMovieYear x else u.reliefUnderSubdivisionM
  return if u.year != 2024 && relief then 0
    else u.nominalDollarsInCents - (fiveMillionCents-u.earlierGroupUse)
def annualFilmRoom (x : FilmUseRequest) (available : Nat) :=
  let oldCap := x.claimDay.year == 2021 && filmOlderLimit x.election
  let modernCap := filmModernLimit x && !oldFilmExcess x.route
  if oldCap || modernCap then min available (fiveMillionCents - annualFilmUsed x) else available
structure FilmRetailBalance where
  face : Nat
  previouslyUsed : Nat
  eligibleNow : Nat
  upperBoundForThisClaim : Nat
  unusedAfter : Nat
  oldExcess : Nat
  newlyRestricted : Nat
  deriving Repr, DecidableEq
def filmCertificateBalances (x : FilmUseRequest) : Option FilmRetailBalance := do
  let e := x.election
  let face ← claimantPortion e
  let p := x.period
  guard (filmElects e && x.claimDay.valid && e.window.election.stamp ≤ x.claimDay.stamp &&
    p.first.valid && p.last.valid && p.first.stamp ≤ p.last.stamp && p.last.stamp ≤ x.claimDay.stamp &&
    p.excludesLocalDistrictArtXIII35And6051_2_5And6201_2_5 + p.otherTaxIntroducedAfterOperativeDay ≤ p.salesAndUseTax &&
    p.eligibleCentsAlreadyPaid ≤ eligibleFilmTaxes p && p.samePeriodAmountAlreadyUsed ≤ eligibleFilmTaxes p &&
    (p.eligibleCentsAlreadyPaid == 0 || paidByDate x.claimDay p.paid) && filmPeriodFits x && filmClaimTimely x)
  let used := filmUsed x (·.thisClaimantsShareOfSameCertificate)
  let priorOld := filmUsed x fun u => u.thisClaimantsShareOfSameCertificate && oldFilmExcess u.route
  let priorRecent := filmUsed x fun u => u.thisClaimantsShareOfSameCertificate && recentFilmExcess u.route
  let others := filmUsed x fun u => u.thisClaimant && !u.thisClaimantsShareOfSameCertificate &&
    u.creditYear == e.incomeCreditYearBegan.year && !oldFilmExcess u.route && !recentFilmExcess u.route
  let regular := if filmOlderLimit e then min face (fiveMillionCents-others) else face
  let old := face-regular
  let recent ← x.documentedOrdinaryTranches2024To2026.mapM (disallowedFilmTranche x)
  let blocked := recent.sum
  guard (x.documentedOrdinaryTranches2024To2026.all (fun u => u.nominalDollarsInCents ≤ regular))
  guard (x.previousUsesIncludingAffiliates.all (fun u => u.calendarYear ≤ x.claimDay.year &&
    (!u.thisClaimantsShareOfSameCertificate || (u.thisClaimant && u.creditYear == e.incomeCreditYearBegan.year))) &&
    used ≤ face && priorOld ≤ old && used-priorOld ≤ regular && priorRecent ≤ blocked && blocked ≤ regular)
  let current := regular-(used-priorOld)
  let tranche := if oldFilmExcess x.route then old-priorOld
    else if recentFilmExcess x.route then min current (blocked-priorRecent) else current
  let eligible := annualFilmRoom x tranche
  let tax := (if filmRefund x.route then p.eligibleCentsAlreadyPaid else eligibleFilmTaxes p)-p.samePeriodAmountAlreadyUsed
  let award := min x.amountRequested (min tax eligible)
  return ⟨face,used,eligible,award,face-used-award,old,blocked⟩
theorem production_sales_year_cap (x : FilmUseRequest) (n : Nat)
    (limited : filmModernLimit x) (standard : oldFilmExcess x.route = false) :
    annualFilmRoom x n ≤ fiveMillionCents - annualFilmUsed x := by
  simp [annualFilmRoom,limited,standard]; omega
def movieRetailRows (src : String) (x : FilmUseRequest) : Plan RegionalEffect :=
  let e := x.election
  let w := e.window
  let claim := filmCertificateBalances x
  let ok := claim.isSome
  let result := claim.getD ⟨0,0,0,0,0,0,0⟩
  let elects := filmElects e
  let qualified := (productionFace e).any (· > 0)
  let affiliate := e.assignedToClaimant.isSome
  let assigned := affiliate && (claimantPortion e).any (· > 0)
  let period := withinProgram w.started w.election e.productionEnded
  let uses := fun r => ok && x.route == r
  let credit := fun use => regionalRow use (if filmRefund x.route then "Refund paid qualified taxes."
        else "Offset qualified taxes imposed.") ++ regionalAmount use result.upperBoundForThisClaim ++
      regionalRow use "Unused share after this application." ++ regionalAmount use result.unusedAfter
  let old := filmOlderLimit e
  let modern := filmModernLimit x
  let room := fiveMillionCents - annualFilmUsed x
  let recovery := retailRecoupmentStep x.recovery
  ⟨src,[
    regionalRow true "Use production-program definitions for this election.",
    retailCriterion qualified,retailCriterion assigned,regionalAmount qualified ((productionFace e).getD 0),
    startsOn period w.started ++ dueOn period e.productionEnded,
    regionalAmount ok (x.period.salesAndUseTax-x.period.otherTaxIntroducedAfterOperativeDay),
    regionalAmount ok (eligibleFilmTaxes x.period),
    regionalRow (elects && !affiliate) "Irrevocable election for own share in lieu of income credit.",
    regionalRow (elects && affiliate) "Irrevocable affiliate election for assigned share against own tax.",
    retailCriterion elects ++ seek (!ok) "Verify election, claimant, reporting periods, refund clock, allocations and prior claims.",
    retailCriterion (qualified && (!affiliate || assigned) && w.certificateAndStatements),
    retailCriterion (period && w.certificateAndStatements),
    regionalAmount elects ((claimantPortion e).getD 0),
    startsOn elects (quarterStart (quarterNumber w.started-1)) ++ dueOn elects w.lastReturnDue ++
      regionalAmount elects e.declaredRemittancesInWindow,
    retailCriterion w.certificateAndStatements,
    dueOn w.couldFirstClaim.valid w.couldFirstClaim,
    regionalAmount (ok && old) (result.face-result.oldExcess),
    regionalAmount (ok && old) result.oldExcess,
    credit (uses .initialRefund),
    regionalRow (uses .initialRefund) "No interest on concurrent refunds or credits.",
    dueOn elects (Procedure.months e.lastReturnPeriodEnded 60) ++ credit (uses .laterOffset),
    regionalAmount old fiveMillionCents,
    retailCriterion (ok && result.oldExcess > 0),
    regionalAmount (old && x.claimDay.year == 2021) room ++ credit (ok && (x.route matches .excess2021 _)),
    credit (uses .excessFrom2022),
    retailCriterion modern,regionalAmount modern room,
    regionalAmount ok result.newlyRestricted,credit (ok && (x.route matches .excess2024To2026 _)),
    credit (uses .excessFrom2027),
    regionalRow modern "Aggregate taxpayer and assigned affiliates under calendar limit." ++
      regionalAmount modern (annualFilmUsed x),
    regionalRow true "§6961 governs erroneous amounts." ++ recovery,
    regionalRow elects "CDTFA must furnish FTB an agreed annual list of electing owners and assignees and amounts claimed.",
    regionalRow true "CDTFA may prescribe administrative rules and regulations.",
    regionalRow (elects && w.election.stamp < 20200629) "Exempt from 2020 chapter 8 amendments.",
    regionalRow (elects && w.election.stamp ≥ 20200629) "Apply 2022 chapter 3 amendments.",
    regionalRow (x.claimDay.year == 2025 && reliefForMovieYear x) "2025 restrictions released.",
    regionalRow (x.claimDay.year == 2026 && reliefForMovieYear x) "2026 restrictions released.",
    regionalRow (elects && w.election.stamp < e.operativeDayForSubdivisionN.stamp)
      "Election predates operative day specified in (n). Exempt from that amendment."]⟩
def studioGroupOffset : FilmUseRequest :=
  let work : Incentives.Production := ⟨.feature,40000000,0,0,0,0,8000,7000,false,8000000,true⟩
  let e : MovieElection := ⟨.third,work,none,true,0,none,false,0,⟨2024,1,1⟩,
    ⟨⟨2023,12,1⟩,⟨2025,1,31⟩,⟨2025,3,15⟩,⟨2025,1,31⟩,true,false⟩,
    ⟨2024,7,1⟩,⟨2024,12,31⟩,50000000,⟨2009,2,20⟩⟩
  ⟨e,.laterOffset,⟨2025,4,30⟩,20000000,⟨⟨2025,1,1⟩,⟨2025,3,31⟩,34000000,14000000,0,0,none,0,none⟩,
    [⟨.laterOffset,2024,2025,false,false,490000000⟩],[],true,false,{certifiedRefund with madeOrAllowed := 0}⟩
def extendedStudioOffset : FilmUseRequest :=
  let base := studioGroupOffset
  {base with
    route := .excessFrom2027, claimDay := ⟨2031,4,30⟩,
    period := {base.period with first := ⟨2031,1,1⟩, last := ⟨2031,3,31⟩},
    previousUsesIncludingAffiliates := ⟨.laterOffset,2024,2025,true,true,10000000⟩::base.previousUsesIncludingAffiliates,
    documentedOrdinaryTranches2024To2026 := [⟨2025,20000000,490000000,false⟩]}
theorem film_claimant_includes_affiliates :
    (filmCertificateBalances studioGroupOffset).map (·.upperBoundForThisClaim) = some 10000000 ∧
    (filmCertificateBalances {studioGroupOffset with legislationInBudgetActForClaimYear := true}).map
      (·.upperBoundForThisClaim) = some 20000000 ∧
    (filmCertificateBalances extendedStudioOffset).map (·.upperBoundForThisClaim) = some 10000000 ∧
    (filmCertificateBalances {extendedStudioOffset with route := .laterOffset}).isNone := by decide +kernel
end TaxLaw.StateProcedureLaw
