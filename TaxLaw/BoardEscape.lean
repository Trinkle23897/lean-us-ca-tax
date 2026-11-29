import TaxLaw.MissingStatement
namespace TaxLaw.BoardRoll
open SourceReading Procedure Merchants Lean
inductive ErrorBasis where
 | boardNonValue | boardOpinionOrOther | reporting | deliberateReport | conceal863
 deriving DecidableEq,Repr,ToJson,FromJson
def penaltyPct : ErrorBasis → Nat
 | .reporting => 10 | .deliberateReport | .conceal863 => 25 | _ => 0
def outerYears (reason : ErrorBasis) := if reason == .conceal863 then 6 else 4
structure Audit where
 reason : ErrorBasis
 escapedDollars : Nat
 monthsOrFractions : Nat
 excessiveEligibleDollars : Nat
 boardClericalExcess : Bool
 periodsOnExcess : Nat
 reportingAbatementCents : Nat
 noCompetingPenaltyAndDatesVerified : Bool
 protectedPurchaserOrEncumbrance : Bool
 deriving Repr,ToJson,FromJson
def grossPenalty (a : Audit) := a.escapedDollars * penaltyPct a.reason
-- Amounts of assessment in cents × 4. A 0.75% monthly amount
-- per dollar is three such units. Net before rounding.
def debit (a : Audit) :=
 400*a.escapedDollars + 4*(grossPenalty a - a.reportingAbatementCents) +
 if a.reason == .boardNonValue then 0 else 3*a.monthsOrFractions*a.escapedDollars
def credit (a : Audit) :=
 400*a.excessiveEligibleDollars + if a.boardClericalExcess then
   3*a.periodsOnExcess*a.excessiveEligibleDollars else 0
theorem excess_first (a : Audit) : (debit a-credit a)+credit a =
 (credit a-debit a)+debit a := by omega
theorem no_nonvalue_addition (a : Audit) (h : a.reason = .boardNonValue) :
 debit a = 400*a.escapedDollars := by simp [debit,grossPenalty,penaltyPct,h]
structure Correction where
 yearsFromJuly1 : Nat
 penaltyCents : Nat
 increaseCents : Nat
 netCreditCents : Nat
 protectedAgainstEscapeLien : Bool
 deriving Repr,ToJson,DecidableEq
def audit (x : Audit) : Except String Correction :=
 if x.noCompetingPenaltyAndDatesVerified && x.escapedDollars>0 &&
  x.reportingAbatementCents ≤ grossPenalty x &&
  (x.reportingAbatementCents==0 || x.reason==.reporting) then
  .ok ⟨outerYears x.reason,grossPenalty x-x.reportingAbatementCents,
    (debit x-credit x+2)/4,(credit x-debit x+2)/4,x.protectedPurchaserOrEncumbrance⟩
 else .error "核对漏评时效、单项处罚、获准减免、审计期和月数"
def escape (err : ErrorBasis) : Audit := ⟨err,120000,12,140000,true,10,0,true,true⟩
def extendWindow (untilDate consented endDay : Date) (written : Bool) :=
 if written && consented.valid && endDay.valid && consented.stamp<untilDate.stamp &&
 untilDate.stamp<endDay.stamp then endDay else untilDate
def escapedLien : Article "CA:861" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (boardEscape,previousLienValue) := q
    if boardEscape then some previousLienValue else none)⟩
def underreported : Article "CA:862" :=
  ⟨direct (fun x : Audit => x.reason == .reporting || x.reason == .deliberateReport) audit⟩
def willfulConcealment : Article "CA:863" :=
  ⟨direct (fun x : Audit => x.reason == .conceal863) grossPenalty⟩
def netAudit : Article "CA:864" :=
  ⟨onFacts audit⟩
def misallocation : Article "CA:865" :=
  ⟨onFacts (fun q : Bool × Nat × Nat × Nat =>
    let (unitAcrossRates,under,over,discoveryYear) := q
    if unitAcrossRates && under>0 && under==over then some (discoveryYear,discoveryYear+1) else none)⟩
def period : Article "CA:866" :=
  ⟨onFacts (fun q : Nat × ErrorBasis =>
    let (escapeYear,cause) := q
    California.Date.mk (escapeYear+outerYears cause) 7 1)⟩
def protection : Article "CA:867" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Bool =>
    let (real,priorValueBuyer,priorValueEncumbrance,recordedCertificate,ownerRealInCounty,released) := q
    let protectedBuyer := real && (priorValueBuyer || priorValueEncumbrance)
    (protectedBuyer,protectedBuyer && recordedCertificate && ownerRealInCounty && !released))⟩
def consent : Article "CA:868" :=
  ⟨onFacts (fun q : Date × Date × Date × Bool =>
    let (last,agreedOn,endDate,written) := q
    extendWindow last agreedOn endDate written)⟩
end TaxLaw.BoardRoll
