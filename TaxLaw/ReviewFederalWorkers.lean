import TaxLaw.ReviewFederalBasics
import TaxLaw.ReviewFederalOrdering
import TaxLaw.LitigationCostCeilings
import TaxLaw.SmallCourt
import TaxLaw.CollectionClock

namespace TaxLaw.ReviewFederal
open Lean ReviewEvidence CodeConstructionLaw
open California (Date)

open BusinessCreditsLaw (FeeLitigation LegalService feeCeilings feesFromLastOffer)
open California.Statute (plusDays)

/-- Values at the statutory testing dates. Amounts in this type are dollars. -/
inductive Applicant where
  | person (assets liabilities : Nat)
  | estateAtDeath (assets liabilities : Nat)
  | trustAtEndOfLastYearInDispute (assets liabilities : Nat)
  | jointCosts (combinedAssets combinedLiabilities : Nat)
  | separateCosts (ownAttributableAssets ownAttributableLiabilities : Nat)
  | businessIncludingProprietorDisputingBusinessTax (assets liabilities employees : Nat)
  | exemptCharityOrSpecifiedCooperative (employees : Nat)
  deriving Repr, ToJson, FromJson

def withinSize : Applicant → Bool
  | .person a l | .estateAtDeath a l | .trustAtEndOfLastYearInDispute a l | .separateCosts a l =>
    a ≤ l + 2000000
  | .jointCosts a l => a ≤ l + 4000000
  | .businessIncludingProprietorDisputingBusinessTax a l n => a ≤ l + 7000000 && n ≤ 500
  | .exemptCharityOrSpecifiedCooperative n => n ≤ 500

def wealthLimits : Rule := follow "Assets, liabilities and head count at the applicable testing date"
  (fun x => [test "Net worth and employee tests under 26 CFR 301.7430-5(g)" (withinSize x)])
  (.jointCosts 4200000 200000)

theorem personal_joint_and_exempt_limits :
    withinSize (.jointCosts 4200000 200000) ∧
    withinSize (.separateCosts 4200000 200000) = false ∧
    withinSize (.exemptCharityOrSpecifiedCooperative 501) = false ∧
    withinSize (.businessIncludingProprietorDisputingBusinessTax 7100000 100000 500) :=
  by decide +kernel

structure ServiceRate where
  service : LegalService
  year : Nat
  hours : Nat
  marketHourlyCents : Nat
  reasonableIncurredCents : Nat
  highestUSExpertRateCents : Nat
  courtAllowsSpecialAttorneyRateCents : Option Nat
  necessaryStudyFinding : Bool
  nominalOrFreeAttorneyPaidToAdvocate : Bool
  deriving Repr, ToJson, FromJson

def attorneyRate (year : Nat) :=
  if year == 2025 then some (TraderRights.standardRate .irs)
  else if year == 2026 then some 26000 else none

def marketCeiling (x : ServiceRate) : Option Nat := do
  let atMarket := x.hours * x.marketHourlyCents
  match x.service with
  | .clerk => return x.reasonableIncurredCents
  | .study => return if x.necessaryStudyFinding then min atMarket x.reasonableIncurredCents else 0
  | .expert => return min (min atMarket x.reasonableIncurredCents) (x.hours*x.highestUSExpertRateCents)
  | .counsel =>
    let base ← attorneyRate x.year
    let rate := max base (x.courtAllowsSpecialAttorneyRateCents.getD 0)
    let capped := min atMarket (x.hours*rate)
    return if x.nominalOrFreeAttorneyPaidToAdvocate then capped else min capped x.reasonableIncurredCents

def rateExample : ServiceRate := ⟨.counsel,2025,4,32000,120000,0,none,false,false⟩

def courtServiceCharge : Rule := follow "Market rate, service, incurred cost and special findings"
  (fun x => withFact "Published annual attorney rate (2025 or 2026)" (marketCeiling x)
    (fun cents => [give (.cents cents)])) rateExample

theorem market_and_published_rates :
    marketCeiling rateExample = some 100000 ∧
    marketCeiling {rateExample with year := 2026} = some 104000 ∧
    marketCeiling {rateExample with courtAllowsSpecialAttorneyRateCents := some 40000} = some 120000 ∧
    marketCeiling {rateExample with service := .study} = some 0 := by decide +kernel

def costsForWorker (x : FeeLitigation) (a : Applicant) : Findings :=
  let party := {x.party with federal2412Requirements := withinSize a && x.party.federal2412Requirements}
  withFact "§7430 findings, 2025 service rates, ordered offers and admissible costs"
    (feeCeilings {x with party}) fun costs =>
    [give (.units "Reasonable administrative cost ceiling in cents" costs.administrativeMaxCents),
     give (.units "Reasonable litigation cost ceiling in cents" costs.litigationMaxCents)]

def employmentFees : Rule := follow "§7436 worker case, cost application, award facts and size"
  (fun (x,a) => costsForWorker x a)
  (feesFromLastOffer,Applicant.businessIncludingProprietorDisputingBusinessTax 7100000 100000 500)

theorem excessive_staff_blocks_worker_fees :
    ((costsForWorker feesFromLastOffer (.exemptCharityOrSpecifiedCooperative 501)).map judge)[1]? =
      some (.enacted (.units "Reasonable litigation cost ceiling in cents" 0)) ∧
    ((costsForWorker feesFromLastOffer (.exemptCharityOrSpecifiedCooperative 500)).map judge)[1]? =
      some (.enacted (.units "Reasonable litigation cost ceiling in cents" 250000)) :=
  by decide +kernel

def quarterTrial (trial : Proceedings.Trial) : Findings :=
  if trial.units.isEmpty then [give (.missing "Disputed employment tax by calendar quarter")]
  else
    let c := Proceedings.choice {trial with kind := .employmentQuarter}
    let small := c.proceedsUnderSmallCase
    [give (.units "Largest quarterly dispute including additions or overpayment, dollars" c.comparedWith50000),
     test "Court may discontinue at a party's request before finality" c.mayDiscontinue,
     test "Small case procedure" small,
     whenTrue small (.right "Decision and brief reasons satisfy §§7459(b) and 7460"),
     whenTrue small (.barred "Determine amounts beyond timely disputes within the limit or conceded amounts"),
     whenTrue small (.barred "Review in another court"),
     whenTrue small (.barred "Precedent in cases without the same petitioner and determinations"),
     whenTrue (c.mayDiscontinue && trial.courtDiscontinued)
       (.duty "Resume §§6214(a) and 6512(b) ordinary proceedings")]

def quarterExample : Proceedings.Trial :=
  ⟨.employmentQuarter,[⟨20000,0,0⟩,⟨49000,1000,0⟩],true,true,false,false,false,true⟩

def smallWorkerCases : Rule := follow "Disputed amounts and covered additions by quarter, election and concurrence"
  quarterTrial quarterExample

theorem each_quarter_includes_additions :
    (Proceedings.choice quarterExample).proceedsUnderSmallCase ∧
    (Proceedings.choice {quarterExample with units := [⟨49000,1001,0⟩]}).proceedsUnderSmallCase = false ∧
    (Proceedings.choice {quarterExample with
      partyAskedBeforeFinal := true, courtFindsGroundsToBelieveSufficientExcess := true,
      courtDiscontinued := true}).proceedsUnderSmallCase = false := by decide +kernel

inductive PetitionOrder where
  | petitionAdmitted | dismissedAsLate
  deriving Repr, ToJson, FromJson, DecidableEq

structure WorkerNotice where
  mailed : Date
  outsideUS : Bool
  lastPetitionDayInNotice : Option Date
  dcHolidays : List Date
  title11Prohibitions : List (Date × Date)
  filed : Option Date
  docketed : Bool
  courtDecisionFinalUnder7481 : Option Date
  redeterminedCents : Nat
  signedWaiverFiledForAmount : Bool
  smallCase : Bool
  courtOrder : Option PetitionOrder := none
  deriving Repr, ToJson, FromJson

def workerLimit (x : WorkerNotice) : Option Date := do
  guard (x.mailed.valid && x.lastPetitionDayInNotice.all Date.valid && x.dcHolidays.all Date.valid)
  guard (x.title11Prohibitions.all (fun (a,b) => a.valid && b.valid && a.stamp ≤ b.stamp))
  let nominal := plusDays (if x.outsideUS then 150 else 90) x.mailed
  let stays := x.title11Prohibitions.map (fun (a,b) => Remedy.taxBankruptcy false a b)
  let sorted := sortedByKey (fun r => r.firstApplicable.stamp) stays
  let n := sorted.foldl (Remedy.extend (civilDay nominal)) ⟨civilDay x.mailed+1,0⟩
  Returns.following (Procedure.later (plusDays n.suspended nominal) x.lastPetitionDayInNotice) x.dcHolidays

/-- The overseas period is an IRS computation. Belagio, 164 T.C. 163,
    n. 5 reserved its judicial applicability. The filing period can be
    equitably tolled. Require the court's disposition in contested cases. -/
def petitionWithinLimit (x : WorkerNotice) (limit : Date) : Option Bool := do
  match x.filed with
  | none =>
    guard (!x.docketed && x.courtOrder.isNone)
    return false
  | some d =>
    guard (d.valid && x.mailed.stamp ≤ d.stamp)
    match x.courtOrder with
    | some o =>
      guard x.docketed
      return o == .petitionAdmitted
    | none =>
      guard (d.stamp ≤ limit.stamp)
      guard (!x.title11Prohibitions.any (fun (a,b) => a.stamp ≤ d.stamp && d.stamp ≤ b.stamp))
      if x.outsideUS then
        let domestic ← workerLimit {x with outsideUS := false,lastPetitionDayInNotice := none}
        guard (d.stamp ≤ domestic.stamp)
      return true

def workerDeficiencyTerms (x : WorkerNotice) : Findings :=
  withFact "Notice, title 11 suspensions and holiday dates" (workerLimit x) fun limit =>
    [give (.date limit)] ++
    withFact "Valid petition date and, if disputed, court order on the overseas period, stay or equitable tolling"
      (petitionWithinLimit x limit) fun timely =>
    let pendingFinal := timely || x.docketed
    [test "Timely worker petition after §7436 notice" timely,
     exceptWhen true x.signedWaiverFiledForAmount
       (.barred "Ordinary assessment before the petition period expires or timely case becomes final"),
     whenTrue timely (.reference "US:6512"),
     exceptWhen timely x.smallCase
       (.right "Tax Court may increase asserted deficiency on a claim made by the Secretary by hearing or rehearing")] ++
    (if pendingFinal then
      withFact "Finality date under §7481"
        (x.courtDecisionFinalUnder7481.filter (fun d => d.valid && (x.filed.getD x.mailed).stamp ≤ d.stamp)) fun d =>
        [give (.date (plusDays 60 d)),
         whenTrue timely (.duty "Assess the final redetermination, collect on notice and demand, exclude the disallowed part"),
         whenTrue timely (.cents x.redeterminedCents)]
    else if x.signedWaiverFiledForAmount then [give (.reference "US:6213/d")]
    else [give (.date (plusDays 60 limit)),
          give (.duty "After the filing period, assess the unpetitioned deficiency under §6213(c)")]) ++
    [give (.reference "US:6213/b")]

def workerExample : WorkerNotice :=
  ⟨⟨2025,7,25⟩,false,none,[],[],some ⟨2025,10,23⟩,true,some ⟨2026,7,1⟩,7000000,false,true,none⟩

def employmentDeficiency : Rule := follow "Ordinary §7436 notice and petition proceeding"
  workerDeficiencyTerms workerExample

theorem abroad_and_bankruptcy_extend_notice :
    workerLimit workerExample = some ⟨2025,10,23⟩ ∧
    workerLimit {workerExample with outsideUS := true} = some ⟨2025,12,22⟩ ∧
    workerLimit {workerExample with title11Prohibitions := [(⟨2025,8,4⟩,⟨2025,8,4⟩)]} =
      some ⟨2025,12,23⟩ := by decide +kernel

theorem pending_and_adjudicated_timeliness :
    let overseas := {workerExample with outsideUS := true, filed := some ⟨2025,11,1⟩}
    petitionWithinLimit overseas ⟨2025,12,22⟩ = none ∧
    petitionWithinLimit {overseas with courtOrder := some .petitionAdmitted} ⟨2025,12,22⟩ = some true ∧
    petitionWithinLimit {workerExample with filed := some ⟨2025,10,24⟩} ⟨2025,10,23⟩ = none :=
  by decide +kernel

theorem overlapping_stays_count_once :
    workerLimit {workerExample with title11Prohibitions :=
      [(⟨2025,8,5⟩,⟨2025,8,5⟩),(⟨2025,8,4⟩,⟨2025,8,4⟩)]} = some ⟨2025,12,24⟩ :=
  by decide +kernel

def employmentChapter (chapter : Nat) : Bool := 21 ≤ chapter && chapter ≤ 25

def employmentTaxScope : Rule := follow "Chapter imposing the tax"
  (fun n => [test "Tax imposed by subtitle C" (employmentChapter n)]) 21

theorem self_employment_outside_subtitle_c :
    employmentChapter 2 = false ∧ employmentChapter 21 ∧ employmentChapter 25 ∧
    employmentChapter 26 = false := by decide +kernel

end TaxLaw.ReviewFederal
