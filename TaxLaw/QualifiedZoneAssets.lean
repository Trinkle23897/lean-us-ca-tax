import TaxLaw.DesignatedTracts

namespace TaxLaw.BusinessCreditsLaw
open Lean
open California (Date)
open Markets (Fraction)

inductive InvestmentKind where
  | domesticStock | domesticPartnership | purchased | leased | anotherFund
  deriving Repr, DecidableEq, ToJson, FromJson

structure QualifyingBusiness where
  tangiblePercentBP : Nat
  localActiveIncomeBP : Nat
  safeHarborForGross : Bool
  activeIntangibleBP : Nat
  nonqualifyingFinancialBP : Nat
  disqualified144 : Bool
  deriving Repr, ToJson, FromJson

def operatingInZone (b : QualifyingBusiness) :=
  b.tangiblePercentBP ≥ 7000 && b.tangiblePercentBP ≤ 10000 &&
    (b.localActiveIncomeBP ≥ 5000 || b.safeHarborForGross) && b.localActiveIncomeBP ≤ 10000 &&
    b.activeIntangibleBP ≥ 4000 && b.activeIntangibleBP ≤ 10000 &&
    b.nonqualifyingFinancialBP < 500 && !b.disqualified144

structure ZoneProperty where
  tract : CensusPeriod
  kind : InvestmentKind
  acquired : Date
  measure : Date
  originalIssueSolelyForCash : Bool := false
  redemptionsBarred : Bool := false
  organizedForBusiness : Bool := false
  operatingAtIssue : Option QualifyingBusiness := none
  operatingTimeBP : Nat := 0
  eligible179OrLeaseRules : Bool := false
  originalUseByFund : Bool := false
  notice2025Rural : Bool := false
  periodStart : Date
  startingBasis : Nat := 0
  additionsThrough30Months : Nat := 0
  shareOfTimeAtLeast70PercentUseBP : Nat := 0
  heldByBusinessCeasedQualifying : Option Date := none
  disposed : Option Date := none
  allocationsAndRegulatoryExceptionsVerified : Bool
  deriving Repr, ToJson, FromJson

def ruralLowerTest (p : ZoneProperty) :=
  p.measure.stamp ≥ 20250704 && p.notice2025Rural

def zoneImproved (p : ZoneProperty) :=
  p.periodStart.valid && p.periodStart.stamp > p.acquired.stamp &&
    p.periodStart.stamp ≤ p.measure.stamp &&
    Elections.improved (ruralLowerTest p) p.startingBasis p.additionsThrough30Months

def businessGraceEnds (p : ZoneProperty) : Option Date := do
  let ceased ← p.heldByBusinessCeasedQualifying
  let later := ISO.afterMonths ceased 60
  guard (ceased.valid && later.valid && p.acquired.stamp ≤ ceased.stamp)
  let sold := p.disposed.getD later
  return if sold.stamp < later.stamp then sold else later

def localBusinessProperty (p : ZoneProperty) :=
  p.eligible179OrLeaseRules && p.shareOfTimeAtLeast70PercentUseBP ≥ 9000 &&
    p.shareOfTimeAtLeast70PercentUseBP ≤ 10000 &&
    (p.kind == .leased || p.originalUseByFund || zoneImproved p)

def heldInZone (p : ZoneProperty) :=
  let investor := p.originalIssueSolelyForCash && p.operatingTimeBP ≥ 9000 &&
    p.operatingTimeBP ≤ 10000 && (p.organizedForBusiness || p.operatingAtIssue.any operatingInZone)
  let tangible := if p.heldByBusinessCeasedQualifying.any (fun d => d.stamp ≤ p.measure.stamp)
    then (businessGraceEnds p).any (fun d => p.measure.stamp < d.stamp)
    else localBusinessProperty p
  p.allocationsAndRegulatoryExceptionsVerified && p.acquired.valid &&
    p.acquired.year>2017 && p.acquired.year≤2026 && p.acquired.stamp ≤ p.measure.stamp &&
    operativeTract p.tract p.measure && p.disposed.all (fun d => d.valid && p.measure.stamp<d.stamp) &&
    match p.kind with
    | .domesticStock => investor && !p.redemptionsBarred
    | .domesticPartnership => investor
    | .purchased | .leased => tangible
    | .anotherFund => false

structure QofSnapshot where
  -- Accepted valuation method. Exclude recently contributed
  -- liquid assets from both figures if so elected.
  total : Nat
  otherQualifying : Nat
  candidateValue : Nat := 0
  candidate : Option ZoneProperty := none
  deriving Repr, ToJson, FromJson

def snapshotProperty (s : QofSnapshot) : Fraction :=
  ⟨s.otherQualifying+if s.candidate.any heldInZone then s.candidateValue else 0,s.total⟩

structure AnnualQof where
  firstMonth : Nat
  throughDecember : List QofSnapshot
  corporationOrPartnershipCertified : Bool
  partnership : Bool
  partnerBP : Nat
  reasonableCause : Bool
  monthlyDatesValuationReinvestmentAndStatusVerified : Bool
  deriving Repr, ToJson, FromJson

def gapCents (f : Fraction) := 90*f.total-100*f.owned

-- 2025 §6621(a)(2) ordinary underpayment rate, 7% in each
-- quarter. Form 8996 Part IV line 7 rounds up to cents.
def zonePenaltyCents (f : Fraction) := (gapCents f*7+1199)/1200

structure QofCompliance where
  initialPercent : Option Nat
  endPercent : Nat
  averagePercent : Nat
  passesUnrounded : Bool
  passesForm : Bool
  monthlyCents : List Nat
  penaltyCents : Nat
  partnerCents : Nat
  deriving Repr, DecidableEq, ToJson

def assessZoneFund (x : AnnualQof) : Option QofCompliance := do
  let all := x.throughDecember
  guard (x.corporationOrPartnershipCertified && x.monthlyDatesValuationReinvestmentAndStatusVerified &&
    x.firstMonth>0 && x.firstMonth ≤ 12 && all.length == 13-x.firstMonth && x.partnerBP ≤ 10000 &&
    all.all (fun s => s.total > 0 && s.candidateValue+s.otherQualifying ≤ s.total &&
      (s.candidateValue == 0 || s.candidate.isSome) &&
      s.candidate.all (fun a => a.allocationsAndRegulatoryExceptionsVerified)))
  guard ((all.zipIdx x.firstMonth).all (fun entry =>
    entry.1.candidate.all (fun p => p.measure.valid2025 && p.measure.month == entry.2 &&
      (California.Statute.plusDays 1 p.measure).day == 1)))
  let values := all.map snapshotProperty
  let dec ← values.getLast?
  let middle := if x.firstMonth ≤ 6 then values[5]? else none
  let percent := fun (f : Fraction) => Markets.scaled 100 f.owned f.total
  let first := middle.map percent
  let last := percent dec
  let avg := (first.getD last + last + 1)/2
  let exact := Elections.fundProperty (middle.getD dec) dec
  let ok := decide (avg ≥ 90)
  let penalties := values.map (fun v => if ok || x.reasonableCause then 0 else zonePenaltyCents v)
  let share := if x.partnership then Markets.scaled penalties.sum x.partnerBP 10000 else 0
  return ⟨first,last,avg,exact,ok,penalties,penalties.sum,share⟩

def ruralBuilding (d : Nat) : ZoneProperty :=
  {tract := previousZone,kind := .purchased,acquired := ⟨2024,1,1⟩,measure := ⟨2025,7,d⟩,
   eligible179OrLeaseRules := true,notice2025Rural := true,periodStart := ⟨2024,1,2⟩,
   startingBasis := 100000,additionsThrough30Months := 50001,shareOfTimeAtLeast70PercentUseBP := 9000,
   allocationsAndRegulatoryExceptionsVerified := true}

def juneThroughDecember (approved : Nat) : AnnualQof :=
  ⟨6,List.replicate 7 ⟨100000,approved,0,none⟩,true,true,2500,false,true⟩

theorem rural_effective_date_changes_property :
    heldInZone (ruralBuilding 3) = false ∧ heldInZone (ruralBuilding 4) = true ∧
    heldInZone {(ruralBuilding 4) with additionsThrough30Months := 50000} = false :=
  by decide +kernel

theorem monthly_attempt_vs_annual_average :
    (assessZoneFund (juneThroughDecember 80000)).map (fun r => (r.penaltyCents,r.partnerCents)) =
      some (40838,10210) ∧
    (assessZoneFund (juneThroughDecember 89500)).map (fun r => (r.passesUnrounded,r.passesForm)) =
      some (false,true) := by decide +kernel

end TaxLaw.BusinessCreditsLaw
