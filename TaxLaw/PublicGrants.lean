import TaxLaw.SourceReading

namespace TaxLaw.Aid
open SourceReading Lean

/-- Each program name means payment under that exact statutory
    authority. Evidence of eligibility, payer, purpose and recipient
    is necessary. The dates below additionally test when the tax
    year begins, or when the payment was received, as appropriate. -/
inductive Program
  | wic123066 | guaranteedPilotWic18997 | wic8257 | victimGov13955And13970 | wic8161
  | waterArpa | arrearageArpa | gov15990 | arrearage2022 | college32527a3G
  | postsecondaryCares3504Or18004 | postsecondaryCAA314Or277 | postsecondaryARPA2003
  | nonresidentAlienAgent18537c | ray103c10 | virginiaTechFromHokieMemorial
  | publicWaterOrGovernmentTurf | premiumSubsidyGov100800 | HOPEdepositAndReturns | HOPEwithdrawByEligibleYouth
  | consumerRecyclingValue14502 | humanitarianForcedLaborWWII | californiaAB110of1999
  | canadaInternmentRedress | claimantPenal4904 | osbaMicro
  | osbaExec182 | osba1210083 | osbaVenues | osbaSickLeave
  | pppCover7A | pppSecondDraw | eidlGrant | targetedEIDL | restaurant9009c | venue9009a
  | elective6417 | transfer6418
  deriving Repr, DecidableEq, FromJson, ToJson

def within (stamp lo hi : Nat) := decide (lo ≤ stamp ∧ stamp < hi)

structure Receipts where
  /-- A comparison accepted under 15 USC §636(a)(37). -/
  earlier : Nat
  later : Nat
  deriving Repr, FromJson, ToJson
def down (r : Receipts) := r.earlier > 0 && 4*r.later ≤ 3*r.earlier

structure Grant where
  program : Program
  evidence : Bool
  start : Date
  received : Date
  amount : Nat
  publiclyTraded : Bool := false
  validComparisons : List Receipts := []
  considerationPaid6418 : Nat := 0
  deriving Repr, FromJson, ToJson

def period (corporate : Bool) (g : Grant) : Bool :=
  let y := g.start.stamp
  match g.program with
  | .guaranteedPilotWic18997 => g.received.stamp < 20260701
  | .wic8161 => g.received.stamp < 20270101
  | .waterArpa | .arrearageArpa => within y 20210101 20260101
  | .arrearage2022 | .publicWaterOrGovernmentTurf | .college32527a3G => within y 20220101 20270101
  | .postsecondaryCares3504Or18004 | .postsecondaryCAA314Or277 | .postsecondaryARPA2003 =>
    within y 20200101 20280101
  | .nonresidentAlienAgent18537c => y ≥ 20210101
  | .HOPEdepositAndReturns | .HOPEwithdrawByEligibleYouth => y ≥ 20230101
  | .californiaAB110of1999 => y ≥ 19990101
  | .osbaMicro => within y (if corporate then 20200901 else 20200101) 20250101
  | .osbaExec182 | .osba1210083 => within y 20200101 20300101
  | .osbaVenues => within y 20200901 20300101
  | .osbaSickLeave => within y 20210101 20300101
  | .pppCover7A | .pppSecondDraw | .eidlGrant | .targetedEIDL | .venue9009a => y ≥ 20190101
  | .restaurant9009c => y ≥ 20200101
  | .elective6417 | .transfer6418 => within y 20260101 20310101
  | _ => true

def benefit (g : Grant) :=
  !g.publiclyTraded && g.validComparisons.any down

def mustQualify (p : Program) := [.pppCover7A,.pppSecondDraw,.venue9009a].contains p

inductive OtherRule
  | none | injuries104a2 | notEarned17052And170521
  | preserveOrdinaryDeductionsBasisAttributes | noAutomaticPreservation
  | passThrough6417c1CD | passThrough6418c1AB (noDeduction : Nat)
  | auditPermittedProcedureExempt
  deriving DecidableEq, Repr, ToJson

def additional (g : Grant) : OtherRule :=
  if mustQualify g.program then
    if benefit g then .preserveOrdinaryDeductionsBasisAttributes else .noAutomaticPreservation
  else match g.program with
    | .ray103c10 => .injuries104a2
    | .HOPEdepositAndReturns | .HOPEwithdrawByEligibleYouth => .notEarned17052And170521
    | .restaurant9009c | .eidlGrant | .targetedEIDL => .preserveOrdinaryDeductionsBasisAttributes
    | .osbaExec182 | .osba1210083 | .osbaVenues | .osbaSickLeave => .auditPermittedProcedureExempt
    | .elective6417 => .passThrough6417c1CD
    | .transfer6418 => .passThrough6418c1AB g.considerationPaid6418
    | _ => .none

structure Treatment where
  /-- None when the section assigns character and further rules
      govern the amount that can be excluded. -/
  excluded : Option Nat
  supplementary : OtherRule
  deriving Repr, ToJson, DecidableEq

def treatment (g : Grant) : Treatment :=
  ⟨if g.program == .ray103c10 then none else some g.amount,additional g⟩

def covers (corporate : Bool) (codes : List Program) (g : Grant) :=
  g.evidence && g.start.valid && g.received.valid && g.start.stamp ≤ g.received.stamp &&
  codes.contains g.program && period corporate g

def rule (corporate : Bool) (codes : List Program) := direct (covers corporate codes) treatment

theorem enrollment (company : Bool) (codes : List Program) (s : Subject Grant)
    (h : applyWhen s (covers company codes s.facts) (treatment s.facts) = .effect (treatment s.facts)) :
    s.governing = some true ∧ s.facts.program ∈ codes ∧ s.facts.evidence = true ∧
    period company s.facts = true := by
  obtain ⟨ok, test⟩ := (requires_basis s _ _).1.mp h
  simp only [covers,Bool.and_eq_true,List.contains_iff_mem] at test
  grind

theorem pandemic_cutoff (g : Grant) (p : g.program = .osbaMicro)
    (y : g.start.stamp ≥ 20250101) : period false g = false ∧ period true g = false := by
  simp [period,p,within,Nat.not_lt.mpr y]

theorem conditions_preserved (g : Grant) (p : mustQualify g.program = true) :
    additional g = .preserveOrdinaryDeductionsBasisAttributes ↔
    g.publiclyTraded = false ∧ ∃ x ∈ g.validComparisons, down x = true := by
  simp [additional,p,benefit]

def supplement : Article "CA:17131.9" := ⟨rule false [.wic123066]⟩
def pilot : Article "CA:17131.12" := ⟨rule false [.guaranteedPilotWic18997]⟩
def benefit8257 : Article "CA:17131.13" := ⟨rule false [.wic8257]⟩
def victim : Article "CA:17131.14" := ⟨rule false [.victimGov13955And13970]⟩
def benefit8161 : Article "CA:17131.15" := ⟨rule false [.wic8161]⟩
def waterBill : Article "CA:17131.16" := ⟨rule false [.waterArpa]⟩
def companyWaterBill : Article "CA:24308.4" := ⟨rule true [.waterArpa]⟩
def arrearage : Article "CA:17131.17" := ⟨rule false [.arrearageArpa]⟩
def companyArrearage : Article "CA:24308.5" := ⟨rule true [.arrearageArpa]⟩
def program15990 : Article "CA:17131.18" := ⟨rule false [.gov15990]⟩
def utility2022 : Article "CA:17131.20" := ⟨rule false [.arrearage2022]⟩
def college : Article "CA:17131.21" := ⟨rule false [.college32527a3G]⟩
def emergencyStudent : Article "CA:17131.22" := ⟨rule false [.postsecondaryCares3504Or18004,.postsecondaryCAA314Or277,.postsecondaryARPA2003]⟩
def agentPayment : Article "CA:17132.1" := ⟨rule false [.nonresidentAlienAgent18537c]⟩
def ray : Article "CA:17132.7" := ⟨rule false [.ray103c10]⟩
def hokie : Article "CA:17132.8" := ⟨rule false [.virginiaTechFromHokieMemorial]⟩
def turf : Article "CA:17138.2" := ⟨rule false [.publicWaterOrGovernmentTurf]⟩
def turfCompany : Article "CA:24308.9" := ⟨rule true [.publicWaterOrGovernmentTurf]⟩
def subsidy : Article "CA:17141.1" := ⟨rule false [.premiumSubsidyGov100800]⟩
def youth : Article "CA:17141.5" := ⟨rule false [.HOPEdepositAndReturns,.HOPEwithdrawByEligibleYouth]⟩
def recycling : Article "CA:17153.5" := ⟨rule false [.consumerRecyclingValue14502]⟩
def companyRecycling : Article "CA:24315" := ⟨rule true [.consumerRecyclingValue14502]⟩
def warLabor : Article "CA:17155.5" := ⟨rule false [.humanitarianForcedLaborWWII]⟩
def victims1999 : Article "CA:17156" := ⟨rule false [.californiaAB110of1999]⟩
def reparation : Article "CA:17156.5" := ⟨rule false [.canadaInternmentRedress]⟩
def wrongfulState : Article "CA:17157" := ⟨rule false [.claimantPenal4904]⟩
def covidMicro : Article "CA:17158.1" := ⟨rule false [.osbaMicro]⟩
def companyMicro : Article "CA:24311" := ⟨rule true [.osbaMicro]⟩
def business : Article "CA:17158" := ⟨rule false [.osbaExec182,.osba1210083,.osbaVenues,.osbaSickLeave]⟩
def stateFirm : Article "CA:24312" := ⟨rule true [.osbaExec182,.osba1210083,.osbaVenues,.osbaSickLeave]⟩
def pandemic : Article "CA:17131.8" := ⟨rule false [.pppCover7A,.pppSecondDraw,.eidlGrant,.targetedEIDL]⟩
def corporatePandemic : Article "CA:24308.6" := ⟨rule true [.pppCover7A,.pppSecondDraw,.eidlGrant,.targetedEIDL]⟩
def restaurants : Article "CA:17158.2" := ⟨rule false [.restaurant9009c]⟩
def restaurantFirm : Article "CA:24308.2" := ⟨rule true [.restaurant9009c]⟩
def shuttered : Article "CA:17158.3" := ⟨rule false [.venue9009a]⟩
def venueCompany : Article "CA:24308.3" := ⟨rule true [.venue9009a]⟩
def cleanCredits : Article "CA:17132.3" := ⟨rule false [.elective6417,.transfer6418]⟩
def companyCleanCredits : Article "CA:24310.5" := ⟨rule true [.elective6417,.transfer6418]⟩

end TaxLaw.Aid
