import TaxLaw.CountyRights
namespace TaxLaw.Local
open SourceReading Procedure Merchants Lean
def districtName : Article "CA:7251" := ⟨onFacts (fun _ : Unit => "Transactions and Use Tax Law")⟩
def empowered : Article "CA:7252" :=
  ⟨onFacts (fun publicEntityAuthorizedToImposeUnderPart : Bool => publicEntityAuthorizedToImposeUnderPart)⟩
def saleEquivalents : Article "CA:7253" := ⟨onFacts (fun _ : Unit => ("sale","sales","seller"))⟩
def capOK (counted : Nat) := decide (counted ≤ 20000)
def districtCap : Article "CA:7251.1" :=
  ⟨onFacts (fun alreadyAndNewAfterOverridesPPM : Nat × Nat =>
    capOK (alreadyAndNewAfterOverridesPPM.1+alreadyAndNewAfterOverridesPPM.2))⟩
def digitalDistrict : Article "CA:7254" :=
  ⟨direct (fun x : Date × Bool => x.1.year ≥ 2027 && x.2)
    (fun _ => "Apply §6010.5(b) to retail digital remote/electronic product")⟩
def amendDistrict : Article "CA:7262.2" :=
  ⟨direct (fun underPart : Bool => underPart) (fun _ => "Required §§7261 and 7262 incorporated as amended")⟩
def vtaPower : Article "CA:7262.3" :=
  ⟨direct (fun vtaPartAndArticle9 : Bool => vtaPartAndArticle9) (fun _ => 1250)⟩
def districtSalePlace : Article "CA:7263" :=
  ⟨onFacts (fun s : Delivery => (atStore {s with jetFuel := false},s.priceExCharges+s.stateTaxableDeliveryCharges))⟩
def threshold110 (d : Date) := qNext (California.Statute.plusDays 110 d)
structure Start where
  adoption : Date
  voteApproval : Date
  planned : Date
  signed : Option Date
  ordinancesApprovalsTermsOtherDatesResolved : Bool
  deriving ToJson, Repr, FromJson
def authorizedDay (x : Start) (fromVote : Bool) :=
  x.planned == qStart x.planned && civilDay x.planned > 110 + civilDay (if fromVote then x.voteApproval else x.adoption)
def start26 : Article "CA:7265" :=
  ⟨direct (fun s : Start => s.voteApproval.year ≥ 2026) (fun s => authorizedDay s true)⟩
def contractDay (s : Start) := s.signed.map fun day =>
  if civilDay day < civilDay s.planned then s.planned else qNext day
def districtContract : Article "CA:7270" :=
  ⟨direct Start.ordinancesApprovalsTermsOtherDatesResolved contractDay⟩
def earliest25 (s : Start) : Except String (Option Date) := do
  if !s.planned.valid2025 || !s.voteApproval.valid || !s.adoption.valid ||
      civilDay s.voteApproval ≥ civilDay s.planned || !s.ordinancesApprovalsTermsOtherDatesResolved ||
      s.signed.any (fun d => !d.valid || d.year > 2025) ||
      !authorizedDay s false then
    throw "§7265 in 2025 requires a quarter start more than 110 days after adoption. Check authorization, vote and contract."
  return contractDay s
def entered (sign : Bool) : Start :=
  ⟨⟨2025,3,12⟩,⟨2025,5,6⟩,⟨2025,7,1⟩,some (if sign then ⟨2025,6,30⟩ else ⟨2025,7,1⟩),true⟩
theorem exact110 (x : Start) (v : Bool)
    (edge : civilDay x.planned = civilDay (if v then x.voteApproval else x.adoption) + 110) :
    authorizedDay x v = false := by simp only [authorizedDay,edge]; grind
def limitations : Article "CA:7270.5" :=
  ⟨direct (fun soleApprovalLonger : Bool × Date × Nat => soleApprovalLonger.1)
    (fun x => (civilDay x.2.1 + max 60 x.2.2,"CCP §860 proceedings. Exclude state as party."))⟩
def correction : Article "CA:7269" := ⟨errorCorrection.rule⟩
def periodPay : Article "CA:7271" := ⟨transfers.rule⟩
def districtRefund : Article "CA:7271.1" := ⟨offsetShare.rule⟩
def startCost : Article "CA:7272" :=
  ⟨onFacts (fun priorMonthlyBilled : Nat × Nat => min priorMonthlyBilled.2 (17500000-priorMonthlyBilled.1))⟩
def reports : Article "CA:7273.2" :=
  ⟨onFacts (fun annualDistrictExpensesRepaid : Nat × Nat =>
    (annualDistrictExpensesRepaid.2,annualDistrictExpensesRepaid.1-annualDistrictExpensesRepaid.2))⟩
def rateAdvice : Article "CA:7274" :=
  ⟨direct (fun licensedAutoBoatPlaneHoldsCAPermit : Bool => licensedAutoBoatPlaneHoldsCAPermit)
    (fun _ => "Board must make geographic and rate information available")⟩
end TaxLaw.Local
