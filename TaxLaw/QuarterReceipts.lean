import TaxLaw.EvidenceUse
namespace TaxLaw.HistoricalLevies
open SourceReading Procedure Merchants Lean
/-- CA 3.37. Gross receipts are computed over the whole quarter and
    include receipts exempt by buyer category. Supplied net of lawful,
    separately recognized reimbursements per CDTFA opinion. -/
structure Quarter where
  day : Date
  totalSection6012Cents : Nat
  officialBuyerExemptionCents : Nat
  separateSalesTaxBaseCents : Nat
  uniformSitus : California.Sales.Location
  deriving Repr,ToJson,FromJson
def low (p : Quarter) := decide (p.totalSection6012Cents<500000)
def taxable (p : Quarter) :=
 if low p then 0 else p.totalSection6012Cents-p.officialBuyerExemptionCents
def quarterLast (d : Date) :=
 let m := 3*d.quarter
 California.Date.mk d.year m (DrinkTaxes.lastMonth m)
def monthFollowingEnd (d : Date) : Date :=
 let first := SalesAct.nextQuarter d
 {first with day := if first.month==4 then 30 else 31}
structure Taxes where
  belowLimit : Bool
  taxableCents : Nat
  retailExciseCents : Nat
  salesCents : Nat
  returnAndPayByNominal : Date
  deriving Repr,DecidableEq,ToJson
def tax (q : Quarter) : Except String Taxes := do
 let r ← TobaccoLaw.needReview (California.Sales.locationRate q.day q.uniformSitus)
 if q.officialBuyerExemptionCents>q.totalSection6012Cents then throw "Exempt receipts exceed quarterly receipts."
 let t ← TobaccoLaw.needReview (California.Excise.quarterExcise q.totalSection6012Cents (taxable q))
 return ⟨low q,taxable q,t,California.Sales.gross q.separateSalesTaxBaseCents 0 r,monthFollowingEnd q.day⟩
theorem exemption_is_not_a_deduction (q : Quarter) (h : q.totalSection6012Cents=500000)
 (h2 : q.officialBuyerExemptionCents≤500000) :
 taxable q+q.officialBuyerExemptionCents=500000 := by simp [taxable,low,h]; omega
theorem no_extra_reduction (q : Quarter) :
 California.Excise.quarterExcise q.totalSection6012Cents (taxable q) =
 some (California.ppm (taxable q) 110000) := by
 unfold California.Excise.quarterExcise taxable low
 by_cases h : q.totalSection6012Cents<500000 <;> simp [h,California.ppm]
def totals (c : Nat) : Quarter :=
 ⟨⟨2025,12,31⟩,c,100000,c,.verifiedAllIn 72500⟩
def cause (p : Bool × Bool × Nat × Bool) :=
 let (violation,validWrittenNotice,daysBeforeHearing,hearingHeld) := p
 (violation,violation && validWrittenNotice && daysBeforeHearing≥10 && hearingHeld)
def statute (s : String) := Construction.binds s
def gross : Article "CA:36001" :=
  ⟨statute "Gross receipts in this part inherit the meaning of §6012."⟩
def firstPriority : Article "CA:36005" :=
  ⟨onFacts (fun p : Nat × Nat =>
    let (available,adjustedFirstAnnualTier) := p
    (min available adjustedFirstAnnualTier,available-adjustedFirstAnnualTier))⟩
def nameOfAct : Article "CA:36006" :=
  ⟨statute "This part may be cited as California Firearm Excise Tax Law."⟩
def quarterLevy : Article "CA:36011" :=
  ⟨onFacts tax⟩
def quarterRelief : Article "CA:36021" :=
  ⟨checked (fun p : Quarter => p.officialBuyerExemptionCents≤p.totalSection6012Cents)
   low (fun p => p.totalSection6012Cents-p.officialBuyerExemptionCents) (fun _ => 0)
   taxable (fun _ _ => rfl)⟩
def feesAct : Article "CA:36031" :=
  ⟨statute "Apply Fee Collection Procedures Law including taxes as fees and liable persons as feepayers."⟩
def quarterPayment : Article "CA:36032" :=
  ⟨direct California.Date.valid2025 monthFollowingEnd⟩
def quarterReturn : Article "CA:36033" :=
  ⟨direct California.Date.valid2025 (fun d => (monthFollowingEnd d,"Authenticated electronic return."))⟩
def listDate : Article "CA:36034" :=
  ⟨direct California.Date.valid2025 (fun d => (quarterLast d,"DOJ sends quarterly statutory list to CDTFA."))⟩
def freeInitial : Article "CA:36035" :=
  ⟨statute "No fee for the initial required registration application or issuance."⟩
def continuing : Article "CA:36036" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
   let (issued,canceled,revoked) := q
   issued && !(canceled || revoked))⟩
def mayRevoke : Article "CA:36037" :=
  ⟨onFacts cause⟩
def mustNotify : Article "CA:36038" :=
  ⟨onFacts (fun p : Bool × Bool × Bool × Bool =>
   let (properNoticeOpportunity,revokedUnder36037,sellerRevokedOrSuspended6070,reinstatedEither) := p
   reinstatedEither || (properNoticeOpportunity && (revokedUnder36037 || sellerRevokedOrSuspended6070)))⟩
def refundBar : Article "CA:36039" :=
  ⟨direct (fun exception55221 : Bool => !exception55221)
  (fun _ => "The $50 reinstatement fee is nonrefundable.")⟩
def fundNet : Article "CA:36041" :=
  ⟨onFacts (fun p : Nat × Nat × Nat =>
  let (collections,refunds,administration) := p
  (collections:Int)-refunds-administration)⟩
def notPreempted : Article "CA:36042" :=
  ⟨statute "Local additional requirements, fees and surtaxes are not preempted by this part."⟩
def invalidity : Article "CA:36043" :=
  ⟨direct (fun heldInvalid : Bool => heldInvalid)
   (fun _ => "CDTFA may address invalidity and promote the act's purposes by necessary regulations or guidance.")⟩
end TaxLaw.HistoricalLevies
