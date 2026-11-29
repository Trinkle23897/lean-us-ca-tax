import TaxLaw.AnnualHomeTax
namespace TaxLaw.ParcelClaims
open SourceReading Procedure Merchants Lean
/-- Adjusted legal dates and deemed filing, including cutoff time,
    are supplied by the caller. Automated weekend extensions are unsafe. -/
def lastAlternative (firstOrEligiblePrior timelyRejected principalQualified : Bool)
    (notice : Option Date) (lien : Date) :=
 if firstOrEligiblePrior && timelyRejected && principalQualified then
   some (notice.map (California.Statute.plusDays 15) |>.getD lien)
 else none
theorem absent_notice (d : Date) : lastAlternative true true true none d = some d := rfl
structure Defect where
 timelyButMissingSignatureOrInformation : Bool
 reasonableGoodCauseFound : Bool
 alreadyExtendedThisPeriod : Bool
 noReasonableNoticeBeforeSixMonths : Bool
 notified : Date
 original : Date
def extensionCeiling (x : Defect) :=
 if !x.timelyButMissingSignatureOrInformation || !x.reasonableGoodCauseFound || x.alreadyExtendedThisPeriod
 then none
 else if x.noReasonableNoticeBeforeSixMonths then some (months x.notified 3) else some (months x.original 6)
theorem one_extension (x : Defect) (h : x.alreadyExtendedThisPeriod) :
 extensionCeiling x = none := by simp [extensionCeiling,h]
def carry (q : Bool × Bool × Bool × Realty.Occupation) :=
 let (grantedSameOwner,titleChanged,otherwiseEligible,useOnLien) := q
 grantedSameOwner && !titleChanged && otherwiseEligible && Realty.occupied useOnLien
def refundRequired (appliedToSecond bothPaidByDecTen claimToAuditor : Bool)
    (savings second : Nat) := appliedToSecond && claimToAuditor && (bothPaidByDecTen || savings>second)
def partialHome (q : Nat × Bool × Bool × Bool × Nat × Nat) :=
 let (fullValueCents,appliedToSecond,bothPaidByDecTen,claimToAuditor,savings,second) := q
 (California.Property.exemptCents .homeownerLate fullValueCents,
   refundRequired appliedToSecond bothPaidByDecTen claimToAuditor savings second)
theorem exact_second (second : Nat) : refundRequired true false true second second = false := by
 simp [refundRequired]

/-- Apply a confirmed 2025-26 bill paid in one personal cash transfer.
    If the tax or timing is inconsistent, do not insert it into Schedule A. -/
structure Settled where
 residence : Realty.Lien
 owner : Personal.Input
 entireBillAsComputedRemittedCents : Nat
 whenPaid : Date
 finalNoChangeOrOverlapAndDirectAssessmentEntirelyNondeductible : Bool
 deriving ToJson,FromJson,Repr
def paid (x : Settled) : Except String Parcel.PaidHome := do
 let b ← Realty.annual x.residence
 if b.totalCents != x.entireBillAsComputedRemittedCents then
   throw "Payment does not match the confirmed adjusted tax bill"
 Parcel.paidHome ⟨x.residence,x.owner,[⟨x.whenPaid,b.basicCents,b.debtCents,0,b.directCents⟩],0,
    x.finalNoChangeOrOverlapAndDirectAssessmentEntirelyNondeductible⟩
def homeownerFiling (late : Bool) (withholding : Nat) : Settled :=
 let normal := Parcel.paidTwice false withholding
 let timing := Realty.FilingTime.filed (if late then ⟨2025,5,1⟩ else ⟨2025,2,1⟩)
   true ⟨2025,2,18⟩ ⟨2025,12,10⟩
 let r := { normal.residence with approvedDebtPPM := 0, exemption := .ordinary true .principal timing }
 ⟨r,normal.owner,if late then 2081400 else 2080000,⟨2025,12,1⟩,true⟩
def acrossBoth (late : Bool) :=
 let p := homeownerFiling late 8000
 {p with residence := {p.residence with base := .newlyEstablished 2011900},
         entireBillAsComputedRemittedCents := p.entireBillAsComputedRemittedCents+4900}
def ifInScope (effect : String) := direct (fun withinSpecifiedTrigger : Bool => withinSpecifiedTrigger)
   (fun _ => effect)
def continuation : Article "CA:253.5" :=
  ⟨onFacts carry⟩
def religiousFallback : Article "CA:255" :=
  ⟨direct (fun q : Bool × Date => q.1)
   (fun (_churchOrReligiousClaimFoundIneligible,notification) => California.Statute.plusDays 15 notification)⟩
def correction : Article "CA:255.1" :=
  ⟨onFacts extensionCeiling⟩
def veteranFallback : Article "CA:255.2" :=
  ⟨onFacts (fun p : Bool × Bool × Bool × Option Date × Date =>
   let (v,r,h,n,d) := p
   lastAlternative v r h n d)⟩
def mail : Article "CA:255.3" :=
  ⟨direct (fun p : Bool × Bool => p.1 && p.2)
   (fun (_eligibleDwelling,_titleAcquiredAndRecordedStrictlyBetweenLiens) =>
    "Assessor mails homeowner claim by January 15. Nonreceipt does not excuse late filing.")⟩
def verifyAgain : Article "CA:255.6" :=
  ⟨ifInScope "For each ongoing claimant verify continuing eligibility under board periodic audit and control rules."⟩
def documentChange : Article "CA:255.7" :=
  ⟨ifInScope "After recorded change, recorder must provide transfer document to assessor as soon as possible."⟩
def translation : Article "CA:255.8" :=
  ⟨onFacts (fun p : Nat × Nat =>
   let (spanishOriginLatestCensus,population) := p
   population>0 && population≤10*spanishOriginLatestCensus)⟩
def latePartial : Article "CA:275" :=
  ⟨onFacts partialHome⟩
end TaxLaw.ParcelClaims
