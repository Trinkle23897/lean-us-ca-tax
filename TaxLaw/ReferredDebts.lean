import TaxLaw.RecordedDebt
namespace TaxLaw.DueProcess
open SourceReading Procedure Merchants Lean
inductive Source where
  | court | retirement | smallBusiness | sickLeave | competes
  deriving DecidableEq,ToJson,FromJson,Repr
def operative (d : Date) := decide (d.stamp < (⟨2030,12,1⟩ : Date).stamp)
def available (s : Source) (d : Date) :=
  if s == .sickLeave || s == .smallBusiness then operative d else true
def grant (s : Source) := s != .court && s != .retirement
structure OtherCharges where
  asOf : Date
  referredVerifiedIncludingMinimumApprovalAndExceptions : Bool
  writtenNotice : Bool
  balance : Nat
  soleIncomeOverpayment : Nat
  mailedIncludesInterest : Bool
  fullyPaidDaysFromNotice : Option Nat
  otherwiseApplicableBP : Nat
  dueBP19521 : Nat
  deriving Repr,ToJson,FromJson
def finalHere (s : Source) (x : OtherCharges) :=
  x.referredVerifiedIncludingMinimumApprovalAndExceptions && available s x.asOf && (grant s || x.writtenNotice)
def paid15 (x : OtherCharges) := x.mailedIncludesInterest && x.fullyPaidDaysFromNotice.any (· ≤ 15)
structure Applied where
  isIncomeTaxPayment : Bool
  incomeOverpaymentUsedHere : Option Nat
  afterNoticeInterestBP : Option Nat
  deriving DecidableEq,Repr,ToJson
def offsetHere (s : Source) (x : OtherCharges) : Applied :=
  ⟨false, if s == .court then none else if grant s then some (min x.soleIncomeOverpayment x.balance) else some 0,
    if s == .retirement then none else if paid15 x then some 0 else some (max x.otherwiseApplicableBP x.dueBP19521)⟩
def referring (s : Source) := direct (finalHere s) (offsetHere s)
theorem no_income_payment (s : Source) (x : OtherCharges) :
    (offsetHere s x).isIncomeTaxPayment = false := rfl
theorem credit_differs (x : OtherCharges) (s : Source) (g : grant s) :
   (offsetHere .retirement x).incomeOverpaymentUsedHere = some 0 ∧
   (offsetHere s x).incomeOverpaymentUsedHere = some (min x.soleIncomeOverpayment x.balance) := by
  cases s <;> simp_all [grant,offsetHere]
def courtDebt : Article "CA:19280" := ⟨referring .court⟩
def criteria : Article "CA:19281" :=
  ⟨onFacts (fun absentExemptionAPA : Bool => ("APA exclusion under (a)",absentExemptionAPA))⟩
def collectionBudget : Article "CA:19282" :=
  ⟨direct (fun q : Nat × Nat × Nat => q.1≥2025)
    (fun (_fiscalStart,cost,collected) => ("Meets stated legislative cost intent",decide (cost*5≤collected)))⟩
def report2002 : Article "CA:19283" :=
  ⟨onFacts (fun dojReport : Date => decide (dojReport.stamp≤(⟨2002,1,1⟩:Date).stamp))⟩
def definition : Article "CA:19285" := ⟨Remedy.references ["Gov 100000(b)","Gov 100000(d)"]⟩
def program : Article "CA:19286" := ⟨referring .retirement⟩
structure Appeal where
  first : Date
  filed : Option Date
  sustaining : Option Date
def timely (x : Appeal) :=
  x.filed.any (fun d => d.stamp≥x.first.stamp && d.stamp≤(days 90 x.first).stamp)
def secondNotice (x : Appeal) :=
  (if timely x then x.sustaining else some x.first).map (days 90)
def followUp : Article "CA:19287" := ⟨onFacts secondNotice⟩
def retireAppeal : Article "CA:19288" :=
  ⟨direct timely (fun _ => "FTB hears and determines. Notify employer and board in writing.")⟩
theorem pending_appeal (x : Appeal) (t : timely x) (p : x.sustaining=none) :
   secondNotice x = none := by simp [secondNotice,t,p]
def trustPayment : Article "CA:19289" :=
  ⟨direct (fun n : Nat => n>0) (fun n => (n,"To board for CalSavers trust or remit via Fi$Cal."))⟩
def additionalResources : Article "CA:19290" :=
  ⟨direct (fun neededFor19286 : Bool => neededFor19286) (fun _ => "FTB shall seek resources.")⟩
def calReg : Article "CA:19290.1" :=
  ⟨direct (fun appropriateWithinArticle : Bool => appropriateWithinArticle)
     (fun _ => "FTB authorized. APA exemption.")⟩
def reciprocalCollection : Article "CA:19291" :=
  ⟨direct (fun x : Bool × Bool × Bool × Nat => x.1 && x.2.1 && x.2.2.1)
    (fun (_reciprocalIRSorIncomeTaxState,_referred,_writtenNotice,n) =>
       (n,"Final and payable here. Collection is not California income tax."))⟩
def smallCOVID : Article "CA:19294" := ⟨referring .smallBusiness⟩
def sunsetGrant : Article "CA:19295" := ⟨onFacts operative⟩
def paidLeave : Article "CA:19295.1" := ⟨referring .sickLeave⟩
def sunsetPaid : Article "CA:19295.2" := ⟨sunsetGrant.rule⟩
def approvedGrant : Article "CA:19296" :=
  ⟨onFacts (fun recommendationApproved18410_2 : Option Nat => recommendationApproved18410_2)⟩
def compete : Article "CA:19297" := ⟨referring .competes⟩
def competeReg : Article "CA:19298" :=
   ⟨direct (fun necessaryOrAppropriate : Bool => necessaryOrAppropriate)
      (fun _ => "FTB and GO-Biz authorized. APA exemption.")⟩
structure Balance where
  fromSource : Source
  facts : OtherCharges
  deriving Repr,ToJson,FromJson
def assessOther (x : Balance) : Except String Applied :=
  if !x.facts.asOf.valid2025 || !finalHere x.fromSource x.facts ||
    (!x.facts.writtenNotice && x.facts.mailedIncludesInterest) then
     .error "Review referral, notice, competing claims, eligibility and rates."
  else .ok (offsetHere x.fromSource x.facts)
def account (s : Source) (withinDays : Nat) : Balance :=
  ⟨s,⟨⟨2025,3,4⟩,true,true,5400,1850,true,some withinDays,900,800⟩⟩
end TaxLaw.DueProcess
