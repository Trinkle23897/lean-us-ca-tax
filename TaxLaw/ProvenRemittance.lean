import TaxLaw.PaymentForms
import TaxLaw.Secured
namespace TaxLaw.BillPayment
open SourceReading Procedure Merchants Lean
inductive Channel where
 | counter
 | mail
 | qualifiedCarrier
 | siteOrTelephone
 | designatedBank
 deriving DecidableEq,ToJson,FromJson,Repr
structure Remit where
 how : Channel
 actualReceiptOrAcceptance : Secured.Moment
 cancellationOrShippingDate : Option Date
 provedEarlierMail : Option Date
 verifiedSiteCompletion : Option Date
 clearance : Clearance
 redemptionUnder3707 : Bool
 properMethodAndSupportingEvidence : Bool
 ruleYear : Nat
 deriving ToJson,FromJson,Repr

-- No automatic earlier dating for §3707(a) redemptions, EFT,
-- unproved dates or dishonored paper.
def creditDate (x : Remit) (deadline nextBusiness : Date) : Except String Secured.Received := do
 let m := x.actualReceiptOrAcceptance
 if !x.properMethodAndSupportingEvidence || !m.day.valid || m.minute ≥ 1440 ||
    !deadline.valid || !nextBusiness.valid || x.ruleYear != m.day.year ||
    ![2025,2026].contains x.ruleYear ||
    ![x.cancellationOrShippingDate,x.provedEarlierMail,x.verifiedSiteCompletion].all
      (fun s => s.all fun t => t.valid && t.stamp≤m.day.stamp && t.year==x.ruleYear) then
   throw "核实实际付款时间、投递资格、证据以及 2025 或 2026 年条文。跨年投递另行核对。"
 if x.clearance == .pending then throw "纸质或电子付款的结清状态待定"
 if x.clearance == .returned then return .notByDeadline
 if x.redemptionUnder3707 then return .acceptedAt m
 match x.how with
 | .counter | .designatedBank => return .acceptedAt m
 | .siteOrTelephone =>
   let some d := x.verifiedSiteCompletion | throw "需有税务机关认可的交易完成证明"
   return .deemedDate2512 d
 | .mail | .qualifiedCarrier =>
   if x.how == .qualifiedCarrier && m.value > (Secured.Moment.mk nextBusiness 1020).value then
      return .acceptedAt m
   if x.how == .mail && civilDay m.day>civilDay deadline+30 then
      throw "邮寄迟到超过 30 日，机关可不受理"
   let mark := postage x.cancellationOrShippingDate x.provedEarlierMail
   if let some d := mark then return .deemedDate2512 d
   if x.ruleYear ≥ 2026 then return .deemedDate2512 m.day
   throw "2025 年邮戳缺失且无早寄证明。不能套用 2026 年的新增条文。"
def before2026 (t : Date) := t.valid && t.year<2026
def mailed : Article "CA:2512" :=
 ⟨direct (fun q : Remit × Date × Date => q.1.ruleYear==2026)
  (fun q => creditDate q.1 q.2.1 q.2.2)⟩
def sampleRemit (second posted : Bool) : Remit :=
 let d := Secured.dateOfDelinquency second
 ⟨.mail,⟨California.Statute.plusDays 3 d,740⟩,if posted then some d else none,
   none,none,.complete,false,true,d.year⟩
theorem fallback_changes :
 (creditDate (sampleRemit false false) ⟨2025,12,10⟩ ⟨2025,12,11⟩).isOk=false ∧
 (creditDate (sampleRemit true false) ⟨2026,4,10⟩ ⟨2026,4,13⟩).isOk=true := by decide +kernel
end TaxLaw.BillPayment
