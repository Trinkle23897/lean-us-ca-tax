import TaxLaw.RefundTexts
namespace TaxLaw.LiteralLaw
open Lean
inductive Where where
  | generalRefunds | dutyToDefend | districtJurisdiction | certificateAndPayment
  | erroneousRefundProcedure | interest | limitation | title11 | taxableActs
  deriving DecidableEq,Repr,ToJson,FromJson
-- Only referrals as printed. A referral does not itself confer
-- jurisdiction, establish an exception, or resolve a renumbering.
def reference : Special → Where → Option (List String)
  | .civilSuit,.generalRefunds => some ["26 USC chapter 65","26 USC chapter 66"]
  | .civilSuit,.dutyToDefend => some ["28 USC 507 (as printed)"]
  | .civilSuit,.districtJurisdiction => some ["28 USC 1346"]
  | .civilSuit,.certificateAndPayment => some ["28 USC 2006"]
  | .civilSuit,.taxableActs => some ["26 USC 4963(a)-(c)"]
  | .refundVoid,.erroneousRefundProcedure => some ["26 USC 6532(b)","26 USC 7405"]
  | .governmentRecovery,.interest => some ["26 USC 6602"]
  | .governmentRecovery,.limitation => some ["26 USC 6532(b)"]
  | .federalTimes,.title11 => some ["11 USC 505(a)(2)"]
  | _,_ => none
inductive Code where
  | form (rule : FormLaw)
  | prior (rule : PriorClaimLaw)
  | litigant (rule : Litigant)
  | notice (rule : NoticeLaw)
  | silence (rule : SilentLaw)
  | allocate (rule : LevySet)
  | accrual (rule : InterestLaw)
  | prevention (rule : PreventLaw)
  | named (rule : Special)
  deriving Repr,DecidableEq,ToJson,FromJson
def Code.words : Code → List String
  | .form w => w.text | .prior w => w.text | .litigant w => w.text
  | .notice w => w.text | .silence w => w.text | .allocate w => w.text
  | .accrual w => w.text | .prevention w => w.text | .named w => w.text
inductive Question where
  | form (facts : GroundRecord)
  | claim (facts : CourtRecovery)
  | party (facts : Plaintiff)
  | when (facts : CourtSteps)
  | award (facts : Judgment)
  | interest (facts : InterestPiece)
  | process (facts : Process)
  | taxpayer (facts : TaxpayerTime)
  | thirdParty (facts : ThirdParty)
  | mistake (facts : ReturnedAmount)
  | ftbLimit (facts : FTBPeriod)
  | ftbDenial (facts : IncomeSuit)
  | deemed (facts : AppliedCredit)
  | residence (facts : ResidenceCase)
  | lawsuit (facts : USCase)
  | deficiency (facts : NoticeDeficiency)
  | excise (facts : ExciseAction)
  | installments (facts : EstateCase)
  | executor (facts : Representative)
  | rate (facts : RateInput)
  | crossReference (facts : Where)
  deriving Repr,ToJson,FromJson
inductive Reply where
  | form (order : FormDecision)
  | claim (order : Restriction)
  | party (order : Restriction)
  | notice (order : NoticeResult)
  | waiting (order : SilentResult)
  | award (order : Payment)
  | interest (order : InterestRight)
  | process (order : ReliefBar)
  | taxpayer (order : ClaimWindow)
  | thirdParty (order : LimitCheck)
  | mistake (order : ReturnedResult)
  | ftbLimit (order : LimitCheck)
  | ftbDenial (order : FTBApproval)
  | deemed (order : Option California.Date)
  | residence (order : ResidenceOrders)
  | lawsuit (order : USPartyOrders)
  | deficiency (order : StayRelief)
  | excise (order : EventResult)
  | installments (order : EstateOrder)
  | executor (order : EstateDuty)
  | rate (order : SimpleInterest)
  | crossReference (order : List String)
  deriving Repr,ToJson,DecidableEq
end TaxLaw.LiteralLaw
