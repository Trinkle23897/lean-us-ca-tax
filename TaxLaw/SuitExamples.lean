import TaxLaw.RefundProof
namespace TaxLaw.LiteralLaw
open Lean
-- No other question about a statute incorporated by reference can
-- be settled by this cross-reference branch.
theorem only_referral (w : Special) (s : Option Bool) (q : Where) (v : Reply) :
    consequence ⟨.named w,s,.crossReference q⟩ = .effect v ↔
      s = some true ∧ ∃ text, reference w q = some text ∧ .crossReference text = v := by
  unfold consequence; rw [complete_effect];cases w <;> rfl

open California (Date)
def april : Date := ⟨2025,4,1⟩
def october : Date := ⟨2025,10,2⟩
def grounds : GroundRecord := ⟨true,true,true,none,false,true⟩
def process : Process := ⟨true,.stateOfficer,.collect,.requiredTaxAmount,true,true,true,false⟩
def disputed (mailedFirst : Bool) (sought : Nat) : CourtSteps := {
  refundOrCredit:=true, taxpayerSuingOnRefundClaim:=true, claimantBrings:=true
  defendantOrStatutorySuccessor:=.board, claimRoutes:=[.articleAt 6901], motorArticle2:=false
  court:=⟨true,true,true,true⟩, filed:=april, brought:=october, agencyNoticeMailed:=some october
  sameDayMailBeforeAction:=mailedFirst, claimGrounds:=[1,2], suitGrounds:=[1]
  overpaymentClaimed:=150000, disallowed:=100000, recoverySought:=sought
  noPriorTimelyAction:=true, bankruptcySubstitution505:=false }
def sameDay (mailedFirst : Bool) (sought : Nat) : Challenge :=
  ⟨grounds,true,disputed mailedFirst sought,process,false,true,none,
     [⟨.useTax,1,true,true,30000⟩,⟨.salesTax,1,true,false,20000⟩],[]⟩
def assigned : Challenge := { sameDay true 100000 with byOrInNameOfAssignee:=true }
def classLacks : Challenge := { sameDay true 100000 with
  grounds:={grounds with members:= some ⟨[1,2],[1],[1,2]⟩} }
def portion (warrantDay : Nat) : InterestPiece :=
  ⟨true,70000,april,.refund ⟨2025,12,warrantDay⟩ ⟨2025,11,30⟩ .board⟩
def award : Challenge := {sameDay true 100000 with
  principalJudgment:=some 100000
  illegalCollectionPortions:=[⟨true,30000,april,.credited ⟨2025,11,24⟩⟩, portion 30]}
def presume (rule : Code) (facts : Question) : Given := ⟨rule,true,facts⟩
def missing : Given := ⟨.notice (.waiver 6901),none,.when award.steps⟩
def usMistake (misstatement : Bool) : ReturnedAmount :=
  ⟨⟨false,true,false,false,false,false,false,misstatement,⟨2023,10,1⟩⟩,
   .internalRevenueTax,false,false,100000,october⟩
def usStay : NoticeDeficiency :=
  ⟨.income,true,.districtCourt,false,false,true,april,⟨2025,6,30⟩,true,
    [1,2],[2,3],⟨2025,7,30⟩,true,false,false⟩
def residenceExample (jeopardy : Bool) : ResidenceCase :=
   ⟨{process with object:=.otherTax},true,true,true,some ⟨2025,8,1⟩,october,some ⟨2025,9,30⟩,
    .sacramento,true,true,true,true,jeopardy⟩
def filing (extra : Bool) : TaxpayerTime :=
  ⟨⟨2022,9,1⟩,october,true,false,.registeredOrCertifiedMailed ⟨2023,10,1⟩,
   if extra then some october else none,true⟩
def ftbExample : IncomeSuit :=
  ⟨{award.steps with defendantOrStatutorySuccessor:=.franchise},true,true,100000,true⟩
def estateExample : EstateCase := ⟨.federalClaims,true,true,october,
  [⟨april,250000,250000⟩,⟨⟨2026,4,1⟩,250000,0⟩],false,false,false,false,false,true,true,150000,250000,175000⟩
def pays (inside : Bool) : Representative :=
   ⟨true,[⟨1,true,true,true,inside⟩],2,false,true,true⟩
end TaxLaw.LiteralLaw
