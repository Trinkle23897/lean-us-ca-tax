import TaxLaw.ExciseInterest
namespace TaxLaw.ElectronicExcise
open SourceReading Procedure Merchants Lean
def omittedOrders : Program → List Nat
 | .tobacco => [30173,30201,30221]
 | .alcohol => [32271,32291]
 | .timber => []
 | .energy => [40071,40081]
 | .phone => [41070,41080]
 | .hazard => [43201]
 | .waste => [45201]
 | .oil => [46201,46251]
 | .tank => [50113]
 | .feeCollect => [55061]
 | .diesel => [60301,60310]
 | .motor => [7660,7670]
 | .useFuel => [8776,8801]
def lateBasis (p : Program) (articleStarts : Nat) (amount : Nat) :=
 if (omittedOrders p).contains articleStarts then 0 else amount
def authenticate (fuel normalMethod writtenIRSapproval consent revoked signatureNeeded taxpayerFiling : Bool) :=
 (normalMethod || (fuel && writtenIRSapproval && consent && !revoked),signatureNeeded && taxpayerFiling && normalMethod)
def caps (who : Program) (monthly : Nat) (voluntary : Bool) (b : BankDay)
 (e : ReturnError) (amountOrder : Nat) (laterHazardous : Bool) :=
 let required := avgThreshold monthly
 let facts := {e with underEFTArticle:=true,
                      wrongMethodCents:=if required then e.wrongMethodCents else 0,
                      lateCentsExcludingDeterminations:=lateBasis who amountOrder e.lateCentsExcludingDeterminations}
 (required,deemed b,if required || voluntary then some (extra facts) else none,
   who==Program.hazard && laterHazardous)
structure Payment where
 part : Program
 ordinaryReturnVerified : Bool
 fixedDue : Date
 monthlyEstimate : Nat
 fullAmountCents : Nat
 approvedElection : Bool
 channel : Channel
 dates : BankDay
 filedOnTime : Bool
 methodReliefOnly : Bool
 allPenaltiesRelieved : Bool
 inequitable : Bool
 oneDayRequested : Bool
 holidays : List Date
 deriving ToJson,FromJson,Repr
structure Result where
 required : Bool
 paidOn : Date
 timely : Bool
 penaltyCents : Nat
 interest : Interest
 sumDueBeforePayment : Nat
 deriving ToJson,Repr,DecidableEq
def submitted (x : Payment) :=
 if x.channel==.paper then x.dates.settled else deemed x.dates
def paymentFacts (x : Payment) : Daily :=
 ⟨x.part,validChannel x.channel,false,false,false,x.allPenaltiesRelieved,
   x.oneDayRequested,x.inequitable,x.fixedDue,submitted x,x.holidays⟩
def penalty (x : Payment) :=
 if x.allPenaltiesRelieved then 0 else
 let method := avgThreshold x.monthlyEstimate && !validChannel x.channel && !x.methodReliefOnly
 remittancePenalty ⟨x.fullAmountCents,true,!x.filedOnTime,if method then x.fullAmountCents else 0,
   if (submitted x).stamp>x.fixedDue.stamp then x.fullAmountCents else 0,[]⟩
theorem ordinary_cap (x : Payment) : penalty x≤nearest x.fullAmountCents 10 := by
 unfold penalty; split
 · exact Nat.zero_le _
 · exact Nat.min_le_left _ _
def electronicBill (x : Payment) : Except String Result := do
 let b := x.dates
 let mandatory := avgThreshold x.monthlyEstimate
 if x.part==.timber || (x.part==.hazard) || !x.ordinaryReturnVerified ||
    !(mandatory || x.approvedElection) || !b.initiated.valid2025 || !b.settled.valid2025 ||
    !b.nextBankingDay.valid || b.nextBankingDay.stamp≤b.initiated.stamp ||
    b.settled.stamp<b.initiated.stamp ||
    (!validChannel x.channel && x.channel != .paper) then
   throw "Verify a single covered 2025 EFT return, next banking day, approved transfer and settlement. Review other provisions for prepayments and assessments."
 let s := paymentFacts x
 let i ← interest s x.fullAmountCents
 return ⟨mandatory, s.complete,decide (s.complete.stamp≤s.original.stamp),penalty x,i,
         x.fullAmountCents+penalty x+i.cents⟩
def channels_30192 : Article "CA:30192" :=
  ⟨Merchants.transfer.rule⟩
def channels_32262 : Article "CA:32262" :=
  ⟨channels_30192.rule⟩
def channels_40069 : Article "CA:40069" :=
  ⟨channels_30192.rule⟩
def channels_41062 : Article "CA:41062" :=
  ⟨channels_30192.rule⟩
def channels_43172 : Article "CA:43172" :=
  ⟨channels_30192.rule⟩
def channels_45162 : Article "CA:45162" :=
  ⟨channels_30192.rule⟩
def channels_46162 : Article "CA:46162" :=
  ⟨channels_30192.rule⟩
def channels_50112_9 : Article "CA:50112.9" :=
  ⟨channels_30192.rule⟩
def channels_55052 : Article "CA:55052" :=
  ⟨channels_30192.rule⟩
def channels_60252 : Article "CA:60252" :=
  ⟨channels_30192.rule⟩
def channels_7659_92 : Article "CA:7659.92" :=
  ⟨channels_30192.rule⟩
def channels_8762 : Article "CA:8762" :=
  ⟨channels_30192.rule⟩
def remit_30190 : Article "CA:30190" :=
  ⟨onFacts (fun q : Nat × Bool × BankDay × ReturnError × Nat × Bool =>
    let (monthly,approved,bank,facts,articleStart,specifiedHazard) := q
    caps .tobacco monthly approved bank facts articleStart specifiedHazard)⟩
def remit_32260 : Article "CA:32260" :=
  ⟨onFacts (fun q : Nat × Bool × BankDay × ReturnError × Nat × Bool =>
    let (monthly,approved,bank,facts,articleStart,specifiedHazard) := q
    caps .alcohol monthly approved bank facts articleStart specifiedHazard)⟩
def remit_40067 : Article "CA:40067" :=
  ⟨onFacts (fun q : Nat × Bool × BankDay × ReturnError × Nat × Bool =>
    let (monthly,approved,bank,facts,articleStart,specifiedHazard) := q
    caps .energy monthly approved bank facts articleStart specifiedHazard)⟩
def remit_41060 : Article "CA:41060" :=
  ⟨onFacts (fun q : Nat × Bool × BankDay × ReturnError × Nat × Bool =>
    let (monthly,approved,bank,facts,articleStart,specifiedHazard) := q
    caps .phone monthly approved bank facts articleStart specifiedHazard)⟩
def remit_43170 : Article "CA:43170" :=
  ⟨onFacts (fun q : Nat × Bool × BankDay × ReturnError × Nat × Bool =>
    let (monthly,approved,bank,facts,articleStart,specifiedHazard) := q
    caps .hazard monthly approved bank facts articleStart specifiedHazard)⟩
def remit_45160 : Article "CA:45160" :=
  ⟨onFacts (fun q : Nat × Bool × BankDay × ReturnError × Nat × Bool =>
    let (monthly,approved,bank,facts,articleStart,specifiedHazard) := q
    caps .waste monthly approved bank facts articleStart specifiedHazard)⟩
def remit_46160 : Article "CA:46160" :=
  ⟨onFacts (fun q : Nat × Bool × BankDay × ReturnError × Nat × Bool =>
    let (monthly,approved,bank,facts,articleStart,specifiedHazard) := q
    caps .oil monthly approved bank facts articleStart specifiedHazard)⟩
def remit_50112_7 : Article "CA:50112.7" :=
  ⟨onFacts (fun q : Nat × Bool × BankDay × ReturnError × Nat × Bool =>
    let (monthly,approved,bank,facts,articleStart,specifiedHazard) := q
    caps .tank monthly approved bank facts articleStart specifiedHazard)⟩
def remit_55050 : Article "CA:55050" :=
  ⟨onFacts (fun q : Nat × Bool × BankDay × ReturnError × Nat × Bool =>
    let (monthly,approved,bank,facts,articleStart,specifiedHazard) := q
    caps .feeCollect monthly approved bank facts articleStart specifiedHazard)⟩
def remit_60250 : Article "CA:60250" :=
  ⟨onFacts (fun q : Nat × Bool × BankDay × ReturnError × Nat × Bool =>
    let (monthly,approved,bank,facts,articleStart,specifiedHazard) := q
    caps .diesel monthly approved bank facts articleStart specifiedHazard)⟩
def remit_7659_9 : Article "CA:7659.9" :=
  ⟨onFacts (fun q : Nat × Bool × BankDay × ReturnError × Nat × Bool =>
    let (monthly,approved,bank,facts,articleStart,specifiedHazard) := q
    caps .motor monthly approved bank facts articleStart specifiedHazard)⟩
def remit_8760 : Article "CA:8760" :=
  ⟨onFacts (fun q : Nat × Bool × BankDay × ReturnError × Nat × Bool =>
    let (monthly,approved,bank,facts,articleStart,specifiedHazard) := q
    caps .useFuel monthly approved bank facts articleStart specifiedHazard)⟩
def methodRelief_41061 : Article "CA:41061" :=
  ⟨asRule (Procedure.eftPenalty "41060(e)")⟩
def eDocument_30193 : Article "CA:30193" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Bool =>
    let (accepted,writtenIRS,approvedConsent,revoked,signature,individual) := q
    authenticate false accepted writtenIRS approvedConsent revoked signature individual)⟩
def eDocument_60253 : Article "CA:60253" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Bool =>
    let (accepted,writtenIRS,approvedConsent,revoked,signature,individual) := q
    authenticate true accepted writtenIRS approvedConsent revoked signature individual)⟩
def eDocument_7659_93 : Article "CA:7659.93" :=
  ⟨eDocument_60253.rule⟩
def eDocument_43173 : Article "CA:43173" :=
  ⟨eDocument_30193.rule⟩
def eDocument_46163 : Article "CA:46163" :=
  ⟨eDocument_30193.rule⟩
def eDocument_8763 : Article "CA:8763" :=
  ⟨eDocument_30193.rule⟩
def weekend (initiatedLate settledLate askRelief : Bool) : Payment :=
 let fri := California.Date.mk 2025 10 31
 let mon := California.Date.mk 2025 11 3
 let tue := California.Date.mk 2025 11 4
 let dates : BankDay := if initiatedLate then ⟨mon,tue,tue⟩ else
    ⟨fri,mon,if settledLate then tue else mon⟩
 ⟨.phone,true,fri,2000000,3650000,false,.achPersonCredit,dates,true,false,askRelief,
    true,true,[]⟩
end TaxLaw.ElectronicExcise
