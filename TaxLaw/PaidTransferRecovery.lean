import TaxLaw.ForeignEstateReturn

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open Succession
open California (Date)
namespace ExecutorFormats
deriving instance Repr, ToJson, FromJson for Succession.Discharge
end ExecutorFormats

def specialScheduleLines (e : TransferBase) : List EstimateLine :=
  let k := e.service
  let special := eligibleDeath e.citizenOrDomiciled e.optedOut k
  let (a,b,c) := match k with
    | .activeArmed act injury => (e.citizenOrDomiciled,act,injury)
    | _ => (false,false,false)
  let base := currentNetEstate e+(history2001 e).post1976TaxableNotInEstate
  let t := metTest
  [t special,t (eligibleDeath e.citizenOrDomiciled false k),t a,t (a && b),t (a && c),
   t (match k with | .specifiedVictim=>true | _=>false),
   t (match k with | .astronautOnDuty=>true | _=>false),
   installmentLine special (dutyCents base),
   taxLine special "Compute §2010 credit under the ordinary rate schedule."]

structure DeficiencyRelease where
  application : Discharge
  determinationOfNoLiability : Bool
  allExtendedUnder6166 : Bool
  agreement6324A : Bool
  unreportedGift : Option Date
  death : Date
  deriving Repr, ToJson, FromJson

namespace DeficiencyRelease
def eligibility (x : DeficiencyRelease) :=
  let p := x.application
  p.writtenApplicationComplete && p.applied.valid && p.returnFiled.valid &&
    p.assessmentEnds.valid && (p.executor || !p.nonresidentEstate)
def paid (x : DeficiencyRelease) :=
  let p := x.application
  x.eligibility && ((!p.executor && x.determinationOfNoLiability) ||
    (p.notifiedAndUndeferredPaid && (p.bondWhenRequiredOr6324A || (x.allExtendedUnder6166 && x.agreement6324A))))
def olderGift (x : DeficiencyRelease) :=
  x.death.valid && x.unreportedGift.any (fun g=>g.valid && (ISO.afterMonths g 36).stamp<x.death.stamp)
def protectedPortion (x : DeficiencyRelease) :=
  x.olderGift && x.application.executor && x.application.giftErrorGoodFaith6103eReliance
def lines (x : DeficiencyRelease) : List EstimateLine :=
  let d := x.application
  let receipt := fun (executor : Bool)=>
    let a := x.eligibility && executor==d.executor
    let due := noticeTime d
    quarterDate (a && due.isSome) (due.getD d.applied) ++
      taxLine (a && x.paid) "Discharge from personal liability for later deficiency and written receipt."
  [receipt true,receipt false,metTest (x.allExtendedUnder6166 && x.agreement6324A),
   taxLine x.protectedPortion "Personal discharge limited to omitted adjusted gift deficiency.",
   metTest x.olderGift,metTest x.unreportedGift.isSome]
end DeficiencyRelease

def missingBequest (day : Nat) : DeficiencyRelease :=
  ⟨⟨false,true,false,⟨2026,4,9⟩,⟨2026,4,9⟩,⟨2029,4,9⟩,none,false,false,true⟩,
   false,false,false,some ⟨2022,9,day⟩,⟨2025,9,15⟩⟩
theorem good_faith_over_three_years :
    (missingBequest 14).protectedPortion=true ∧ (missingBequest 15).protectedPortion=false := by decide +kernel

/-- One property, or the severable unwaived portion. For multiple
recipients this computes the aggregate right against them. -/
structure TransferCollection where
  provision : Nat
  payor : Reimbursement
  liabilityWithoutCents : Nat
  recipients : Nat
  attributableInterestPenaltyCents : Nat
  deriving Repr, ToJson, FromJson

namespace TransferCollection
def waived (x : TransferCollection) := x.provision != 2519 && x.payor.specificWaiverWillOrRevocableTrust
def enabled (x : TransferCollection) :=
  let p := x.payor
  x.recipients>0 && p.taxPaidCents>0 && !x.waived &&
    (x.provision==2044 || x.provision==2519 ||
      (x.provision==2036 && p.taxableEstate>0 && !p.qualifying664Beneficiary))
def rightCents (x : TransferCollection) :=
  if !x.enabled then 0
  else if x.provision==2036 then byRetained x.payor
  else byLifeMarital (x.provision==2044) x.waived x.payor.taxPaidCents x.liabilityWithoutCents
def charges (x : TransferCollection) := if x.rightCents>0 then x.attributableInterestPenaltyCents else 0
def qtip (x : TransferCollection) : List EstimateLine :=
  let e := x.provision==2044
  let g := x.provision==2519
  let pay := installmentLine
  [pay e x.rightCents,pay e x.payor.taxPaidCents,pay e x.liabilityWithoutCents,metTest (e && x.waived),
   pay g x.rightCents,pay g x.payor.taxPaidCents,pay g x.liabilityWithoutCents,
   numbers (x.enabled && (e || g)) x.recipients,pay (e || g) x.charges]
def retained (x : TransferCollection) : List EstimateLine :=
  let b := x.provision==2036
  [installmentLine b x.rightCents,baseLine b x.payor.valueToPerson,baseLine b x.payor.taxableEstate,
   metTest (b && x.waived),numbers (b && x.enabled) x.recipients,installmentLine b x.charges,
   metTest (b && x.payor.qualifying664Beneficiary)]
end TransferCollection

def paidByEstate (reason : Nat) : TransferCollection :=
  let d := domesticTransfer 2025 14000000
  let amount := fun (n : Nat)=>((transferBill {d with grossForTax:=n}).map (·.afterUnifiedCents)).getD 0
  ⟨reason,⟨1400000,14000000,amount 14000000,false,false,false,0,0,false⟩,amount 12600000,2,0⟩
def astronautEstate : TransferBase :=
  {domesticTransfer 2025 14000000 with service:= .astronautOnDuty}

set_option maxRecDepth 6000 in
theorem same_asset_different_recovery :
    (paidByEstate 2044).rightCents=400000 ∧ (paidByEstate 2036).rightCents=40000 ∧
    (transferBill astronautEstate).map (·.afterUnifiedCents)=some 0 := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
