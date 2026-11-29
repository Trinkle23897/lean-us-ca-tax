import TaxLaw.RevenueOffenses
namespace TaxLaw.Proceedings
open SourceReading Procedure Merchants Lean
inductive DebtState where
  | unpaid | timelyInstallments | timelyAcceptedOffer | suspended6330 | suspended6015
  | entirelySatisfied | entirelyUnenforceable
  deriving Repr,DecidableEq,ToJson,FromJson
structure IndividualDebt where
  day : Date
  assessedUnpaidEnforceableFederalDollars : Nat
  lienFiledAndAdministrativeRightsEnded : Bool
  levyMade : Bool
  conditionOnThisDebt : DebtState
  alreadyCertified : Bool
  certificationFoundErroneous : Bool
  irsAdditionalExclusionOrDeferral : Bool
  eventDateGovernsTimeAndAllDebtsAndSourcesVerified : Bool
  deriving Repr,ToJson,FromJson
def threshold2025 := 64000
def serious (x : IndividualDebt) :=
 x.assessedUnpaidEnforceableFederalDollars>threshold2025 &&
 (x.lienFiledAndAdministrativeRightsEnded || x.levyMade) && x.conditionOnThisDebt==.unpaid
def undo (x : IndividualDebt) :=
 x.alreadyCertified && (x.certificationFoundErroneous || x.conditionOnThisDebt != .unpaid)
structure Certificate where
  initialStatutoryTest : Bool
  potentialNewCertification : Bool
  notificationToReverse : Bool
  commissionerDeadlineHere : Option Date
  asSoonAsPracticable : Bool
  deriving Repr,DecidableEq,ToJson
def status (x : IndividualDebt) : Certificate :=
  let a := serious x
  let r := undo x
  let e := x.certificationFoundErroneous
  ⟨a,a && !x.irsAdditionalExclusionOrDeferral && !x.alreadyCertified,r,
     if r && !e && x.conditionOnThisDebt != .suspended6330 then some (days 30 x.day) else none,r && e⟩
def certified : Article "US:7345" :=
  ⟨direct (fun x : IndividualDebt => x.day.valid2025) status⟩
theorem reduced_only (x : IndividualDebt) (h : x.conditionOnThisDebt = .unpaid)
   (k : x.certificationFoundErroneous=false) (p : x.assessedUnpaidEnforceableFederalDollars≤64000) :
    serious x = false ∧ undo x = false := by
   simp [serious,threshold2025,undo,h,k,Nat.not_lt.mpr p]
def certificate (x : IndividualDebt) : Except String Certificate := do
  let finished := [.entirelySatisfied,.entirelyUnenforceable].contains x.conditionOnThisDebt
  if !x.day.valid2025 || !x.eventDateGovernsTimeAndAllDebtsAndSourcesVerified ||
     (x.certificationFoundErroneous && !x.alreadyCertified) ||
     finished != (x.assessedUnpaidEnforceableFederalDollars==0) then
    throw "2025 individual. Verify full scope and balance, exclusions, agency criteria and triggering date."
  return status x
def taxStatus (n : Nat) (prior : Bool) (s : DebtState) : IndividualDebt :=
  ⟨⟨2025,10,1⟩,n,true,false,s,prior,false,false,true⟩
end TaxLaw.Proceedings
