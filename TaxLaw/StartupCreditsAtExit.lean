import TaxLaw.EdgeDividendsAndLocation
import TaxLaw.Revivor
namespace TaxLaw.CompanyGroupLaw
open Lean
open CompanyLife (FirstYear Claim openClaim inTime lastDay transferCredits excess)
open California (Date)
deriving instance Repr,ToJson,FromJson for FirstYear, Claim

def earnedExcess (a : FirstYear) : Nat :=
   if a.ftbSatisfiedWithEvidence ∧ a.firstFullBusinessYearMeasuredAgain ∧
      a.commencing23222through24 then a.taxPaid-(a.minimum+a.allowedBefore) else 0

theorem no_reuse_or_unsupported_payment (x : FirstYear) (v : Nat) :
   some (excess x)=some v ↔ v=earnedExcess x := by
   simp [excess,earnedExcess];grind

def rightBeforeBar (x : Claim) :=
   let d := max x.chapter22LastDay.stamp (Procedure.months x.lastReturnDay 48).stamp
   x.dissolvedOrWithdrew ∧ ¬x.continuousFourYearSuspensionSince1975 ∧
    (x.grant.stamp≤d ∨ ∃ p,x.claim=some p ∧ p.stamp≤d)

theorem preserved_claim (x : Claim) :
   openClaim x ↔ rightBeforeBar x := by
   cases h : x.claim <;> simp [rightBeforeBar,openClaim,inTime,lastDay,h,Nat.max_comm]

/-- Computed credit before any limitation by available terminal
    tax. Each identified tax year belongs to one claim only, including
    a transferee who was itself a transferor. -/
structure TaxPayments where
   info : Claim
   ownYearID : Nat
   priorYearIDs : List Nat
   deriving Repr,ToJson,FromJson

def accountsResolved (x : TaxPayments) :=
  let p := x.info
  p.lastReturnDay.valid && p.chapter22LastDay.valid && p.grant.valid &&
  p.claim.all (fun d => d.valid && d.stamp≤p.grant.stamp) &&
  x.priorYearIDs.length==p.distinctPriorTransferors.length &&
  decide (x.ownYearID::x.priorYearIDs).Nodup

structure ExitCredit where
   lastDayOrTimelyClaim : Nat
   claimOpen : Bool
   personalCredit : Nat
   transferorCredits : Nat
   total : Nat
   deriving Repr,ToJson,DecidableEq

def offsetOnEnding (x : TaxPayments) : Option ExitCredit :=
   if !accountsResolved x then none else
   let p := x.info
   let allowed := openClaim p
   let self := if allowed then excess p.self else 0
   let extra := if allowed && p.qualifyingReorganization then transferCredits p else 0
   some ⟨lastDay p,allowed,self,extra,self+extra⟩

theorem additive_exit_claim (x : TaxPayments) (v : ExitCredit) :
   offsetOnEnding x=some v ↔ accountsResolved x ∧
    v.lastDayOrTimelyClaim=lastDay x.info ∧ (v.claimOpen ↔ rightBeforeBar x.info) ∧
    v.personalCredit=(if v.claimOpen then earnedExcess x.info.self else 0) ∧
    v.transferorCredits=(if v.claimOpen ∧ x.info.qualifyingReorganization
       then (x.info.distinctPriorTransferors.map earnedExcess).sum else 0) ∧
    v.total=v.personalCredit+v.transferorCredits := by
  have e : excess=earnedExcess := funext fun n => (no_reuse_or_unsupported_payment n _).mp rfl
  cases v with
  | mk d b s p t =>
    simp [offsetOnEnding,transferCredits,e,←preserved_claim]
    grind

structure UnionFormation where
   year : Nat
   creditUnionOrganizesOrQualifies : Bool
   classOrIndividualExemptOrWaived : Bool
   deriving Repr,ToJson,FromJson

/-- None means the provision is outside its operative scope.
    Pair = required certification, remittance via Secretary of State. -/
def payAtFormation (x : UnionFormation) : Option (Bool × Nat) :=
   if x.year<2001 || !x.creditUnionOrganizesOrQualifies then none
   else if x.classOrIndividualExemptOrWaived then some (true,0) else some (false,25)

theorem union_payment (x : UnionFormation) (v : Option (Bool × Nat)) :
  some (payAtFormation x)=some v ↔
    ((x.year<2001 ∨ ¬x.creditUnionOrganizesOrQualifies) ∧ v=none) ∨
    (x.year≥2001 ∧ x.creditUnionOrganizesOrQualifies ∧
      ((x.classOrIndividualExemptOrWaived ∧ v=some (true,0)) ∨
       (¬x.classOrIndividualExemptOrWaived ∧ v=some (false,25)))) := by
   simp [payAtFormation];grind

def creditWhenClosed (filed : Nat) : TaxPayments :=
   let self : FirstYear := ⟨true,true,1200,200,800,true⟩
   let p : Claim := ⟨true,⟨2021,4,15⟩,⟨2025,5,1⟩,some ⟨2025,5,filed⟩,⟨2026,1,2⟩,
       false,self,true,[{self with allowedBefore:=100}]⟩
   ⟨p,81,[62]⟩
end TaxLaw.CompanyGroupLaw
