import TaxLaw.BanksAndCommonFunds
namespace TaxLaw.FiduciaryLaw
open Lean
open Financial (Common Items)
open California (Date)

/-- One fund year. Participation is constant. Amounts include
    qualified dividends in gross ordinary income and exclude
    recoveries of basis. For withdrawal include only an actual,
    separately valued sale or exchange in the participant year. -/
structure Participant584 where
   fund : Pool
   participantYearStart : Date
   participantYearEnd : Date
   units : Nat
   totalUnits : Nat
   shortTerm : Int
   longTerm : Int
   nonCapitalGross : Nat
   allowedExcept170And172 : Nat
   qualifiedDividendSubset : Nat
   withdrawalValue : Option Nat
   basisWithdrawn : Nat
   withdrawalLong : Bool
   deriving Repr, ToJson, FromJson

def account584 (x : Participant584) : Common :=
  ⟨x.fund.bank,collective584 x.fund,x.fund.conformsToFRBorOCC,x.units,x.totalUnits,
    x.shortTerm,x.longTerm,(x.nonCapitalGross:Int)-x.allowedExcept170And172,
    x.withdrawalValue,x.basisWithdrawn,x.withdrawalLong⟩

def includes584 (x : Participant584) :=
  x.participantYearStart.valid && x.participantYearEnd.valid &&
    x.participantYearStart.stamp≤20251231 && 20251231≤x.participantYearEnd.stamp &&
    x.qualifiedDividendSubset≤x.nonCapitalGross && Financial.canShare (account584 x)

structure FundShare where
  entityTax : Nat
  corporation : Bool
  fundAdmissionOrWithdrawalGainLoss : Int
  participant : Items
  qualifiedIncluded : Int
  deriving DecidableEq, Repr, ToJson

def shares584 (x : Participant584) : Option FundShare :=
  if includes584 x then some ⟨0,false,0,Financial.passToOwner (account584 x),
       Financial.proportionate (account584 x) x.qualifiedDividendSubset⟩
  else none

def OrdinaryAndCapital (x : Participant584) (i : Items) :=
  let each := Financial.proportionate (account584 x)
  i.ordinary=each ((x.nonCapitalGross:Int)-x.allowedExcept170And172) ∧
    i.separateWithdrawal=(x.withdrawalValue.map (fun n => (n:Int)-x.basisWithdrawn)).getD 0 ∧
    i.short+i.long=each x.shortTerm+each x.longTerm+i.separateWithdrawal ∧
    (x.withdrawalLong → i.short=each x.shortTerm) ∧ (¬x.withdrawalLong → i.long=each x.longTerm)

theorem participant_pays (x : Participant584) (r : FundShare) :
  shares584 x=some r ↔ includes584 x ∧
   r.entityTax=0 ∧ ¬r.corporation ∧ r.fundAdmissionOrWithdrawalGainLoss=0 ∧
   OrdinaryAndCapital x r.participant ∧
   r.qualifiedIncluded=Financial.proportionate (account584 x) x.qualifiedDividendSubset := by
  obtain ⟨a,b,c,⟨s,l,o,w⟩,q⟩ := r
  simp [shares584,OrdinaryAndCapital,Financial.passToOwner,account584];grind

def fundQuarter : Participant584 :=
  ⟨pooledFund true,⟨2025,6,1⟩,⟨2026,5,31⟩,1,4,-800,2000,11000,3000,400,some 4250,4000,true⟩

theorem fund_year_in_owner_year :
  shares584 fundQuarter = some ⟨0,false,0,⟨-200,750,2000,250⟩,100⟩ ∧
  shares584 {fundQuarter with participantYearEnd := ⟨2025,12,30⟩} = none := by decide +kernel
end TaxLaw.FiduciaryLaw
