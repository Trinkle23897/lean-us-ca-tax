import TaxLaw.InsuranceAndExemptMembers
namespace TaxLaw.CompanyGroupLaw
open Lean
open California (Date)
open Elections (Member toGroup)

structure DualSource where
  loss : Nat
  domestic : Bool
  foreignWorldwideOrResidenceTax : Bool
  separateUnitUnderRegulations : Bool
  nonForeignOffsetException : Bool
  sameLossOwner : Bool
  deriving Repr,ToJson,FromJson

def crossLoss (p : DualSource) :=
  let limited := p.domestic && (p.foreignWorldwideOrResidenceTax || p.separateUnitUnderRegulations)
  let m : Member := ⟨0,0,0,.currentLiabilityDeductible,limited,p.nonForeignOffsetException⟩
  let available := if p.sameLossOwner then p.loss else (-(toGroup m (-(p.loss:Int)))).toNat
  (available,p.loss-available)

def protectedLoss (p : DualSource) :=
  p.domestic ∧ (p.foreignWorldwideOrResidenceTax ∨ p.separateUnitUnderRegulations) ∧
  ¬p.nonForeignOffsetException ∧ ¬p.sameLossOwner
  deriving Decidable

theorem carryover_or_current_loss (p : DualSource) (v : Nat × Nat) :
   some (crossLoss p)=some v ↔
     v.1+v.2=p.loss ∧ v.2=(if protectedLoss p then p.loss else 0) := by
  obtain ⟨a,b⟩ := v
  simp [crossLoss,toGroup,Elections.noCross,protectedLoss];grind

/-- Nonlife net losses, after nonlife absorption and carryback.
    Entries are classified by duration of affiliation in the loss year.
    Money in the result is in cents for dollar-valued inputs. -/
structure LifePool where
  mixedElection : Bool
  nonlifeLossAfterAbsorption : List (Nat × Nat)
  lifeTaxableIncome : Nat
  deriving Repr,ToJson,FromJson

def divideLoss (x : LifePool) (qualified : Bool) :=
   (x.nonlifeLossAfterAbsorption.map fun p => if decide (p.1≥6)==qualified then p.2 else 0).sum

def lifeOffset (x : LifePool) :=
   if !x.mixedElection || x.nonlifeLossAfterAbsorption.any (fun p => p.1==0) then none else
   let n := divideLoss x true
   let now := 35*min n x.lifeTaxableIncome
   some (now,100*n-now,100*divideLoss x false)

theorem after_fifth_year (x : LifePool) (v : Nat × Nat × Nat) :
   lifeOffset x=some v ↔ x.mixedElection ∧ (∀ p ∈ x.nonlifeLossAfterAbsorption, 0<p.1) ∧
     v.1=min (35*divideLoss x true) (35*x.lifeTaxableIncome) ∧
     v.1+v.2.1=100*divideLoss x true ∧ v.2.2=100*divideLoss x false := by
   obtain ⟨a,b,c⟩ := v
   simp [lifeOffset,Nat.pos_iff_ne_zero];grind

inductive LossItem where
  | nol172 | capital1212 | partIV | section34 | other
  deriving Repr,ToJson,FromJson,DecidableEq

structure PreferredPayment where
  stock : ClassLot
  issued : Date
  holderOutsideGroup : Bool
  dividend : Nat
  deriving Repr,ToJson,FromJson

def protectedDividend (p : PreferredPayment) :=
  if ignoredClass p.stock && p.issued.stamp>19891117 && p.holderOutsideGroup then p.dividend else 0

structure SubsidiaryIncome where
  groupFilingAndNotCommonParent : Bool
  separateBeforeCapital1231AndCarry : Int
  capitalAnd1231 : Int
  regulatoryAdjustments : Int
  payments : List PreferredPayment
  fromAnotherMember : Bool
  currentOrCarry : LossItem
  deriving Repr,ToJson,FromJson

def separateTaxBase (x : SubsidiaryIncome) :=
  (x.separateBeforeCapital1231AndCarry+x.capitalAnd1231+x.regulatoryAdjustments).toNat

def guardIncome (x : SubsidiaryIncome) :=
   if !(x.payments.all fun p => p.issued.valid && validLot p.stock) then none else
   let portion := if x.groupFilingAndNotCommonParent
     then min (separateTaxBase x) (x.payments.map protectedDividend).sum else 0
   some (portion,
     if x.fromAnotherMember && (x.currentOrCarry==.nol172 || x.currentOrCarry==.capital1212) then portion else 0,
     if x.fromAnotherMember && x.currentOrCarry==.partIV then portion else 0)

theorem protected_preferred_dividends (x : SubsidiaryIncome) (v : Nat × Nat × Nat) :
    guardIncome x=some v ↔
    (∀ p∈x.payments,p.issued.valid ∧ validLot p.stock) ∧
    v.1=(if x.groupFilingAndNotCommonParent
         then min (x.payments.map protectedDividend).sum (separateTaxBase x) else 0) ∧
    v.2.1=(if x.fromAnotherMember ∧ (x.currentOrCarry=.nol172 ∨ x.currentOrCarry=.capital1212)
             then v.1 else 0) ∧
    v.2.2=(if x.fromAnotherMember ∧ x.currentOrCarry=.partIV then v.1 else 0) := by
   obtain ⟨a,b,c⟩ := v
   simp [guardIncome,Nat.min_comm];grind

def preferred (item : LossItem) : SubsidiaryIncome :=
   ⟨true,80000,-12000,0,[⟨⟨⟨0,0⟩,⟨0,100⟩,true,true,true,false⟩,⟨1989,11,18⟩,true,17000⟩],true,item⟩
end TaxLaw.CompanyGroupLaw
