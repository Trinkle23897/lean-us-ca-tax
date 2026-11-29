import TaxLaw.ReliefAcrossActs
import TaxLaw.SpecialLoss
import TaxLaw.LossReading
import TaxLaw.CompanyHistory
namespace TaxLaw.CarryLaw
open Lean
open Capital Periods
/-- §1211 counts only losses and gains from sales or exchanges of
 capital assets. Amounts admitted under the other recognition rules. -/
structure Exchanges where
 corporation : Bool
 marriedSeparate : Bool
 recognizedGains : Nat
 recognizedLosses : Nat
 deriving ToJson,FromJson,Repr
def allowedLoss (x : Exchanges) :=
 History.deductible x.corporation x.marriedSeparate x.recognizedGains x.recognizedLosses
def LossCeiling (x : Exchanges) (d : Nat) :=
 let g:=x.recognizedGains
 let l:=x.recognizedLosses
 (l≤g → d=l) ∧ (g<l → x.corporation → d=g) ∧
 (g<l → ¬x.corporation → d=g + min (l-g) (if x.marriedSeparate then 1500 else 3000))
theorem all_exchanges (x : Exchanges) (d : Nat) :
 some (allowedLoss x)=some d ↔ LossCeiling x d := by
 simp only [allowedLoss,History.deductible,LossCeiling,Option.some.injEq]
 cases x.corporation <;> cases x.marriedSeparate <;>simp <;> omega
/-- Cross-year use of a capital loss in the general corporate rule.
 The three earlier columns must exclude this and later losses. -/
def CorporationCase (ca : Bool) (x : CompanyLoss) (a : CompanyEffect) :=
 let f:=min (ownLoss x) (x.foreignLosses.map expropriated).sum
 let prior:=absorb (x.earlier.map (backRoom ca)) (ownLoss x-f)
 let next:Tranches:=⟨ownLoss x-f-prior.sum,f⟩
 (ownLoss x=0 ∧ a=.none) ∨
 (ownLoss x>0 ∧ x.kind=.ric ∧
    a=.firstDay (History.unabsorbed ⟨x.gainsIncludingOrdinaryCarry.short+x.included1212a1,
                                       x.gainsIncludingOrdinaryCarry.long⟩)) ∨
 (ownLoss x>0 ∧ x.kind≠.ric ∧ a=.carryYears ⟨prior,next⟩ (forward 1 next x.later))
theorem corporate_periods (ca : Bool) (x : CompanyLoss) (v : CompanyEffect) :
 some (company ca x)=some v ↔ CorporationCase ca x v := by
 unfold CorporationCase company standardCompany scheduled ricFirstDay
 simp only [Option.some.injEq]
 grind
theorem foreign_only (x : Taken) (a : Nat) :
 some (expropriated x)=some a ↔
 (x.foreignGovernmentOrInstrumentality ∧ x.byTaking ∧
   a=x.directLossIncluded+x.worthlessSecuritiesLoss165g1Included) ∨
 (¬(x.foreignGovernmentOrInstrumentality ∧ x.byTaking) ∧ a=0) := by
 simp [expropriated];grind

/-- Use fifths throughout. Treat carried losses as gains of the
 corresponding character only when computing the forward balance. -/
def OldAndNew (ca : Bool) (x : PersonLoss) (e : PersonEffect) :=
 let prev:=x.earlier.map contractRoom
 let old:=if ¬ca ∧ ¬x.estateOrTrust ∧ x.elected ∧ 0<limitBack x
          then absorb prev (limitBack x) else ⟨0,0,0⟩
 let deemed:=History.absorbed x.filing x.g (x.incomeBeforeFloor+x.deduction151OrInLieu)
 e.backDollars=old ∧ e.backFifths=old.map fractions ∧
 e.nextFifths=History.unabsorbed ⟨5*(x.g.short+deemed)+2*old.sum,5*x.g.long+3*old.sum⟩
theorem prior_and_later (ca : Bool) (x : PersonLoss) (e : PersonEffect) :
 some (person ca x)=some e ↔ OldAndNew ca x e := by
 cases e
 simp only [OldAndNew,person,backAllowed,elected,afterCarryback,
            PersonLoss.basis,fractions,Option.some.injEq]
 grind
def contractTag (x : PersonLoss × Nat × Nat) :=
 LossReading.attribution ⟨x.1,x.2.1,x.2.2⟩ (person false x.1)
theorem remaining_contract (x : PersonLoss × Nat × Nat) (v : Nat × Nat) :
 contractTag x=some v ↔
 (x.1.estateOrTrust ∧ v=(0,0)) ∨
 (¬x.1.estateOrTrust ∧ v=x.2 ∧ v.1≤(person false x.1).nextFifths.short.toNat ∧
                                 v.2≤(person false x.1).nextFifths.long.toNat) := by
 simp only [contractTag,LossReading.attribution];grind
theorem personal_bar (x : PersonLoss) :
 (person true x).backDollars.sum=0 ∧
 (person true x).nextFifths.short+(person true x).nextFifths.long=
  5*((nextYear x).short+(nextYear x).long) := by
 have z:=barred true x (by simp)
 have e:=no_duplicate_loss true x
 dsimp only at e
 exact ⟨z,by omega⟩
deriving instance ToJson,FromJson,Repr for LossReading.Provision
theorem chapter_disapplies (z : LossReading.Provision) (v : Bool) :
 some (LossReading.excluded z)=some v ↔
 (v=true ↔ z=.a1A ∨ z=.a4 ∨ z=.b ∨ z=.c) := by
 cases z <;> simp [LossReading.excluded]
def firmCapital (kind : CompanyKind) : CompanyLoss :=
 ⟨kind,⟨-30000,-8000⟩,2500,[⟨true,true,8000,1700⟩],
  ⟨⟨.ordinary,5000,400⟩,⟨.ric,2000,2000⟩,⟨.ordinary,21000,5000⟩⟩,
   [⟨21000,some 200⟩,⟨0,none⟩,⟨0,none⟩,⟨0,none⟩,⟨500,none⟩,⟨3400,none⟩]⟩
end TaxLaw.CarryLaw
