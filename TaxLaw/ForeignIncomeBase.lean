import TaxLaw.RealtyElection
namespace TaxLaw.EnterpriseLaw
open Lean
structure Income882 where
   foreignCorporation : Bool
   engagedInUSTradeOrTreatedAsSuch : Bool
   connectedBeforeElectionAndInterest : Nat
   assets : ForeignAssets
   otherNonconnectedUSSource : Nat
   otherNonconnectedForeignSource : Nat
   ordinaryRegimePositiveItemsClassifiedIncluding897NoTreatyOverrides : Bool
   deriving Repr,ToJson,FromJson
structure Split where
  electionEffective : Bool
  grossDefaultRuleB : Nat
  grossFor11Or55Or59A : Option Nat
  nonconnectedUS : Nat
  deriving DecidableEq,Repr,ToJson
def resolvedIncome (x : Income882) :=
     x.ordinaryRegimePositiveItemsClassifiedIncluding897NoTreatyOverrides &&
     (x.engagedInUSTradeOrTreatedAsSuch || x.connectedBeforeElectionAndInterest == 0)
def sourceTotal (x : Income882) :=
   x.connectedBeforeElectionAndInterest + x.assets.otherwiseNonECIUnitedStatesRealty +
   x.assets.nonportfolioUSObligationInterestNotAlreadyConnected + x.otherNonconnectedUSSource
def partition (x : Income882) : Split :=
   let special := specialECI x.assets
   let ordinary := x.connectedBeforeElectionAndInterest
   ⟨convertIncome x.assets,sourceTotal x,
     if x.engagedInUSTradeOrTreatedAsSuch || special > 0 then some (ordinary+special) else none,
     sourceTotal x-(ordinary+special)⟩
def PartitionRule (x : Income882) (o : Split) :=
    let a := x.assets
    (o.electionEffective ↔ On a.election (decide (0 < a.otherwiseNonECIUnitedStatesRealty))) ∧
    o.grossDefaultRuleB = sourceTotal x ∧
    let net := (if o.electionEffective then a.otherwiseNonECIUnitedStatesRealty else 0) +
       (if a.createdInOrUnderLawOfPossession ∧ a.conductsBankingInPossession
         then a.nonportfolioUSObligationInterestNotAlreadyConnected else 0)
    o.nonconnectedUS + net + x.connectedBeforeElectionAndInterest = o.grossDefaultRuleB ∧
     ((x.engagedInUSTradeOrTreatedAsSuch ∨ net > 0) ↔ o.grossFor11Or55Or59A.isSome) ∧
     (∀ b, o.grossFor11Or55Or59A = some b → b = net+x.connectedBeforeElectionAndInterest)
theorem federal_base (x : Income882) (o : Split) :
   partition x = o ↔ PartitionRule x o := by
  have mx : x.connectedBeforeElectionAndInterest + specialECI x.assets ≤ sourceTotal x := by
    unfold specialECI sourceTotal;grind
  have p := (all_or_nothing x.assets _ _).1 ⟨rfl,rfl⟩
  obtain ⟨a,b,c,d⟩ := o
  unfold partition PartitionRule
  cases c <;> simp <;> grind
theorem foreign_nonconnected_ignored (x : Income882) (d : Nat) :
    partition {x with otherNonconnectedForeignSource := d} = partition x := rfl
structure Benefits where
    trueAccurateFiledAsRequiredWithAllInformation : Bool
    allowableUnderRegulationsConnectedDeductions : Nat
    allowable170RegardlessOfConnection : Nat
    excludedUnconnectedDeductions : Nat
    allowableUnder906 : Nat
    foreign901DisallowedBy906 : Nat
    allowable33 : Nat
    allowable34 : Nat
    otherAllowedCredits : Nat
    deriving Repr,ToJson,FromJson
def deductions (d : Benefits) := if d.trueAccurateFiledAsRequiredWithAllInformation then
    d.allowableUnderRegulationsConnectedDeductions+d.allowable170RegardlessOfConnection else 0
def usable (d : Benefits) := d.allowable33+d.allowable34+
    if d.trueAccurateFiledAsRequiredWithAllInformation then d.otherAllowedCredits+d.allowableUnder906 else 0
theorem missing_return (d : Benefits) (h : ¬d.trueAccurateFiledAsRequiredWithAllInformation) :
   deductions d = 0 ∧ usable d = d.allowable33+d.allowable34 := by simp [deductions,usable,h]
theorem foreign_tax_credit_limited (d : Benefits) (all n : Nat) :
   usable {d with foreign901DisallowedBy906 := all} = usable d ∧
   deductions {d with excludedUnconnectedDeductions := n} = deductions d := ⟨rfl,rfl⟩
end TaxLaw.EnterpriseLaw
