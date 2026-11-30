import TaxLaw.TaxableRemainder
namespace TaxLaw.SaleExemptionsLaw
open Lean
open Products California
deriving instance Repr,ToJson,FromJson for Fixed
/-! Statutory reductions for each enactment. The 1989 relief
uses a fraction of the tax itself. The 1991 and 1993 amounts
use points of rate applied to the base. -/
inductive ContractKind where
 | tppBoundAtFixedPrice
 | materialsOrFixturesFixedConstruction
 | otherSuppliesFixedConstruction
 | leaseContinuingSaleOrPurchase
 deriving Repr,ToJson,FromJson,DecidableEq

inductive Increase where
 | quake | july1991 | july1993
 deriving DecidableEq

structure ContractInvoice where
 facts : Fixed
 item : ContractKind
 unconditionalTerminationOnNotice : Bool
 amountOfPartTaxCents : Nat
 deriving Repr,ToJson,FromJson

def closingDate : Increase → Nat
 | .quake => 19891107
 | .july1991 => 19910715
 | .july1993 => 19930701

def increaseActive (law : Increase) (x : Fixed) :=
 match law with
 | .quake => 19891201≤x.atDate && x.atDate≤19901231
 | .july1991 => 19910715≤x.atDate
 | .july1993 => 19930701≤x.atDate && x.still6051_6

def canExit (law : Increase) (c : ContractInvoice) :=
 c.unconditionalTerminationOnNotice ||
   ((law == .quake || c.item != .leaseContinuingSaleOrPurchase) && c.facts.terminableOnNotice)
def boundGoods (law : Increase) (c : ContractInvoice) :=
 if law == .quake then c.item != .tppBoundAtFixedPrice
 else c.item != .otherSuppliesFixedConstruction
def obligation (law : Increase) (c : ContractInvoice) :=
 boundGoods law c && locked {c.facts with terminableOnNotice:=canExit law c} (closingDate law)

inductive ContractRelief where
 | taxShare (numeratorCents denominator : Nat)
 | rateReductionPPM (ordinary formerExemptCategory : Nat)
 | denied
 deriving DecidableEq,Repr,ToJson

def components (law : Increase) (c : ContractInvoice) : ContractRelief :=
 match law with
 | .quake => .taxShare c.amountOfPartTaxCents 20
 | .july1991 => .rateReductionPPM (rates91 c.facts).1 (rates91 c.facts).2
 | .july1993 => .rateReductionPPM 5000 0

def byContract (law : Increase) (c : ContractInvoice) :=
 if increaseActive law c.facts && obligation law c then components law c else .denied

theorem locked_price (law : Increase) (c : ContractInvoice) (v : ContractRelief) :
 some (byContract law c)=some v ↔
 v=(if increaseActive law c.facts ∧ c.facts.contractDate<closingDate law ∧
         boundGoods law c ∧ c.facts.enumeratedContractObligation ∧ ¬canExit law c
    then components law c else .denied) := by
 simp [byContract,obligation,locked];grind

def contractSample (stamp : Nat) : ContractInvoice :=
 ⟨⟨19891031,stamp,true,false,true,false,true,false,0⟩,.materialsOrFixturesFixedConstruction,false,24000⟩

theorem old_contract_switches :
 byContract .quake (contractSample 19901231)=.taxShare 24000 20 ∧
 byContract .quake (contractSample 19910101)=.denied ∧
 byContract .july1991 (contractSample 19940719)=.rateReductionPPM 7500 0 ∧
 byContract .july1993 (contractSample 19930701)=.rateReductionPPM 5000 0 := by decide +kernel
end TaxLaw.SaleExemptionsLaw
