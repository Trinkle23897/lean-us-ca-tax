import TaxLaw.FederalTaxOnTires
namespace TaxLaw.RetailTransactionsLaw
open Lean
/-! IRC §§4051–4053. First retail disposition *after* production,
manufacture or importation. Resolve statutory renewal terms and the
related-party and regulatory findings before choosing a price. -/
inductive Disposition4052 where
 | sale (forResale : Bool) (intendedLeaseMonths : Option Nat)
 | grantLease (monthsIncludingRenewals : Nat)
 | use (materialOrComponentOfUsersManufacture : Bool)
 deriving Repr, ToJson, FromJson

inductive Obligor where
 | seller | lessorLongTerm | lessorShortTerm | firstUser
 deriving Repr, DecidableEq, ToJson

def taxableDisposition : Disposition4052 → Option Obligor
 | .sale resale term => if resale || term.any (· ≥ 12) then none else some .seller
 | .grantLease n => if n ≥ 12 then some .lessorLongTerm else some .lessorShortTerm
 | .use inManufacture => if inManufacture then none else some .firstUser

structure Price4052 where
 /-- Cash before retail excise taxes, delivery and exempt items. -/
 cash : Nat
 tradeIn : Nat := 0
 readyForUseCharges : Nat := 0
 salesTaxNotStatedSeparately : Nat := 0
 firstUserComponentValue : Nat := 0
 previouslyUsedComponent : Bool := false
 nonArmsLengthBelowFairMarket : Bool := false
 comparableOrConstructiveRetail : Nat := 0
 costToLessorAndAddedParts : Nat := 0
 producerImporterOrCoveredRelated : Bool := false
 regulatoryMarkupRequiredOnDealerSale : Bool := false
 specialShortTermArmLengthMinimum : Option Nat := none
 deriving Repr, ToJson, FromJson

def regularPrice (p : Price4052) :=
 p.cash + p.tradeIn + p.readyForUseCharges + p.salesTaxNotStatedSeparately +
   (if p.previouslyUsedComponent then 0 else p.firstUserComponentValue)

structure DispositionFacts where
 firstAfterProductionOrImport : Bool
 kind : Disposition4052
 article : SpecialExcise.Body
 remanufacturedTruckOrTractor : Bool
 price : Price4052
 deriving Repr, ToJson, FromJson

def payer4052 (x : DispositionFacts) :=
 if x.firstAfterProductionOrImport then taxableDisposition x.kind else none

-- Presumed percentages from IRS Publication 510, Table 6-1.
def presumed (x : DispositionFacts) :=
 if x.article == .trailer || x.remanufacturedTruckOrTractor then 0 else 4

/-- Return hundredths of one cent. The resale/lease price excludes
both separately stated state tax and the §4051 tax itself. -/
def price100 (x : DispositionFacts) (party : Obligor) : Nat :=
 let p := x.price
 let ordinary := if p.nonArmsLengthBelowFairMarket then p.comparableOrConstructiveRetail else regularPrice p
 let raised := 100 + presumed x
 match party with
 | .seller => ordinary *
    (if p.producerImporterOrCoveredRelated || p.regulatoryMarkupRequiredOnDealerSale then raised else 100)
 | .lessorLongTerm => (if p.producerImporterOrCoveredRelated
       then p.comparableOrConstructiveRetail else p.costToLessorAndAddedParts) * raised
 | .lessorShortTerm =>
     match p.specialShortTermArmLengthMinimum with
     | some price => price*100
     | none => if p.producerImporterOrCoveredRelated then p.comparableOrConstructiveRetail*100
               else p.costToLessorAndAddedParts*raised
 | .firstUser => p.comparableOrConstructiveRetail*100

def firstCharge (x : DispositionFacts) : Option (Obligor × Nat) :=
 (payer4052 x).map (fun who => (who,price100 x who))

def eventParty : Disposition4052 → Obligor → Prop
 | .sale resale term,p => p = .seller ∧ ¬resale ∧ (∀ n, term=some n → n < 12)
 | .grantLease n,p => (n ≥ 12 ∧ p = .lessorLongTerm) ∨ (n < 12 ∧ p = .lessorShortTerm)
 | .use manufacture,p => p = .firstUser ∧ ¬manufacture

theorem first_party (d : Disposition4052) (p : Obligor) :
 taxableDisposition d=some p ↔ eventParty d p := by
 cases d with
 | sale b t => cases t <;> simp [taxableDisposition,eventParty] <;> grind
 | grantLease n => simp [taxableDisposition,eventParty];grind
 | use b => simp [taxableDisposition,eventParty];grind

theorem disposition_and_base (x : DispositionFacts) (r : Option (Obligor × Nat)) :
 some (firstCharge x)=some r ↔
    ((¬x.firstAfterProductionOrImport ∨ taxableDisposition x.kind=none) ∧ r=none) ∨
    (x.firstAfterProductionOrImport ∧ ∃ p, eventParty x.kind p ∧ r=some (p,price100 x p)) := by
 simp only [← first_party]
 cases a : x.firstAfterProductionOrImport <;> cases b : taxableDisposition x.kind <;>
   simp [firstCharge,payer4052,a,b,eq_comm]

structure Repair4052 where
 describedChassisBodyOrTractor : Bool
 repairAndModificationCents : Nat
 comparableNewRetailCents : Nat
 repairedArticleWouldBeTaxableNew : Bool
 originallyTaxableNew : Bool
 deriving Repr, ToJson, FromJson

def newlyCovered (r : Repair4052) := r.repairedArticleWouldBeTaxableNew && !r.originallyTaxableNew

def repairSafe (r : Repair4052) :=
 r.describedChassisBodyOrTractor && !newlyCovered r &&
   4*r.repairAndModificationCents ≤ 3*r.comparableNewRetailCents

theorem repair_no_new_manufacture (r : Repair4052) (b : Bool) :
 some (repairSafe r)=some b ↔ (b ↔ r.describedChassisBodyOrTractor ∧
      (r.repairedArticleWouldBeTaxableNew → r.originallyTaxableNew) ∧
      100*r.repairAndModificationCents ≤ 75*r.comparableNewRetailCents) := by
 have threshold : 100*r.repairAndModificationCents ≤ 75*r.comparableNewRetailCents ↔
        4*r.repairAndModificationCents ≤ 3*r.comparableNewRetailCents := by omega
 rw [threshold]
 simp [repairSafe,newlyCovered];grind

def directTruckSale : DispositionFacts :=
 ⟨true,.sale false none,.truck,false,{cash:=9000000,tradeIn:=1000000}⟩
end TaxLaw.RetailTransactionsLaw
