import TaxLaw.PropertyInterests
import TaxLaw.AbroadPayments
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.RealEstateLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open Withheld (Payment Recipient)
open International (Passive Lender SeaReceipt)
deriving instance Repr, ToJson, FromJson for SeaReceipt

inductive SourcePayment where
 | withheld (q : Payment)
 | islands (virginIslandTaxSourceQualifiedRecipient : Bool) (withholdingBP localTaxOnItemBP : Nat)
 | interest (foreignCorporation : Bool) (loan : Lender) (usAmount : Nat)
 | transport (q : SeaReceipt)
 deriving Repr, ToJson, FromJson

inductive ReceiptResult where
 | elsewhere
 | collectFromSource (rateBP cents : Nat)
 | virginIslandsMaximum (bp : Nat)
 | registeredDebt (portfolio : Bool) (taxCents withholdingCents : Nat)
 | transportation (businessIncome : Nat) (exclusiveGrossTaxCents : Nat)
 deriving Repr, ToJson, DecidableEq

def payeeSection : Recipient → String
 | .nonresidentIndividual | .foreignPartnership => "US:1441"
 | .foreignCompany | .possession881bException | .puertoRicoEligibleDividend => "US:1442"
 | .exemptSubject511 | .foundation4948a => "US:1443"

-- U.S.-source interest, ordinary unreduced rate, no ECI.
-- Complete documents and reliable information for both tests.
def debtReceipt (company : Bool) (x : Lender) (amount : Nat) :=
  let free := International.portfolio x company
  let item : Passive := ⟨.portfolioTest x,amount,3000⟩
  let payee := if company then Recipient.foreignCompany else .nonresidentIndividual
  let payment : Payment := ⟨payee,.portfolioInterest (!free),true,amount,false,false,false,none⟩
  ReceiptResult.registeredDebt free (International.taxNEC item company 0)
                              (Withheld.chapterThree payment)

def foreignSourceRule : String → SourcePayment → Option (Resolution ReceiptResult)
 | k,.withheld q => do
   guard (k==payeeSection q.payee)
   return .onlyWhen true .elsewhere (.collectFromSource (Withheld.thirdRate q) (Withheld.chapterThree q))
 | "US:1444",.islands covered otherwise tax =>
   some (.onlyWhen covered .elsewhere (.virginIslandsMaximum (min otherwise tax)))
 | k,.interest company q amount => do
   guard (q.largestEffectiveShare.valid)
   let law := if company then ["US:881","US:1442"] else ["US:871","US:1441"]
   guard (law.contains k)
   return .onlyWhen true .elsewhere (debtReceipt company q amount)
 | "US:887",.transport q =>
   some (.onlyWhen true .elsewhere
          (.transportation (International.specialTransport q).1 (International.specialTransport q).2))
 | _,_ => none

theorem shipping_paths_separate (q : SeaReceipt) :
    (International.specialTransport q).1 = 0 ∨ (International.specialTransport q).2 = 0 :=
    International.no_two_routes q

theorem portfolio_consequences (corporation : Bool) (q : Lender) (amount : Nat)
   (allowed : International.portfolio q corporation) :
   debtReceipt corporation q amount = .registeredDebt true 0 0 := by
  simp [debtReceipt,International.taxNEC,International.amountNEC,International.fdapBasis,allowed,
   Withheld.chapterThree,Withheld.cents,Withheld.thirdRate,Withheld.standardRate,Withheld.categorical]

def tenPercentInvestor (company : Bool) (bp : Nat) : SourcePayment :=
 .interest company ⟨true,false,⟨bp,10000⟩,false,false,false⟩ 32000

def usCharityPayment : SourcePayment :=
 .withheld ⟨.foundation4948a,.otherEnumerated,true,80000,false,false,true,none⟩

theorem investor_limit :
   resolve (foreignSourceRule "US:881") (tenPercentInvestor true 999)=some (.registeredDebt true 0 0) ∧
   resolve (foreignSourceRule "US:881") (tenPercentInvestor true 1000)=
      some (.registeredDebt false 960000 960000) := by decide +kernel

theorem outbound_rules (k : String) (x : SourcePayment) (v : ReceiptResult) :
    resolve (foreignSourceRule k) x=some v ↔ permits (foreignSourceRule k) x v :=
  prescribed_effect (foreignSourceRule k) x v
end TaxLaw.RealEstateLaw
