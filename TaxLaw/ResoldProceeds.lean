import TaxLaw.ExciseExecution
namespace TaxLaw.ExciseSecurity
open SourceReading Procedure Merchants Lean
structure Invoice where
 proceeds : Nat
 expenses : Nat
 allSupplierDues : Nat
 deriving Repr,FromJson,ToJson
structure Split where
 costsPaid : Nat
 supplierDebtPaid : Nat
 toGeneralFund : Nat
 deriving Repr,DecidableEq,ToJson
def resale (i : Invoice) : Split :=
 let left := i.proceeds-i.expenses
 ⟨min i.proceeds i.expenses,min left i.allSupplierDues,left-i.allSupplierDues⟩
theorem every_cent (i : Invoice) :
 (resale i).costsPaid+(resale i).supplierDebtPaid+(resale i).toGeneralFund=i.proceeds := by
 unfold resale; dsimp; omega
theorem no_jump (i : Invoice) (h : (resale i).toGeneralFund > 0) :
 (resale i).costsPaid=i.expenses ∧ (resale i).supplierDebtPaid=i.allSupplierDues := by
 unfold resale at *; dsimp at *; omega
def firstSaleTo (supplier rail : Bool) (s : Surplus) :=
 if s.proceeds ≤ s.allDue then none else
 let who := if s.interestOrLienNotifiedBeforeSale && !supplier then "pendingCourt"
   else if !s.receiptUnavailable then "debtor"
   else if rail then "treasurerInTrust" else if supplier then "unclaimedTrust" else "controllerInTrust"
 some (s.proceeds-s.allDue,who)
def notice10 (deliveredToAll sufficientContents : Bool) (notice sale : Nat) :=
 deliveredToAll && sufficientContents && notice + 10 ≤ sale
def publicNotice_11512 : Article "CA:11512" :=
  ⟨Merchants.announced.rule⟩
def publicNotice_30356 : Article "CA:30356" :=
  ⟨publicNotice_11512.rule⟩
def publicNotice_32372 : Article "CA:32372" :=
  ⟨publicNotice_11512.rule⟩
def publicNotice_38552 : Article "CA:38552" :=
  ⟨publicNotice_11512.rule⟩
def publicNotice_43432 : Article "CA:43432" :=
  ⟨publicNotice_11512.rule⟩
def publicNotice_45552 : Article "CA:45552" :=
  ⟨publicNotice_11512.rule⟩
def publicNotice_50129 : Article "CA:50129" :=
  ⟨publicNotice_11512.rule⟩
def publicNotice_55182 : Article "CA:55182" :=
  ⟨publicNotice_11512.rule⟩
def publicNotice_60462 : Article "CA:60462" :=
  ⟨publicNotice_11512.rule⟩
def publicNotice_7892 : Article "CA:7892" :=
  ⟨publicNotice_11512.rule⟩
def publicNotice_9012 : Article "CA:9012" :=
  ⟨publicNotice_11512.rule⟩
def publicNotice_46442 : Article "CA:46442" :=
  ⟨publicNotice_11512.rule⟩
def privateNotice_60462_6 : Article "CA:60462.6" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Nat × Bool =>
    let (mailedToAll,properTenDayWarning,notice,sale,paidWithinTen) := q
    notice10 mailedToAll properTenDayWarning notice sale && !paidWithinTen)⟩
def privateNotice_9012_6 : Article "CA:9012.6" :=
  ⟨privateNotice_60462_6.rule⟩
def convey_32373 : Article "CA:32373" :=
  ⟨Merchants.title.rule⟩
def convey_43433 : Article "CA:43433" :=
  ⟨convey_32373.rule⟩
def convey_45553 : Article "CA:45553" :=
  ⟨convey_32373.rule⟩
def convey_46443 : Article "CA:46443" :=
  ⟨convey_32373.rule⟩
def convey_55183 : Article "CA:55183" :=
  ⟨convey_32373.rule⟩
def convey_11513 : Article "CA:11513" :=
  ⟨convey_32373.rule⟩
def convey_38553 : Article "CA:38553" :=
  ⟨convey_32373.rule⟩
def convey_50130 : Article "CA:50130" :=
  ⟨convey_32373.rule⟩
def vest_30357 : Article "CA:30357" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (lawfulSale,real) := q
    if lawfulSale then some (instrument real,"Title to purchaser. Unsold at debtor risk.") else none)⟩
def vest_60463 : Article "CA:60463" :=
  ⟨vest_30357.rule⟩
def vest_9013 : Article "CA:9013" :=
  ⟨vest_30357.rule⟩
def vest_7893 : Article "CA:7893" :=
  ⟨vest_30357.rule⟩
def extra_11514 : Article "CA:11514" :=
  ⟨onFacts (firstSaleTo false true)⟩
def extra_32374 : Article "CA:32374" :=
  ⟨onFacts (firstSaleTo false false)⟩
def extra_38554 : Article "CA:38554" :=
  ⟨extra_32374.rule⟩
def extra_43434 : Article "CA:43434" :=
  ⟨extra_32374.rule⟩
def extra_46444 : Article "CA:46444" :=
  ⟨extra_32374.rule⟩
def extra_7895 : Article "CA:7895" :=
  ⟨onFacts (firstSaleTo true false)⟩
def extra_30358 : Article "CA:30358" :=
  ⟨extra_32374.rule⟩
def extra_60464 : Article "CA:60464" :=
  ⟨extra_32374.rule⟩
def extra_9014 : Article "CA:9014" :=
  ⟨extra_32374.rule⟩
def extra_45554 : Article "CA:45554" :=
  ⟨extra_32374.rule⟩
def extra_55184 : Article "CA:55184" :=
  ⟨extra_32374.rule⟩
def extra_50131 : Article "CA:50131" :=
  ⟨extra_32374.rule⟩
def bid_7894 : Article "CA:7894" :=
  ⟨direct (fun controller : Bool => controller) (fun _ => "May bid at the sale")⟩
def securityDeposit_7916 : Article "CA:7916" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Option Nat =>
    let (certifiedDebt,available,salePrice,quoted) := q
    (min certifiedDebt available, quoted.any (fun price => price ≤ salePrice)))⟩
def resell_7931 : Article "CA:7931" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (acquiredAtSupplierSale,dgsConsent) := q
    acquiredAtSupplierSale && dgsConsent)⟩
def advertise_7932 : Article "CA:7932" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Nat × Nat =>
    let (paperExists,published,publicPlaces,notice,sale) := q
    notice + 10 ≤ sale && (if paperExists then published else publicPlaces ≥ 3))⟩
def reject_7933 : Article "CA:7933" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (controller,authorizedAgent) := q
    (controller || authorizedAgent,"Controller may reject any or all bids"))⟩
def distribute_7934 : Article "CA:7934" :=
  ⟨onFacts resale⟩
def freeTitle_7935 : Article "CA:7935" :=
  ⟨onFacts (fun real : Bool => (instrument real,"Purchaser takes free of existing liens for amounts under this part"))⟩
end TaxLaw.ExciseSecurity
