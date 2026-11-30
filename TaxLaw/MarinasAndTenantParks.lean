import TaxLaw.TenantPurchases
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.RealEstateLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)
open Replacement (Buy Resale Later Spaces Finding participated)
deriving instance Repr, ToJson, FromJson for Buy, Resale, Later, Spaces

inductive SiteSale where
 | group (x : Buy)
 | spaces (x : Spaces)
 | subsequent (x : Later)
 | throughIntermediary (x : Resale)
 | reports (noRecordedDeeds : Bool) (year : Nat) (acquired : Option Date)
 deriving Repr, ToJson, FromJson

inductive TenantTreatment where
 | notEstablished
 | sale (effect : Finding)
 | laterTransfer (numerator denominator : Nat) (historicCorrectionInsteadOfEscapeOrSupplemental : Bool)
 | mustReport (annualDue : Date) (occupantDue : Option Date)
     (dockAndBerthAndSerial parkFailureCarries482Penalty : Bool)
 deriving Repr, ToJson, DecidableEq

def analysisDay (d asOf : Date) (months : Nat) :=
  d.valid && asOf.valid && d.stamp≤asOf.stamp && (ISO.afterMonths d months).valid

def parkOrMarina (k : String) (q : SiteSale) : Option (Resolution TenantTreatment) := do
  let marina := k=="62.5"
  if let .throughIntermediary p := q then
    guard (k=="62.2" && analysisDay p.bought p.asOf (Replacement.waitMonths p))
    guard (p.qualifyingFinal62_1Transaction.all Date.valid &&
           p.tenantSpaceLicensedEscrowContractOpened.all Date.valid &&
           (!Replacement.extraEscrow p || (ISO.afterMonths p.bought 42).valid))
    let allowed := 100*p.tenantFeesBothTransfers ≤ 15*p.originalConsideration+100*p.allowableAccruedInterestAndTaxes
    return ⟨p.bought.stamp≥19890101,!allowed,.notEstablished,
            .sale (Replacement.secondSale p),.sale .escapeOrSupplemental⟩
  guard (marina || k=="62.1")
  match q with
  | .group x =>
    guard (analysisDay x.day x.asOf 12 && x.reachedBoth51On.all Date.valid &&
           x.participatingSpaceBps ≤ 10000 && x.participatingOwnershipBps ≤ 10000)
    let short := !participated x.participatingSpaceBps x.participatingOwnershipBps
    return ⟨x.tenantEntityBuyingPark && (marina || x.day.stamp≥19850101),short,
            .notEstablished,.sale .excluded,.sale (Replacement.byEntity marina x)⟩
  | .spaces x =>
    guard (!marina && analysisDay x.firstPurchase x.asOf 12 && x.tenantPurchasePctBps ≤ 10000 &&
           x.formed50781lToOperateAndMaintain.all Date.valid)
    return .onlyWhen (x.yearsParkOperating≥5 && x.firstPurchase.stamp≥19850101)
                    .notEstablished (.sale (Replacement.bySpaces x))
  | .subsequent x =>
    guard (x.day.valid && x.transferred>0 && x.transferred≤x.denominatorIssuedOrUnissued)
    let action := TenantTreatment.laterTransfer x.transferred x.denominatorIssuedOrUnissued
    return ⟨(Replacement.affected marina x).isSome,Replacement.pastException marina x,
                        .notEstablished,action false,action true⟩
  | .reports noDeeds year change =>
    guard (change.all Date.valid && year>0)
    return .onlyWhen noDeeds .notEstablished
       (.mustReport ⟨year,2,1⟩ (change.map (California.Statute.plusDays 30)) marina (!marina))
  | _ => none

def insufficientOwners : SiteSale :=
  .group ⟨⟨2025,5,1⟩,⟨2025,6,1⟩,true,5100,5099,none,true⟩

def delayedSale (inEscrow : Bool) : SiteSale :=
  .throughIntermediary ⟨⟨2022,1,1⟩,⟨2025,7,2⟩,false,true,300000,0,
    45000,true,some ⟨2025,7,1⟩,if inEscrow then some ⟨2024,12,31⟩ else none⟩

theorem not_every_park_has_a_grace_period :
   resolve (parkOrMarina "62.1") insufficientOwners = some (.sale .temporarilyProtected) ∧
   resolve (parkOrMarina "62.5") insufficientOwners = some (.sale .notShown) := by decide +kernel

theorem escrow_before_expiration :
   resolve (parkOrMarina "62.2") (delayedSale true) = some (.sale .excluded) ∧
   resolve (parkOrMarina "62.2") (delayedSale false) = some (.sale .escapeOrSupplemental) :=
    by decide +kernel

theorem site_transfers_and_reporting (k : String) (x : SiteSale) (v : TenantTreatment) :
    resolve (parkOrMarina k) x=some v ↔ permits (parkOrMarina k) x v :=
  prescribed_effect (parkOrMarina k) x v
end TaxLaw.RealEstateLaw
