import TaxLaw.CollectorChoice
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.ReturnsAndCollectionLaw
open Lean
open Merchants Procedure
deriving instance Repr, ToJson, FromJson for Seizure, Scheduled, Surplus
deriving instance Repr, ToJson for Recipient

structure Auction where
  original : Seizure
  schedule : Scheduled
  paidBySaleTime : Bool
  conductedUnderLawAndTerms : Bool
  realEstate : Bool
  result : Surplus
  deriving Repr, ToJson, FromJson

def allowedToTake (q : Seizure) :=
  withinMonths q.delinquent 36 q.seized && q.belongsToDebtor &&
  (!q.salesTax || q.isNonExemptRetailerProperty)

def fullNotice (x : Scheduled) :=
  x.latestProperWrittenServiceOnDebtorAndAllRecordInterests+20≤x.saleDay &&
  x.published6063InCorrectPlace && x.bothPublicAndPropertyPosted && x.fullStatutoryContents

def properSale (x : Auction) :=
  allowedToTake x.original && fullNotice x.schedule && !x.paidBySaleTime && x.conductedUnderLawAndTerms

inductive AssetDuty where
  | inapplicable | maySellEnoughAtPublicAuction
  | noticeMeetsSaleConditions (complies : Bool)
  | vestByInstrumentUnsoldAtDebtorRisk (form : String)
  | surplus (amount : Nat) (toWhom : Recipient)
  deriving Repr, ToJson, DecidableEq

def disposeAssets (k : String) (x : Auction) : Option (Resolution AssetDuty) := do
  guard (x.original.delinquent.valid && x.original.seized.valid)
  if k="6796" then
    return .onlyWhen (allowedToTake x.original) .inapplicable .maySellEnoughAtPublicAuction
  if k="6797" then return .onlyWhen true .inapplicable (.noticeMeetsSaleConditions (fullNotice x.schedule))
  if k="6798" then
    return .onlyWhen (properSale x) .inapplicable (.vestByInstrumentUnsoldAtDebtorRisk (instrument x.realEstate))
  guard (k=="6799")
  let p := x.result
  let balance := p.proceeds-p.allDue
  let ordinary := if p.receiptUnavailable then Recipient.controllerAsTrustee else .debtorAgainstReceipt
  return ⟨properSale x && balance>0,p.interestOrLienNotifiedBeforeSale,.inapplicable,
      .surplus balance ordinary,.surplus balance .pendingCourt⟩

def auctionNotice (advance : Nat) (lien : Bool) : Auction :=
   ⟨⟨⟨2023,8,4⟩,⟨2025,1,1⟩,true,true,true⟩,⟨60+advance,60,true,true,true⟩,
       false,true,true,⟨1020000,935000,lien,true⟩⟩

theorem sale_and_notice :
  resolve (disposeAssets "6798") (auctionNotice 19 false)=some .inapplicable ∧
  resolve (disposeAssets "6798") (auctionNotice 20 false)=some (.vestByInstrumentUnsoldAtDebtorRisk "deed") ∧
  resolve (disposeAssets "6799") (auctionNotice 20 false)=some (.surplus 85000 .controllerAsTrustee) ∧
  resolve (disposeAssets "6799") (auctionNotice 20 true)=some (.surplus 85000 .pendingCourt) :=
    by decide +kernel

theorem allocation_after_lawful_sale (x : Auction) (n : Nat) (party : Recipient)
    (h : resolve (disposeAssets "6799") x=some (.surplus n party)) :
    properSale x ∧ 0<n ∧ x.result.allDue+n=x.result.proceeds ∧ party=surplusTo x.result := by
  cases a : x.original.delinquent.valid && x.original.seized.valid <;>
    simp [resolve,disposeAssets,Resolution.result,surplusTo,guard,failure,a] at * <;> grind

theorem notice_title_and_surplus (k : String) (x : Auction) (v : AssetDuty) :
    resolve (disposeAssets k) x=some v ↔ permits (disposeAssets k) x v :=
  prescribed_effect (disposeAssets k) x v
end TaxLaw.ReturnsAndCollectionLaw
