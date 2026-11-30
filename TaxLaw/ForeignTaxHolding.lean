import TaxLaw.AcquiredForeignBasis

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)

inductive ActiveDealer where
  | registered15a | government15c | foreignRegulated | otherInventory | none
  deriving Repr, DecidableEq, ToJson, FromJson
structure TaxAtSource where
  window : DividendWindow
  dividend : Bool
  security : Bool
  netPrepayment : Bool
  paidThroughStockChain : Bool
  shortHoldingInChain : Bool
  paymentObligationInChain : Bool
  taxAttributableToRelatedPayments : Nat
  dealerAbroad : ActiveDealer
  taxPaidToOtherCountry : Bool
  dealerCountryTaxesNet : Bool
  fullCreditThere : Bool
  regulatoryException : Bool
  deriving Repr, ToJson, FromJson
def preferred901 (w : TaxAtSource) := w.dividend && w.window.preferred && w.window.coveredDays > 366
def windowHalf901 (w : TaxAtSource) := if preferred901 w then 45 else 15
def counted901 (w : TaxAtSource) :=
  let b := w.window
  let d := civilDay b.exDay
  let n := windowHalf901 w
  let lo := max (civilDay b.acquired + 1) (d-n)
  let hi := min (civilDay b.through) (d+n)
  let blocked := (b.reduced.filter (daysReduced false)).map (fun p => (civilDay p.first,civilDay p.last))
  if blocked.isEmpty then hi+1-lo
  else ((List.range' lo (hi+1-lo)).filter (fun j => !blocked.any (fun p => p.1 ≤ j && j ≤ p.2))).length
def qualifyingDealer901 (w : TaxAtSource) :=
  let dealer := if w.security then
    w.dealerAbroad == .registered15a || w.dealerAbroad == .government15c || w.dealerAbroad == .foreignRegulated
    else !w.dividend && w.dealerAbroad == .otherInventory
  dealer && w.taxPaidToOtherCountry && w.dealerCountryTaxesNet && w.fullCreditThere
def withholding901 (w : TaxAtSource) : Option International.WithholdingTest :=
  if qualifyingDealer901 w || w.regulatoryException || (w.netPrepayment && !w.paidThroughStockChain)
  then none
  else some ⟨counted901 w,preferred901 w,w.taxAttributableToRelatedPayments,false,
     w.paidThroughStockChain && (w.shortHoldingInChain || w.paymentObligationInChain)⟩
def creditAfterHold (w : TaxAtSource) (available : Nat) :=
  ((withholding901 w).map (International.taxesAfterHold available)).getD available

def foreignHoldingRows (a : Option TaxAtSource) (available : Nat) : List Finding :=
  let k := a.any (fun w => w.dividend)
  let l := a.isSome && !k
  let days := (a.map counted901).getD 0
  let allowed := (a.map (fun w => creditAfterHold w available)).getD available
  let paid := (a.map (·.taxAttributableToRelatedPayments)).getD 0
  let dealer := a.any qualifyingDealer901
  let overseas := a.any (·.taxPaidToOtherCountry)
  let net := a.any (·.dealerCountryTaxesNet)
  let full := a.any (·.fullCreditThere)
  let chain := a.any (·.paidThroughStockChain)
  let pref := a.any preferred901
  let registration := fun t => instructionIf (k && dealer && a.any (fun w => w.dealerAbroad == t))
  [amountIf k allowed,countIf k days,amountIf k paid,
   instructionIf (k && a.any (·.netPrepayment)) "Prepayment of net-basis liability is outside gross withholding.",
   amountIf chain allowed,instructionIf (chain && a.any (·.shortHoldingInChain)) "Short holding in required ownership chain.",
   instructionIf (chain && a.any (·.paymentObligationInChain)) "Related payment obligation in chain.",
   instructionIf pref "Preferred dividend covers more than 366 days.",countIf pref 45,countIf pref 91,
   instructionIf (k && dealer) "Apply both active-dealer exceptions.",
   registration .registered15a "Registered securities broker or dealer.",
   registration .government15c "Registered government securities broker or dealer.",
   registration .foreignRegulated "Licensed and regulated foreign dealer.",
   instructionIf (k && overseas) "Other foreign taxing country.",instructionIf (k && net) "Net-basis dealer country tax.",
   instructionIf (k && full) "Full credit in dealer's country.",
   instructionIf k "Apply special qualified-tax and anti-abuse rules.",countIf k days,
   instructionIf chain "For a risk-reducing bona fide sale test §960 chain holdings at contract entry.",
   amountIf k (available-allowed) ++ instructionIf k "Disapply §§78 and 275 on the denied amount.",
   amountIf l allowed,countIf l days,amountIf l paid,instructionIf k "Dividend governed by subsection (k).",
   instructionIf (l && dealer) "Active foreign dealer exception.",instructionIf (l && overseas) "Tax from another country.",
   instructionIf (l && net) "Dealer country net-basis tax.",instructionIf (l && full) "Full dealer country credit.",
   instructionIf (l && dealer) "Qualified dealer.",instructionIf (l && dealer && a.any (·.security)) "Qualified securities dealer.",
   instructionIf (l && dealer && !a.any (·.security)) "Other §1221(a)(1) dealer property.",
   instructionIf l "Apply anti-abuse rules.",instructionIf (l && a.any (·.regulatoryException)) "Authorized property exception.",
   amountIf l (available-allowed) ++ instructionIf l "Apply related holding, timing and denied-credit rules.",
   instructionIf l "Ignore §1235 and similar holding periods."]

def bankCoupon (last : Nat) : TaxAtSource :=
  ⟨{acquired := ⟨2025,4,1⟩,exDay := ⟨2025,4,10⟩,through := ⟨2025,4,last⟩},
   false,true,false,false,false,false,840,.none,false,false,false,false⟩
def intermediaryCoupon : TaxAtSource :=
  {bankCoupon 16 with
   dealerAbroad := .foreignRegulated,taxPaidToOtherCountry := true,dealerCountryTaxesNet := true,fullCreditThere := true}
theorem dealer_exception_and_sixteenth_day :
    creditAfterHold (bankCoupon 16) 10000 = 0 ∧ creditAfterHold (bankCoupon 17) 10000 = 9160 ∧
    creditAfterHold intermediaryCoupon 10000 = 10000 := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
