import TaxLaw.IncomeFromStateContracts

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Accounts EntityIncomeLaw California

structure LiquidatingNote where
  shareholder331 : Bool := false
  planAdopted : Date := ⟨2025,1,1⟩
  sale : Date := ⟨2025,1,1⟩
  liquidationCompleted : Date := ⟨2025,1,1⟩
  inventoryOrSaleProperty : Bool := false
  bulkSingleBuyer : Bool := false
  depreciableRelatedToShareholder : Bool := false
  multiyearReceipts : Bool := false
  deriving Repr, ToJson, FromJson

def noteAsStockPayment (h : LiquidatingNote) :=
  h.shareholder331 && !h.depreciableRelatedToShareholder &&
    (!h.inventoryOrSaleProperty || h.bulkSingleBuyer) && h.planAdopted.valid &&
    h.sale.valid && h.liquidationCompleted.valid && h.planAdopted.stamp ≤ h.sale.stamp &&
    h.sale.stamp ≤ h.liquidationCompleted.stamp && h.liquidationCompleted.stamp < (ISO.afterMonths h.planAdopted 12).stamp

structure LoanAgainstNote where
  secured : Date
  received : Date
  netProceeds : Nat
  deriving Repr, ToJson, FromJson

/-- One fixed-price sale after §§1031,356,483 and carrying-charge adjustments.
    Current payments precede the acceleration event. Later receipts draw down
    the outstanding deemed-payment balance. Apply additional events chronologically. -/
structure InstallmentPath where
  first : FirstYear
  dispositionYear : Bool := true
  recognizedBefore : Nat := 0
  previouslyDeemedOutstanding : Nat := 0
  currentPrincipal : Nat := 0
  onDemand : Bool := false
  tradableNote : Bool := false
  otherNoteValue : Nat := 0
  exchange1031Or356 : Bool := false
  resale : Option Later := none
  resaleNotice : Option Date := none
  liquidation : LiquidatingNote := {}
  groupedSellingPrice : Nat := 0
  originFaceGrouped : Nat := 0
  personalUse : Bool := false
  outstandingAtOriginClose : Bool := false
  outstandingAt2025Close : Bool := false
  securedLoan : Option LoanAgainstNote := none
  taxFromPaymentBeforeInterest : Nat := 0
  completeHalfYears : Nat := 0
  afrAtSaleBP : Nat := 0
  lastStubFactor : Nat × Nat := (1,1)
  deriving Repr, ToJson, FromJson

def installmentScope453 (x : InstallmentPath) (deferred : Nat) : Large :=
  ⟨max x.first.sale.price x.groupedSellingPrice,x.first.kind.farm,x.personalUse,
    x.first.kind.electedEligibleLotsOrTimeshares,x.outstandingAtOriginClose,x.originFaceGrouped,deferred⟩

structure RecognizedThisYear where
  accelerated : Nat
  recognizedPayments : Nat
  remainingCredit : Nat
  gainNow : Nat
  deferred : Nat
  deriving Inhabited, Repr, ToJson, DecidableEq

def eventOnNote (x : InstallmentPath) : Option RecognizedThisYear := do
  let s := x.first.sale
  let cap := contract s
  guard (firstYearValid x.first && x.recognizedBefore ≤ cap &&
    x.previouslyDeemedOutstanding ≤ x.recognizedBefore && (!x.dispositionYear || x.recognizedBefore == 0))
  if !qualifies x.first.kind then
    guard x.dispositionYear
    return ⟨0,cap,0,s.annualRecapture + profit s,0⟩
  let initial := if x.dispositionYear then x.first.principalBeyondDebt + assumedPayment s else 0
  let cash := initial + x.currentPrincipal + if x.onDemand || x.tradableNote then x.otherNoteValue else 0
  let adjusted := x.recognizedBefore + (cash - x.previouslyDeemedOutstanding)
  guard (adjusted ≤ cap && !(x.resale.isSome && x.securedLoan.isSome))
  let add ← match x.securedLoan with
    | none => some ((x.resale.map (fun q => secondary q cap adjusted)).getD 0)
    | some loan => do
      let due := max loan.secured.stamp loan.received.stamp
      guard (loan.secured.valid && loan.received.valid && due ≥ 20250101)
      pure (securityPayment (installmentScope453 x 0) loan.secured.stamp loan.received.stamp
        20251231 (cap-adjusted) loan.netProceeds)
  let recognized := adjusted + add
  let left := x.previouslyDeemedOutstanding - cash + add
  let gained := paidGain s recognized
  let before := paidGain s x.recognizedBefore
  let taxNow := gained-before + if x.dispositionYear then s.annualRecapture else 0
  return ⟨add,recognized,left,taxNow,profit s - gained⟩

/-- Supply the fractional-period accumulation factor for the sale AFR. -/
def lotInterest453 (x : InstallmentPath) :=
  let factor := x.lastStubFactor.1 * (20000+x.afrAtSaleBP)^x.completeHalfYears
  let base := x.lastStubFactor.2 * 20000^x.completeHalfYears
  if x.dispositionYear || !x.first.kind.electedEligibleLotsOrTimeshares || base == 0 then 0
  else DRD.ratio (factor-base) base x.taxFromPaymentBeforeInterest

def saleAndResale (x : InstallmentPath) : List Finding :=
  let rule := instructionIf true
  let s := x.first.sale
  let k := x.first.kind
  let res := eventOnNote x
  let valid := res.isSome
  let active := valid && qualifies k
  let r := res.getD default
  let e := x.resale.getD ⟨false,false,false,false,false,false,false,0⟩
  let resale := active && x.resale.isSome && e.relatedFirst
  let demand := x.onDemand || x.tradableNote
  let h := x.liquidation
  let liquid := noteAsStockPayment h
  let depreciable := k.relatedDepreciable && !k.noAvoidanceEstablished
  let dealer := active && k.electedEligibleLotsOrTimeshares && !x.dispositionYear
  [amountIf valid r.gainNow ++ reviewIf (!valid) "Verify fixed-price basis, installment qualification, recognized payments and acceleration sequence.",
   rule "Apply installment definitions.",
   instructionIf k.laterPayment "At least one payment after disposition year.",
   rule "Exclude specified property.",
   instructionIf (k.regularDealer && !k.farm && !k.electedEligibleLotsOrTimeshares) "Dealer bar.",
   instructionIf k.inventoryPersonal "Inventory personal property bar.",
   shareIf active ((r.recognizedPayments-x.recognizedBefore)*profit s) (contract s),
   instructionIf k.timelyOptOutOrConsent "No installment method.",
   rule "Elect by due date including extensions subject to regulations.",
   rule "Revocation requires consent.",
   instructionIf resale "Apply related resale before first payments complete.",
   instructionIf resale "First sale to related buyer.",
   amountIf resale e.secondAmountsThroughNow,
   amountIf resale r.accelerated,
   instructionIf resale "Limit to two years except marketable securities.",
   rule "Suspend for periods of substantial diminution of ownership risk.",
   rule "Put on same or similar property.",
   rule "Outstanding right of another to acquire.",
   rule "Short sale or other hedge.",
   amountIf resale r.accelerated,
   amountIf resale (min (contract s) e.secondAmountsThroughNow),
   amountIf resale e.secondAmountsThroughNow,
   amountIf resale (contract s),
   amountIf resale (r.recognizedPayments-r.accelerated),
   amountIf resale (r.recognizedPayments-r.accelerated-x.previouslyDeemedOutstanding),
   amountIf resale x.previouslyDeemedOutstanding,
   rule "Use fair market value on disposition other than sale or exchange.",
   amountIf active r.remainingCredit,
   rule "Test resale exceptions.",
   instructionIf e.redeemedByIssuer "Exclude redemption by issuer.",
   instructionIf e.compulsoryOrAfter "Exclude §1033 conversion or later transfers where original sale preceded threat.",
   instructionIf e.eitherDiedEarlier "Stop rule on earlier death.",
   rule "First seller's death.",
   rule "Initial purchaser's death.",
   rule "Exclude all later dispositions also.",
   instructionIf e.provesNoAvoidance "Exclude transfer and successors on proof neither disposition principally avoided federal tax.",
   optionalDate (x.resaleNotice.map (fun d => ISO.afterMonths d 24)) ++ instructionIf resale "Affected assessment period cannot expire earlier.",
   rule "Apply general definitions.",
   rule "Use either related-person test outside (g) and (h).",
   rule "§318(a) attribution excluding options.",
   rule "§267(b) relationships.",
   rule "Marketability determined on first sale.",
   instructionIf (!demand) "Acquirer obligation alone generally excluded even when guaranteed.",
   instructionIf demand "Cash equivalent exception.",
   instructionIf x.onDemand "Payable on demand.",
   instructionIf x.tradableNote "Readily tradable.",
   amountIf demand x.otherNoteValue,
   rule "Apply tradability standards.",
   rule "Coupons or registered except proof against established-market tradability.",
   rule "Form designed for established-market trading.",
   instructionIf x.exchange1031Or356 "Remove nonrecognition property.",
   amountIf x.exchange1031Or356 (contract s),
   amountIf x.exchange1031Or356 (profit s),
   rule "Omit nonrecognition property as payment except determining later payment.",
   rule "Apply analogous rule to nondividend §356(a) exchange.",
   rule "Property depreciable to transferee under §167.",
   rule "Determine payment amount.",
   rule "Include noncontingent payments.",
   rule "Add fair value of contingent payments.",
   instructionIf depreciable "Related-person depreciable sale.",
   instructionIf depreciable "Deny installment treatment.",
   rule "Apply rules throughout title.",
   amountIf depreciable s.price,
   rule "Recover basis ratably for unascertainable contingent value.",
   rule "Buyer basis increase waits for includibility to seller.",
   instructionIf k.noAvoidanceEstablished "Accept proof of no principal avoidance purpose.",
   rule "Use §1239(b) and §707(b)(1)(B) partnerships.",
   instructionIf liquid "Shareholder treats note payments as stock consideration instead of receipt of note.",
   rule "Exclude corporate inventory except qualifying bulk sale.",
   rule "Stock in trade.",
   rule "Inventory property.",
   rule "Ordinary-course customer sale property.",
   instructionIf h.bulkSingleBuyer "Single buyer and transaction involving substantially all such trade property.",
   instructionIf h.depreciableRelatedToShareholder "Related or married obligor on depreciable portion.",
   instructionIf h.depreciableRelatedToShareholder "No special liquidation treatment.",
   rule "Deem relevant payments received when note received.",
   rule "For related resale attribute corporate sale to shareholder.",
   rule "Apply acquisition successively to controlling corporate shareholders.",
   rule "Reallocate stock basis on completion if both conditions met.",
   instructionIf liquid "Covered installment obligation.",
   instructionIf h.multiyearReceipts "Receive property in different taxable years.",
   instructionIf (liquid && h.multiyearReceipts) "Reallocate across all property and years.",
   rule "Separate recapture.",
   amountIf (valid && x.dispositionYear) s.annualRecapture,
   amountIf active (r.gainNow - if x.dispositionYear then s.annualRecapture else 0),
   rule "Count ordinary §1245 and §1250 amounts including corresponding §751 items.",
   rule "Implement installment regulations.",
   rule "Use ratable recovery where price or gross profit unascertainable.",
   rule "Test immediate recognition.",
   instructionIf k.revolvingPersonal "Revolving credit personal property.",
   instructionIf k.recognizedMarket "Market-traded assets.",
   rule "Stocks or securities on established market.",
   rule "Other traded property as regulations prescribe.",
   instructionIf (k.revolvingPersonal || k.recognizedMarket) "Treat all payments received in year of sale.",
   rule "Identify dealer dispositions.",
   rule "Apply either dealer test.",
   rule "Personal property regularly sold on installment.",
   rule "Real property held for ordinary customer sales.",
   rule "Use statutory exceptions.",
   instructionIf k.farm "Farm use or production under §2032A(e).",
   instructionIf k.electedEligibleLotsOrTimeshares "Elect interest-bearing exception.",
   rule "Ordinary course sale to individual.",
   rule "Residential timeshare at most six weeks annually or specified recreational campground rights.",
   rule "Residential lot with no planned seller or related improvements.",
   rule "Attribute spouse, child, grandchild and parent holdings.",
   rule "Include booked farm or elected dealer carrying charges in contract. Otherwise pay charges first.",
   amountIf (dealer && x.lastStubFactor.2 > 0) (lotInterest453 x) ++ reviewIf (dealer && x.lastStubFactor.2 == 0) "Verify partial period compound factor.",
   rule "Compute interest for each payment.",
   amountIf dealer x.taxFromPaymentBeforeInterest,
   countIf dealer x.completeHalfYears,
   ratioIf dealer x.afrAtSaleBP 10000,
   rule "Determine tax attributable without additional interest.",
   amountIf (k.electedEligibleLotsOrTimeshares && x.dispositionYear) 0,
   rule "Include additional charge in possible interest deduction."]

def pledgeAfterSale (n : Nat) : InstallmentPath :=
  { first := {fixedSale false with sale := ⟨400000,0,200000,0,0,0⟩, principalBeyondDebt := 40000},
    securedLoan := some ⟨⟨2025,4,2⟩,⟨2025,5,6⟩,n⟩ }

def collectsAfterPledge (n : Nat) : InstallmentPath :=
  { pledgeAfterSale 60000 with
    dispositionYear := false, recognizedBefore := 100000,
    previouslyDeemedOutstanding := 60000, currentPrincipal := n, securedLoan := none }

theorem pledge_accelerates_below_interest_threshold_only_once :
    (eventOnNote (pledgeAfterSale 60000)).map (fun r => (r.gainNow,r.remainingCredit)) = some (50000,60000) ∧
    (eventOnNote (collectsAfterPledge 50000)).map (fun r => (r.gainNow,r.remainingCredit)) = some (0,10000) ∧
    (eventOnNote (collectsAfterPledge 80000)).map (fun r => (r.gainNow,r.remainingCredit)) = some (10000,0) := by decide +kernel
end TaxLaw.CorporateEarningsLaw
