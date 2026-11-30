import TaxLaw.ResponsibilityForWithholding
import TaxLaw.ReleaseClocks

namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Plan)
open Lean
open California (Date)

inductive ServiceMethod where
  | personal | firstClass | electronic
  deriving Repr, DecidableEq, ToJson, FromJson

structure BankAddress where
  informationReturn : String
  holdingBranch : String
  designated : Option String
  requestSent : Option Date
  requestReceived : Option Date
  changeNotified : Option (Date × String)
  designatedElectronic : Option String
  deliveryPoint : String
  deriving Repr, ToJson, FromJson

def confirmedAddress (a : BankAddress) (sent : Date) :=
  a.requestReceived.any fun d => (California.Statute.plusDays 30 d).stamp < sent.stamp

def physicalAddress (a : BankAddress) (bank : Bool) (sent : Date) : Option String :=
  let current := a.designated.orElse fun _ =>
    if bank && confirmedAddress a sent then some a.informationReturn else none
  match a.changeNotified with
  | none => current
  | some (whenChanged, dest) =>
    if (California.Statute.plusDays (if bank then 30 else 0) whenChanged).stamp ≤ sent.stamp
    then some dest else current

structure PropertyOrder where
  form : ServiceMethod
  statedAmountCents : Option Nat
  bank : Bool
  ftbReasonToBelieve : Bool
  taxpayerProperty : Bool
  defaultingWithholderProperty : Bool
  addresses : BankAddress
  issued : Date
  sent : Date
  served : Date
  received : Date
  holidays : List Date
  assetsControlledCents : Nat
  branchOrPrincipalOffice : Bool
  identifiableCents : Nat
  failedToWithholdAndRemitCents : Nat
  deriving Repr, ToJson, FromJson

def orderDates (p : PropertyOrder) :=
  let a := p.addresses
  ([p.issued,p.sent,p.served,p.received] ++ p.holidays ++ a.requestSent.toList ++
    a.requestReceived.toList ++ (a.changeNotified.map Prod.fst).toList).all (·.valid) &&
    p.issued.stamp ≤ p.sent.stamp && p.sent.stamp ≤ p.served.stamp &&
    p.sent.stamp ≤ p.received.stamp &&
    a.requestReceived.all (fun received => a.requestSent.any (fun sent => sent.stamp ≤ received.stamp))

def deliveredCorrectly (p : PropertyOrder) :=
  let a := p.addresses
  let ordinary := a.deliveryPoint == a.informationReturn || a.deliveryPoint == a.holdingBranch
  !a.deliveryPoint.isEmpty &&
    if p.form == .electronic then ordinary || a.designatedElectronic == some a.deliveryPoint
    else match physicalAddress a p.bank p.sent with
      | none => ordinary
      | some dest => a.deliveryPoint == dest

def noticeEffective (p : PropertyOrder) :=
  orderDates p && p.statedAmountCents.isSome && deliveredCorrectly p &&
    if p.form == .electronic then p.bank && p.ftbReasonToBelieve && p.taxpayerProperty
    else p.taxpayerProperty || p.defaultingWithholderProperty

def propertyHeld (p : PropertyOrder) :=
  if noticeEffective p then min (p.statedAmountCents.getD 0) p.assetsControlledCents else 0

def identifiableLimit (p : PropertyOrder) :=
  p.bank && (p.form == .electronic || (p.form == .firstClass && p.branchOrPrincipalOffice))

def institutionLiability (p : PropertyOrder) :=
  let unpaid := min (propertyHeld p) p.failedToWithholdAndRemitCents
  if identifiableLimit p then min unpaid p.identifiableCents else unpaid

def earliestTransmission (p : PropertyOrder) :=
  TraderRights.businessAfter p.received 10 p.holidays

-- The scope includes financial assets outside the expressly listed examples.
inductive FinancialAsset where
  | uncertificated | certificated | entitlement | security | securitiesAccount
  | otherFinancial | nonfinancial
  deriving Repr, DecidableEq, ToJson, FromJson

structure AssetOrder where
  asset : FinancialAsset
  levyForDelinquentTax : Bool
  administeredForTaxpayerOrAuthorizedToAcceptInstructions : Bool
  valueCents : Nat
  instructionDate : Option Date
  liquidation : Option Date
  proceedsCents : Nat
  reasonableOrdinaryFeesCents : Nat
  asOf : Date
  deriving Repr, ToJson, FromJson

def canLiquidate (p : PropertyOrder) (h : AssetOrder) :=
  noticeEffective p && h.asOf.valid && p.served.stamp ≤ h.asOf.stamp &&
  h.levyForDelinquentTax && h.asset != .nonfinancial &&
  h.administeredForTaxpayerOrAuthorizedToAcceptInstructions &&
  [h.instructionDate,h.liquidation].all (fun t =>
    t.all fun d => d.valid && p.served.stamp ≤ d.stamp && d.stamp ≤ h.asOf.stamp)

def choiceAvailable (p : PropertyOrder) (h : AssetOrder) :=
  canLiquidate p h && h.valueCents > p.statedAmountCents.getD 0

def madeChoice (p : PropertyOrder) (h : AssetOrder) :=
  choiceAvailable p h && h.instructionDate.any (fun d => d.stamp ≤ (afterSixty p.served).stamp)

def assetRule (p : PropertyOrder) (h : AssetOrder) : List (List (Norm AuditOutcome)) :=
  let active := canLiquidate p h
  let deadline := California.Statute.plusDays 90 p.issued
  let sale := active && h.liquidation.isSome
  let choose := choiceAvailable p h
  let expired := (afterSixty p.served).stamp < h.asOf.stamp
  [[clause active False (.instruct "Liquidate in a commercially reasonable manner."),
    clause active False (.deadline (some deadline)),
    clause sale False (.check (h.liquidation.any (fun d => d.stamp ≤ deadline.stamp))),
    clause sale False (.deadline (h.liquidation.map (California.Statute.plusDays 5))),
    clause sale False (.cents (Int.ofNat (h.proceedsCents-h.reasonableOrdinaryFeesCents)))],
   [clause choose False (.deadline (some (afterSixty p.served))),
    clause (madeChoice p h) False (.instruct "Taxpayer selected the assets."),
    clause (active ∧ (¬choose ∨ expired)) (madeChoice p h)
      (.instruct "Start with most recently purchased assets. Cover the liability and reasonable normal charges.")],
   [clause True False (.check (h.asset != .nonfinancial))]]

def addressRows (p : PropertyOrder) : List (List (Norm AuditOutcome)) :=
  let a := p.addresses
  let byMail := p.bank && p.form != .electronic
  let reported := byMail && a.deliveryPoint == a.informationReturn
  let requested := byMail && a.requestSent.isSome
  [[clause reported False (.check (a.requestSent.any fun d =>
     (California.Statute.plusDays 45 d).stamp ≤ p.sent.stamp))],
   [clause requested False (.instruct "The institution may confirm the reported address.")],
   [clause requested False (.instruct "Alternatively the institution may supply a designated address.")],
   [clause (byMail ∧ a.changeNotified.isSome) False
      (.deadline (a.changeNotified.map fun v => California.Statute.plusDays 30 v.1)),
    clause (byMail ∧ (physicalAddress a true p.sent).isSome) False (.check (deliveredCorrectly p))],
   [clause (byMail ∧ confirmedAddress a p.sent) a.designated.isSome
      (.instruct "Without a timely response the information-return address is deemed verified.")]]

def holdTerms (p : PropertyOrder) (electronic : Bool) : List (Norm AuditOutcome) :=
  let enabled := noticeEffective p && (p.form == .electronic) == electronic
  [clause (¬orderDates p) False .dateOrTimeFactsNeeded,
   clause enabled False (.cents (propertyHeld p)),
   clause enabled False (.instruct "Transmit at the times designated by FTB."),
   clause (enabled ∧ p.bank ∧ p.taxpayerProperty) False (.deadline (earliestTransmission p))]

-- Subdivision (c) of §18670 also governs orders issued under §18670.5.
def propertyRows (p : PropertyOrder) (h : AssetOrder) : Plan AuditOutcome :=
  ⟨"18670", [holdTerms p false] ++ addressRows p ++ assetRule p h ++
    [[clause (noticeEffective p ∧ p.form ≠ .electronic) False (.cents (institutionLiability p))]]⟩

def electronicRows (p : PropertyOrder) : Plan AuditOutcome :=
  ⟨"18670.5", [holdTerms p true,
    [clause (noticeEffective p ∧ p.form = .electronic) False (.cents (institutionLiability p))],
    [clause (p.form = .electronic) False
      (.instruct "Designated electronic numbers are addresses. Financial assets also follow §18670(c).")]]⟩

theorem limited_to_identifiable (p : PropertyOrder) (h : identifiableLimit p) :
    institutionLiability p ≤ p.identifiableCents := by
  simp only [institutionLiability,h,↓reduceIte]
  exact Nat.min_le_right _ _

theorem liability_never_exceeds_order (p : PropertyOrder) :
    institutionLiability p ≤ p.statedAmountCents.getD 0 := by
  simp only [institutionLiability,propertyHeld]
  split <;> split <;> omega

def depositOrder (form : ServiceMethod) : PropertyOrder :=
  ⟨form,some 400000,true,true,true,false,⟨"A","A",none,some ⟨2025,1,6⟩,
    some ⟨2025,1,8⟩,none,none,"A"⟩,⟨2025,3,3⟩,⟨2025,3,4⟩,⟨2025,3,6⟩,
    ⟨2025,3,6⟩,[],650000,true,250000,400000⟩

def instructionOn (day : Nat) : AssetOrder :=
  ⟨.securitiesAccount,true,true,650000,some ⟨2025,5,day⟩,
    some ⟨2025,5,16⟩,402500,2500,⟨2025,5,16⟩⟩

theorem method_changes_bank_cap :
    institutionLiability (depositOrder .personal) = 400000 ∧
    institutionLiability (depositOrder .firstClass) = 250000 ∧
    institutionLiability (depositOrder .electronic) = 250000 ∧
    earliestTransmission (depositOrder .electronic) = some ⟨2025,3,20⟩ := by decide +kernel

theorem service_controls_asset_choice :
    madeChoice (depositOrder .electronic) (instructionOn 5) ∧
    ¬madeChoice (depositOrder .electronic) (instructionOn 6) := by decide +kernel

end TaxLaw.HouseholdCreditsLaw
