import TaxLaw.PublicAidRecords
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive RevenueReturnForm where
  | form100 | form100S | form100W | form565 | form568 | form199 | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure IncomeRange where
  lowerBoundInclusiveCents : Option Int
  upperBoundExclusiveCents : Option Int
  boardLabel : String
  deriving Repr, DecidableEq, ToJson, FromJson
structure UnclaimedInformation where
  controllerRecipient : Bool
  lawAllowsFederalAccess : Bool
  necessaryToLocateCCP1300Owner : Bool
  isIdentificationOrLocationData : Bool
  annualBusinessRecords : Bool
  determineCCPCompliance : Bool
  complies6103d : Bool
  lastReport1530And1532 : Option (Date × Nat)
  form : RevenueReturnForm
  netIncomeCents : Int
  ordinaryIncomeCents : Int
  totalIncomeCents : Int
  grossReceiptsCents : Int
  ftbRanges : List IncomeRange
  informationReceived : Bool
  inconsistentOnwardUse : Bool
  deriving Repr, ToJson, FromJson
def unclaimedBusinessIncome (q : UnclaimedInformation) : Option Int :=
  match q.form with
  | .form100 | .form100S | .form100W => some q.netIncomeCents
  | .form565 => some q.ordinaryIncomeCents
  | .form568 => some q.totalIncomeCents
  | .form199 => some q.grossReceiptsCents
  | .other => none
def unclaimedRange (q : UnclaimedInformation) : Option String := do
  let v ← unclaimedBusinessIncome q
  match q.ftbRanges.filter (fun r => r.lowerBoundInclusiveCents.all (· ≤ v) && r.upperBoundExclusiveCents.all (· > v)) with
  | [band] => return band.boardLabel
  | _ => none
def controllerBusinessData (p : UnclaimedInformation) :=
  p.controllerRecipient && p.lawAllowsFederalAccess && p.annualBusinessRecords && p.determineCCPCompliance && p.complies6103d
def unclaimedRecordsRows (src : String) (q : UnclaimedInformation) : Plan Effect :=
  let loc := q.controllerRecipient && q.lawAllowsFederalAccess &&
    q.necessaryToLocateCCP1300Owner && q.isIdentificationOrLocationData
  let annual := controllerBusinessData q
  let last := annual && q.lastReport1530And1532.isSome
  let band := unclaimedRange q
  let row := directRow
  ⟨src,[row loc "FTB may supply identification or location information from returns or records to locate unclaimed property owners.",
    row annual "FTB may annually supply the Controller with these business entity fields.",
    row annual "Name.",row annual "Taxpayer number.",row annual "Address.",row annual "Principal business activity code.",
    row annual "Entity status and date of last FTB update.",
    row annual "Revenue range." ++ row (annual && band.isSome) (band.getD "") ++
      [clause (annual && band.isNone) False (.review "Check form, income line and unique FTB revenue band.")],
    row annual (if last then "Previously filed an unclaimed property report." else "No previous unclaimed property report."),
    row last "Last filing date." ++ [clause (last && q.lastReport1530And1532.any (fun p => !p.1.valid)) False
      (.review "Check previous filing date.")],
    row last "Last remittance." ++
      [clause last False (.cents ((q.lastReport1530And1532.map (·.2)).getD 0))],
    row q.informationReceived "Section 19542 applies.",
    row (q.informationReceived && q.inconsistentOnwardUse) "Use or disclosure beyond the respective owner-location or compliance purpose is prohibited, including by former personnel.",
    row true "Apply the following definitions.",
    row annual "Income depends on Form 100, 100S or 100W net income, 565 ordinary income, 568 total income or 199 total gross receipts.",
    row annual "FTB determines income ranges.",
    row (annual || loc) "Unclaimed property within CCP section 1300.",
    row annual "Report and remittance required by CCP sections 1530 and 1532."]⟩
def unclaimedExample : UnclaimedInformation :=
  ⟨true,true,false,false,true,true,true,some (⟨2025,3,2⟩,7200),.form568,-5000,15000,50000,100000,
   [⟨none,some 50000,"lower illustration"⟩,⟨some 50000,none,"upper illustration"⟩],true,false⟩
theorem form_determines_disclosed_band :
    unclaimedRange unclaimedExample = some "upper illustration" ∧
    unclaimedRange {unclaimedExample with form := .form100S} = some "lower illustration" ∧
    unclaimedRange {unclaimedExample with ftbRanges := unclaimedExample.ftbRanges ++ unclaimedExample.ftbRanges} = none :=
  by decide +kernel

inductive StatePaymentRecipient where
  | controller | vendor | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure PaymentDistribution where
  day : Date
  wicSection : String
  recipient : StatePaymentRecipient
  qualifiedPayee : Bool
  returnOrReturnInformation : Bool
  necessaryForPayment : Bool
  federalLawAllows : Bool
  existing8163DistributionContract : Bool
  ftbNecessityFinding : Bool
  informationReceivedHere : Bool
  useBeyondPermittedPaymentPurpose : Bool
  deriving Repr, ToJson, FromJson
def paymentExchange (vendor : Bool) (x : PaymentDistribution) :=
  let need := x.qualifiedPayee && x.returnOrReturnInformation && x.necessaryForPayment && x.federalLawAllows
  let agency := if vendor then x.recipient == .vendor && x.ftbNecessityFinding else x.recipient == .controller
  x.day.valid && x.day.stamp ≥ 20220630 && agency &&
    DataSharing.stimulus vendor x.day.year x.wicSection need x.existing8163DistributionContract
def paymentRecordsRows (src : String) (x : PaymentDistribution) : Plan Effect :=
  let vendor := src == "19554.2"
  let received := x.informationReceivedHere
  let basis := directRow (paymentExchange vendor x)
    "FTB may disclose necessary identity and return information to this qualified distribution recipient."
  let contract := directRow x.existing8163DistributionContract "Existing section 8163 contract for distribution services."
  ⟨src,[basis] ++ (if vendor then [contract] else []) ++ [
    directRow received "Section 19542 governs the information.",
    directRow received (if vendor then "Vendor and current or former personnel may use or disclose only for WIC section 8161 distribution services."
      else "Controller and current or former personnel may use or disclose only for WIC sections 8150, 8150.2 or 8161 payments.") ++
      directRow (received && x.useBeyondPermittedPaymentPurpose) "This onward use or disclosure is prohibited.",
    directRow true "Authority repealed as of January 1, 2027." ++
      [clause (!x.day.valid || x.day.stamp < 20220630) False (.review "Verify applicable date and earlier statutory version.")]]⟩
def paymentExchangeCase (vendor : Bool) : PaymentDistribution :=
  ⟨⟨2026,12,31⟩,"8161",if vendor then .vendor else .controller,true,true,true,true,vendor,vendor,true,false⟩
theorem vendor_scope_and_repeal :
    let q := paymentExchangeCase true
    paymentExchange true q ∧ !paymentExchange true {q with wicSection := "8150"} ∧
    !paymentExchange true {q with day := ⟨2027,1,1⟩} ∧
    paymentExchange false {(paymentExchangeCase false) with wicSection := "8150"} := by decide +kernel
end TaxLaw.StateProcedureLaw
