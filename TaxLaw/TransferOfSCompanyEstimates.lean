import TaxLaw.EarlyIncomeDates
import TaxLaw.RefundReview
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)
open California.Statute (plusDays)

-- One entry per person who held shares at any time during the year.
-- Ownership values share a denominator. Use presence flags for identifiers.
structure ShareholderTransfer where
  nameShown : Bool
  socialSecurityAccountShown : Bool
  addressShown : Bool
  percentAndChangesShown : Bool
  units : Nat
  sought : List RefundPayment
  transferred : List RefundPayment
  statement : Option (List RefundPayment)
  deriving Repr, ToJson, FromJson
structure CompanyTransfer where
  yearStart : Date
  yearEnd : Date
  electedUnder23800ForThisYear : Bool
  filed : Date
  verified18621 : Bool
  prescribedFormAndMethod : Bool
  otherRequiredInformationShown : Bool
  netIncomeCents : Int
  applicableMinimumCents : Nat
  estimatedLiability : Nat
  estimatesPaid : List RefundPayment
  ownershipUnits : Nat
  owners : List ShareholderTransfer
  materiallyDefective : Bool
  ftbDeemsIncurableInPeriod : Bool
  ftbDisallowed : Bool
  ftbDetermination : Option Date
  finalLiability : Nat
  otherLiabilityPart11 : Nat
  creditOn : Option Date
  proposedCredit : Nat
  ownerIndex : Nat
  paymentIndex : Nat
  deriving Repr, ToJson, FromJson
def paymentTotal (entries : List RefundPayment) := (entries.map RefundPayment.cents).sum
def totalForDay (entries : List RefundPayment) (day : Date) :=
  paymentTotal (entries.filter (fun x => x.posted == day))
def withinPaidSchedule (entries payments : List RefundPayment) :=
  entries.all (fun x => x.posted.valid && x.cents > 0 && totalForDay entries x.posted ≤ totalForDay payments x.posted)
def transferScope (q : CompanyTransfer) :=
  q.yearStart.valid && q.yearEnd.valid && q.filed.valid && q.yearStart.year == 2002 &&
    q.yearStart.stamp ≤ q.yearEnd.stamp && q.yearStart.stamp ≤ q.filed.stamp &&
    q.electedUnder23800ForThisYear
def transferMinimumMet (q : CompanyTransfer) :=
  q.estimatedLiability ≥ q.applicableMinimumCents && 200*q.estimatedLiability ≥ 3*q.netIncomeCents.toNat
def transferPaymentsShown (q : CompanyTransfer) :=
   !q.estimatesPaid.isEmpty && q.estimatesPaid.all (fun e => e.posted.valid &&
    q.yearStart.stamp ≤ e.posted.stamp && e.posted.stamp ≤ q.yearEnd.stamp &&
    e.posted.stamp ≤ q.filed.stamp && e.cents > 0)
def ownershipShown (q : CompanyTransfer) :=
  q.ownershipUnits > 0 && (q.owners.map (·.units)).sum == q.ownershipUnits &&
    q.owners.all (fun o => (o.sought.isEmpty && o.units == 0) ||
     (o.nameShown && o.socialSecurityAccountShown && o.addressShown && o.percentAndChangesShown)) &&
    withinPaidSchedule (q.owners.flatMap (·.sought)) q.estimatesPaid
def companyRequest (q : CompanyTransfer) := paymentTotal (q.owners.flatMap (·.sought))
def companyApplication (q : CompanyTransfer) :=
  transferScope q && q.verified18621 && q.prescribedFormAndMethod &&
    q.otherRequiredInformationShown && transferMinimumMet q &&
    transferPaymentsShown q && ownershipShown q && companyRequest q > 0 &&
    companyRequest q ≤ paymentTotal q.estimatesPaid - q.estimatedLiability
def inTransferPeriod (q : CompanyTransfer) (d : Date) :=
  d.valid && ReleaseRefund.submitted q.filed 45 d
def companyCredit (q : CompanyTransfer) :=
  if q.creditOn.any (inTransferPeriod q) then
    (postedOffset q.otherLiabilityPart11 (paymentTotal q.estimatesPaid-q.finalLiability) q.proposedCredit).appliedCents
  else 0
def allowedTransferTotal (q : CompanyTransfer) :=
  min (companyRequest q) (paymentTotal q.estimatesPaid-q.finalLiability-companyCredit q)
def transferable (q : CompanyTransfer) :=
  companyApplication q && !q.ftbDisallowed && allowedTransferTotal q ≥ 50000 &&
   q.ftbDetermination.any (fun d => d.valid && q.filed.stamp ≤ d.stamp)
def shareQuantity (q : CompanyTransfer) (o : ShareholderTransfer) : Nat × Nat :=
  if allowedTransferTotal q < companyRequest q then
    (allowedTransferTotal q * o.units, q.ownershipUnits)
  else (paymentTotal o.sought, 1)
def transferSchedulesAgree (q : CompanyTransfer) :=
  transferable q && withinPaidSchedule (q.owners.flatMap (·.transferred)) q.estimatesPaid &&
    q.owners.all (fun o =>
      let amount := shareQuantity q o
      amount.2 > 0 && paymentTotal o.transferred * amount.2 == amount.1 &&
        (allowedTransferTotal q < companyRequest q || withinPaidSchedule o.transferred o.sought))
def statementFurnished (o : ShareholderTransfer) :=
  o.statement.any (fun p => paymentTotal p == paymentTotal o.transferred && withinPaidSchedule p o.transferred)
def companyTransferRows (src : String) (q : CompanyTransfer) : Plan Effect :=
  let active := transferScope q
  let complete := companyApplication q
  let cap := allowedTransferTotal q
  let cutoff := plusDays 45 q.filed
  let approve := transferable q
  let reduced := approve && cap < companyRequest q
  let selected := q.owners[q.ownerIndex]?
  let fraction := (selected.map (shareQuantity q)).getD (0,0)
  let transfers := transferSchedulesAgree q
  let paid := selected.bind (fun o => o.transferred[q.paymentIndex]?)
  ⟨src,[
    [clause active False (.instruction "Electing S corporation may apply to transfer excess 2002 estimates to shareholders' personal income tax accounts. This application is distinct from a refund or credit claim."),
     clause complete False (.cents (companyRequest q))],
    [clause active False (.instruction "Verify under §18621, use FTB form and method and supply the listed information."),
     clause complete False (.instruction "Application data satisfy these requirements.")],
    [clause active False (.instruction "State the corporation's estimated liability, at least the greater of 1.5 percent of net income and the applicable minimum franchise tax."),
     clause (active && transferMinimumMet q) False (.cents q.estimatedLiability)],
    [clause active False (.instruction "Show estimated tax amounts and dates paid in the taxable year."),
     clause (active && transferPaymentsShown q) False (.cents (paymentTotal q.estimatesPaid))],
    [clause active False (.instruction "Identify each affected shareholder by name, SSN and address. Report ownership percentage including changes, transfer amounts and dates paid."),
     clause (active && ownershipShown q) False (.instruction "Listed ownership and payment detail reconcile.")],
    directRow active "Provide all further information required by FTB.",
    [clause active False (.instruction "FTB must examine for defects as practicable and determine the final transfers within 45 days."),
     clause active False (.deadline cutoff),
     clause (active && q.materiallyDefective && q.ftbDeemsIncurableInPeriod) False (.instruction "FTB may disallow without further action."),
     clause (active && q.ftbDetermination.any (fun d => !inTransferPeriod q d)) False (.review "Check examination and decision timing.")],
    [clause active False (.instruction "Within the 45-day period FTB may first credit other Part 11 liabilities."),
     clause complete False (.cents (companyCredit q))],
    [clause reduced False (.instruction "Prorate the reduced total by stated ownership percentages."),
     clause (reduced && fraction.2 > 0 && fraction.1 % fraction.2 == 0) False (.cents (fraction.1 / fraction.2)),
     clause (reduced && fraction.2 > 0 && fraction.1 % fraction.2 != 0) False (.review "Confirm allocation of fractional cents.")],
    [clause transfers False (.instruction "Treat transfers under Parts 10, 10.2 and 11 as each shareholder's estimate payments on the corporation's original payment dates."),
     clause (transfers && paid.isSome) False (.cents ((paid.map (·.cents)).getD 0)),
     clause (transfers && paid.isSome) False (.deadline ((paid.map (·.posted)).getD q.yearStart)),
     clause (approve && !transfers) False (.review "Check original payment dates and each allocated amount.")],
    [clause active (cap < 50000) (.instruction "At least $500 is required."),
     clause (active && cap < 50000) False (.instruction "Amount below $500. Disallow transfer."),
     clause approve False (.cents cap)],
    [clause active False (.instruction "Furnish every person who held shares during the year a statement of the person's transfer amounts and dates."),
     clause (transfers && q.owners.all statementFurnished) False (.instruction "Statements reconcile to transfers.")]]⟩
def transferExample : CompanyTransfer :=
  let day : Date := ⟨2002,4,15⟩
  let owner (share request paid : Nat) : ShareholderTransfer :=
    ⟨true,true,true,true,share,[⟨day,request⟩],[⟨day,paid⟩],some [⟨day,paid⟩]⟩
  ⟨⟨2002,1,1⟩,⟨2002,12,31⟩,true,⟨2002,6,7⟩,true,true,true,4000000,80000,80000,
   [⟨day,180000⟩],100,[owner 60 87000 30000,owner 40 13000 20000],false,false,false,
   some ⟨2002,7,22⟩,80000,60000,some ⟨2002,7,22⟩,50000,0,0⟩
theorem ownership_reduction_and_exact_minimum :
    let q := transferExample
    transferSchedulesAgree q ∧
    claimAt (decidePlan (companyTransferRows "19365" q)) 8 1 = some (.enacted (.cents 30000)) ∧
    !transferable {q with proposedCredit := 50001} ∧ companyCredit {q with creditOn := some ⟨2002,7,23⟩} = 0 ∧
    !transferMinimumMet {q with netIncomeCents := 5333334} := by decide +kernel
end TaxLaw.StateProcedureLaw
