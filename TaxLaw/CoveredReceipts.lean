import TaxLaw.MarketEntries
import TaxLaw.ExitReturn
import TaxLaw.BusinessDays

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

structure Contribution708 where
  beforeValue : Nat
  coveredAddition : Nat
  otherAddition : Nat
  coveredAlreadyTaxed : Nat := 0
  deriving Repr, ToJson, FromJson

def updateRatio708 (old : Nat × Nat) (a : Contribution708) : Option (Nat × Nat) := do
  let covered := a.beforeValue*old.1+a.coveredAddition*old.2
  let taxed := old.2*a.coveredAlreadyTaxed
  guard (taxed≤covered)
  let total := old.2*(a.beforeValue+a.coveredAddition+a.otherAddition)
  if total==0 then return (0,1)
  let g := Nat.gcd (covered-taxed) total
  return ((covered-taxed)/g,total/g)

structure ForeignTrust708 where
  contributionHistory : List Contribution708
  untraceablePartOfThisReceipt : Nat := 0
  deriving Repr, ToJson, FromJson

def trustPart708 (x : ForeignTrust708) (receipt : Nat) : Option Nat := do
  let missing := x.untraceablePartOfThisReceipt
  guard (missing≤receipt && (receipt==missing || !x.contributionHistory.isEmpty))
  let (n,d) ← x.contributionHistory.foldlM updateRatio708 (0,1)
  return missing + ((receipt-missing)*n + d/2)/d

inductive Status2801 where
  | thisYear (test : International.ExitTest) (againSubjectToWorldwideIncome : Bool)
  | established (dateOfExit : Date) (coveredAtGiftOrImmediatelyBeforeDeath : Bool)
  deriving Repr, ToJson, FromJson

def liableExitAt (q : Status2801) (onDate : Date) : Option Bool := do
  match q with
  | .established d covered =>
    guard d.valid
    return covered && (Date.mk 2008 6 17).stamp≤d.stamp && d.stamp≤onDate.stamp
  | .thisYear t again =>
    guard (International.validExit t && International.exited25 t)
    let d ← International.expatriation t.how
    return International.coveredPeriod t again && d.stamp≤onDate.stamp

inductive RecipientOf708 where
  | individual | domestic | nonElecting | electing | firstElection | migrant | nonUS
  deriving DecidableEq, Repr, ToJson, FromJson

def taxpayer708 : RecipientOf708 → International.Recipient708
  | .individual => .americanCitizenOrDomiciled
  | .nonElecting | .nonUS => .notYetSubject
  | _ => .domesticOrElectingTrust

inductive Source708 where
  | directOrIndirect (donor : Status2801)
  | foreignDistribution (trust : ForeignTrust708) (includedIncome : Nat)
  deriving Repr, ToJson, FromJson

structure AnnualReceipt where
  source : Source708
  received : Date
  death : Option Date := none
  netAcquired : Nat
  taxableGiftOrInEstateAndReportedTimely : Bool := false
  hypotheticalMaritalOrCharity : Nat := 0
  documentedForeignGiftOrEstateTaxesNetOfRefunds : Nat := 0
  deriving Repr, ToJson, FromJson

structure AnnualCovered where
  person : RecipientOf708
  receipts : List AnnualReceipt
  priorDecember31 : Option (Nat × ForeignTrust708) := none
  paidOrAccruedForTheseTransfersCents : Nat := 0
  holidays : List Date := []
  deriving Repr, ToJson, FromJson

structure AttributedReceipt where
  legacy : International.Transfer708
  trust : Bool
  trustIncome : Nat
  due : Date

def classify708 (who : RecipientOf708) (v : AnnualReceipt) : Option AttributedReceipt := do
  let onDate := v.death.getD v.received
  guard (onDate.valid && v.received.valid2025 && onDate.stamp≤v.received.stamp)
  let (fromCovered,part,trust,income) ← match v.source with
    | .directOrIndirect d => do
      pure (← liableExitAt d onDate,v.netAcquired,false,0)
    | .foreignDistribution t included => do
      guard (included≤v.netAcquired)
      pure (true,← trustPart708 t v.netAcquired,true,included)
  guard (v.hypotheticalMaritalOrCharity≤part)
  let x := International.Transfer708.mk (taxpayer708 who) fromCovered part
    v.taxableGiftOrInEstateAndReportedTimely v.hypotheticalMaritalOrCharity
    v.documentedForeignGiftOrEstateTaxesNetOfRefunds
  let due := Date.mk (max 2026 (onDate.year+2)) 6 15
  return ⟨x,trust,min income (International.received708 x),due⟩

structure CoveredReport where
  received2025 : Nat
  formerTrustCoveredAtConversion : Nat
  formerTrustDistributions : Nat
  taxable : Nat
  creditCents : Nat
  dueCents : Nat
  trustIncomePortion : Nat
  deduction164Cents : Nat
  mustFile : Bool
  earliestReceiptDeadline : Option Date
  differingDeadlinesReview : Bool
  deriving Repr, DecidableEq, ToJson

def covered2025 (x : AnnualCovered) : Option CoveredReport := do
  let rows ← x.receipts.mapM (classify708 x.person)
  let converting := x.person==.migrant || x.person==.firstElection
  guard (converting==x.priorDecember31.isSome)
  let prior ← match x.priorDecember31 with
    | none => pure 0
    | some (n,t) => trustPart708 t n
  let current := (rows.map (fun v => International.received708 v.legacy)).sum
  let legacy := International.Transfer708.mk (taxpayer708 x.person) true prior false 0 0
  let (taxable,tax) := International.annual708 (legacy::rows.map (·.legacy))
  guard (x.paidOrAccruedForTheseTransfersCents≤tax)
  let distributions := ((rows.filter (·.trust)).map (fun v => International.received708 v.legacy)).sum
  let income := (rows.map (·.trustIncome)).sum
  let total := current+prior
  let deduct := (x.paidOrAccruedForTheseTransfersCents*income + total/2)/max 1 total
  let report := taxable>0 || converting
  let normal := Date.mk 2027 6 15
  let short := Date.mk 2026 6 15
  let dates := if converting then
      [if x.person==.migrant || current==0 then short else normal]
    else (rows.filter (fun v => International.received708 v.legacy>0)).map (·.due)
  let actual ← dates.mapM (fun d => Returns.following d x.holidays)
  let earliest := actual.foldl (fun a b => if b.stamp<a.stamp then b else a) (actual.headD normal)
  return ⟨current,prior,distributions,taxable,taxable*40-tax,tax,income,deduct,report,
      if report then some earliest else none, report && actual.any (· != earliest)⟩

def coveredReceiptRows (x : AnnualCovered) : TradeRows :=
  let r := covered2025 x
  let taxed := r.any (·.mustFile)
  let amount := fun (f : CoveredReport → Nat) => (r.map f).getD 0
  let domestic := taxpayer708 x.person == .domesticOrElectingTrust
  let validTransfer := fun v => (classify708 x.person v).any
    (fun a => International.received708 a.legacy>0)
  let received := x.receipts.filter validTransfer
  let shown := x.receipts.filter (·.taxableGiftOrInEstateAndReportedTimely)
  [[ratioIf r.isSome (amount (·.dueCents)) 100,checkIf r.isNone "Verify exit, trust history and dates"],
   [ratioIf taxed 40 100],[valueIf taxed (amount (fun a => a.received2025+a.formerTrustCoveredAtConversion))],
   [traceIf taxed "Recipient pays",dateIf taxed ((r.bind (·.earliestReceiptDeadline)).getD ⟨2027,6,15⟩),
    checkIf (r.any (·.differingDeadlinesReview)) "One annual return with more than one receipt deadline"],
   [valueIf r.isSome (amount (·.taxable))],[ratioIf r.isSome (amount (·.creditCents)) 100],
   [countIf r.isSome received.length],[countIf r.isSome (received.filter (·.death.isNone)).length],
   [countIf r.isSome (received.filter (·.death.isSome)).length],
   [traceIf (!shown.isEmpty) "Exclude transfers reported as required"],
   [countIf r.isSome (shown.filter (·.death.isNone)).length],[countIf r.isSome (shown.filter (·.death.isSome)).length],
   [valueIf r.isSome ((x.receipts.map (·.hypotheticalMaritalOrCharity)).sum:Nat)],
   [traceIf domestic "Domestic treatment"],[traceIf domestic "Same rule as citizen"],
   [ratioIf (domestic && taxed) (amount (·.dueCents)) 100],
   [valueIf r.isSome (amount (·.formerTrustDistributions))],[ratioIf taxed (amount (·.deduction164Cents)) 100],
   [traceIf (x.person==.electing || x.person==.firstElection) "Election for §2801 only, revocation requires consent"],
   [traceIf (!received.isEmpty) "Covered status under §877A(g)(1)"]]

def annualReceiptRule (k : String) (q : AnnualCovered) : Option (Resolution CoveredReport) := do
  guard (k=="US:2801")
  let r ← covered2025 q
  return .onlyWhen true r r

theorem annualReceipt_exact (k : String) (q : AnnualCovered) (r : CoveredReport) :
    resolve (annualReceiptRule k) q = some r ↔ permits (annualReceiptRule k) q r :=
  prescribed_effect _ _ _

def halfForeign : ForeignTrust708 := ⟨[⟨0,30000,0,0⟩,⟨50000,0,50000,0⟩],0⟩

def mixedCovered2025 : AnnualCovered :=
  let t := (International.relinquish true false).test
  let g : AnnualReceipt := {source := .directOrIndirect (.thisYear t false),received := ⟨2025,8,2⟩,netAcquired := 30000}
  let f : AnnualReceipt := {
    source := .foreignDistribution halfForeign 18000,received := ⟨2025,11,4⟩,netAcquired := 40000,
    documentedForeignGiftOrEstateTaxesNetOfRefunds := 2400}
  {person := .individual,receipts := [g,f],paidOrAccruedForTheseTransfersCents := 1000000}

def firstForeignElection : AnnualCovered :=
  {person := .firstElection,receipts := [],priorDecember31 := some (120000,halfForeign)}

theorem single_exclusion_for_trust_and_gift :
    (covered2025 mixedCovered2025).map (fun v => (v.taxable,v.dueCents,v.deduction164Cents)) =
      some (31000,1000000,360000) := by decide +kernel

theorem trust_election_deadline :
    (covered2025 firstForeignElection).bind (·.earliestReceiptDeadline) = some ⟨2026,6,15⟩ ∧
    (covered2025 mixedCovered2025).bind (·.earliestReceiptDeadline) = some ⟨2027,6,15⟩ := by decide +kernel

theorem unknown_foreign_ratio_fully_counted :
    trustPart708 ⟨[],20000⟩ 20000 = some 20000 := by decide +kernel

inductive AnnualExpatriateQuestions where
  | receipts (facts : AnnualCovered)
  deriving Repr, ToJson, FromJson

def coveredReceiptsPlan : AnnualExpatriateQuestions → Plan TradeEffect
  | .receipts x => ⟨"US:2801",coveredReceiptRows x⟩

abbrev coveredReceiptsRule := readPlan coveredReceiptsPlan
theorem coveredReceipts_cases (k : String) (x : AnnualExpatriateQuestions) (v : Judgments TradeEffect) :
    resolve (coveredReceiptsRule k) x = some v ↔ permits (coveredReceiptsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
