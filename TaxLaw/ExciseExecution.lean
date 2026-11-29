import TaxLaw.ThirdPartyFreeze
import TaxLaw.CollectorChoice
namespace TaxLaw.ExciseSecurity
open SourceReading Procedure Merchants Lean
structure LevyFacts where
 servedOnHolderAndBranch : Bool
 electronicOnly : Bool
 serviceSupplier : Bool
 received : Date
 earlierTermination : Option Date
 externalExpiry55205 : Option Date
 due : Nat
 eligibleAtService : Nat
 subsequentNonEarningsNonDeposit : List (Date × Nat)
def levyAmount (electronicPermitted excludesSupplier needsExpiry : Bool)
 (x : LevyFacts) : Except String Nat := do
 if !x.servedOnHolderAndBranch || (x.electronicOnly && !electronicPermitted) ||
    (excludesSupplier && x.serviceSupplier) then return 0
 let endAt ← if needsExpiry then
   match x.externalExpiry55205 with
   | some d => pure d
   | none => throw "Section 55205(b) references expiration but does not state a one-year duration."
  else pure (months x.received 12)
 let payments := x.subsequentNonEarningsNonDeposit.filter (fun (d,_) =>
   x.received.stamp < d.stamp && d.stamp < endAt.stamp &&
   !x.earlierTermination.any (fun t => t.stamp ≤ d.stamp))
 return min x.due (x.eligibleAtService + (payments.map Prod.snd).sum)
theorem service_supplier_excluded (x : LevyFacts) (h : x.serviceSupplier) :
 levyAmount true true false x = .ok 0 := by simp [levyAmount,h]; rfl
def mayIssue (a b c : Nat) (chp : Bool) (q : CollectionDates) (d : Date)
 (sheriffOrMarshal toPatrol : Bool) :=
 openClock a b c q d && (sheriffOrMarshal || chp && toPatrol)
def propertySale (byLien interest : Bool) (defaulted owner lien : Bool)
 (a : Amounts) (cost : Nat) :=
 if defaulted && (if byLien then lien else owner) then
   some (a.tax + a.penalty + (if interest then a.interest else 0) + cost)
 else none
theorem no_default_no_seizure (t i o l : Bool) (a : Amounts) (cost : Nat) :
 propertySale t i false o l a cost = none := by simp [propertySale]
def sumDue_30315 : Article "CA:30315" :=
  ⟨onFacts (levyAmount true false false)⟩
def sumDue_32387 : Article "CA:32387" :=
  ⟨sumDue_30315.rule⟩
def sumDue_40155 : Article "CA:40155" :=
  ⟨sumDue_30315.rule⟩
def sumDue_41123_5 : Article "CA:41123.5" :=
  ⟨onFacts (levyAmount true true false)⟩
def sumDue_45605 : Article "CA:45605" :=
  ⟨sumDue_30315.rule⟩
def sumDue_46406 : Article "CA:46406" :=
  ⟨sumDue_30315.rule⟩
def sumDue_50136 : Article "CA:50136" :=
  ⟨sumDue_30315.rule⟩
def sumDue_55205 : Article "CA:55205" :=
  ⟨onFacts (levyAmount true false true)⟩
def sumDue_7855 : Article "CA:7855" :=
  ⟨onFacts (levyAmount false false false)⟩
def sumDue_43444_2 : Article "CA:43444.2" :=
  ⟨sumDue_30315.rule⟩
def levyDue_60407 : Article "CA:60407" :=
  ⟨sumDue_30315.rule⟩
def levyDue_8957 : Article "CA:8957" :=
  ⟨sumDue_30315.rule⟩
def payment_11452 : Article "CA:11452" :=
  ⟨Merchants.levy.rule⟩
def payment_38503 : Article "CA:38503" :=
  ⟨payment_11452.rule⟩
def writ_30341 : Article "CA:30341" :=
  ⟨onFacts (fun q : CollectionDates × Date × Bool × Bool =>
    let (x,today,sheriff,patrol) := q
    mayIssue 36 120 0 false x today sheriff patrol)⟩
def writ_32365 : Article "CA:32365" :=
  ⟨onFacts (fun q : CollectionDates × Date × Bool × Bool =>
    let (x,today,sheriff,patrol) := q
    mayIssue 36 120 120 false x today sheriff patrol)⟩
def writ_38541 : Article "CA:38541" :=
  ⟨writ_32365.rule⟩
def writ_43421 : Article "CA:43421" :=
  ⟨writ_32365.rule⟩
def writ_45501 : Article "CA:45501" :=
  ⟨onFacts (fun q : CollectionDates × Date × Bool × Bool =>
    let (x,today,sheriff,patrol) := q
    mayIssue 36 36 0 false x today sheriff patrol)⟩
def writ_46431 : Article "CA:46431" :=
  ⟨writ_45501.rule⟩
def writ_50125 : Article "CA:50125" :=
  ⟨writ_45501.rule⟩
def writ_55161 : Article "CA:55161" :=
  ⟨onFacts (fun q : CollectionDates × Date × Bool × Bool =>
    let (x,today,sheriff,patrol) := q
    mayIssue 36 120 0 true x today sheriff patrol)⟩
def writ_60451 : Article "CA:60451" :=
  ⟨writ_30341.rule⟩
def writ_7881 : Article "CA:7881" :=
  ⟨writ_30341.rule⟩
def writ_9001 : Article "CA:9001" :=
  ⟨writ_30341.rule⟩
def writ_11501 : Article "CA:11501" :=
  ⟨onFacts (fun q : CollectionDates × Date × Bool × Bool =>
    let (x,today,sheriff,patrol) := q
    mayIssue 48 120 120 false x today sheriff patrol)⟩
def writ_40161 : Article "CA:40161" :=
  ⟨onFacts (fun q : CollectionDates × Date × Bool × Bool =>
    let (x,today,sheriff,patrol) := q
    mayIssue 60 0 0 false x today sheriff patrol)⟩
def writ_41125 : Article "CA:41125" :=
  ⟨writ_40161.rule⟩
def writSeller_7882 : Article "CA:7882" :=
  ⟨direct (fun sheriffOrMarshal : Bool => sheriffOrMarshal) (fun _ => "Writ effect in levy and sale")⟩
def advance_43422 : Article "CA:43422" :=
  ⟨Merchants.expenses.rule⟩
def advance_45502 : Article "CA:45502" :=
  ⟨advance_43422.rule⟩
def advance_46432 : Article "CA:46432" :=
  ⟨advance_43422.rule⟩
def advance_50126 : Article "CA:50126" :=
  ⟨advance_43422.rule⟩
def advance_55162 : Article "CA:55162" :=
  ⟨advance_43422.rule⟩
def mustPay_30342 : Article "CA:30342" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (completed,comparableFee) := q
    if completed then some (comparableFee,"Pay warrant costs. Agency approves publication fees.") else none)⟩
def mustPay_40162 : Article "CA:40162" :=
  ⟨mustPay_30342.rule⟩
def mustPay_41126 : Article "CA:41126" :=
  ⟨mustPay_30342.rule⟩
def obligation_50127 : Article "CA:50127" :=
  ⟨onFacts (fun q : Nat × Nat × Nat =>
    let (fee,commission,expense) := q
    fee + commission + expense)⟩
def publicAuction_30355 : Article "CA:30355" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Amounts × Nat =>
    let (defaulted,owner,lien,a,costs) := q
    propertySale true true defaulted owner lien a costs)⟩
def publicAuction_32371 : Article "CA:32371" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Amounts × Nat =>
    let (defaulted,owner,lien,a,costs) := q
    propertySale false false defaulted owner lien a costs)⟩
def publicAuction_43431 : Article "CA:43431" :=
  ⟨publicAuction_32371.rule⟩
def publicAuction_45551 : Article "CA:45551" :=
  ⟨publicAuction_32371.rule⟩
def publicAuction_46441 : Article "CA:46441" :=
  ⟨publicAuction_32371.rule⟩
def publicAuction_50128 : Article "CA:50128" :=
  ⟨publicAuction_32371.rule⟩
def publicAuction_55181 : Article "CA:55181" :=
  ⟨publicAuction_32371.rule⟩
def publicAuction_60461 : Article "CA:60461" :=
  ⟨publicAuction_30355.rule⟩
def publicAuction_7891 : Article "CA:7891" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Amounts × Nat =>
    let (defaulted,owner,lien,a,costs) := q
    propertySale false true defaulted owner lien a costs)⟩
def publicAuction_9011 : Article "CA:9011" :=
  ⟨publicAuction_30355.rule⟩
def debtorProperty_11511 : Article "CA:11511" :=
  ⟨onFacts (fun q : Date × Date × Bool × Amounts × Nat =>
    let (late,sale,owner,a,costs) := q
    propertySale false true (withinMonths late 48 sale) owner false a costs)⟩
def debtorProperty_38551 : Article "CA:38551" :=
  ⟨onFacts (fun q : Date × Date × Bool × Amounts × Nat =>
    let (late,sale,owner,a,costs) := q
    propertySale false true (withinMonths late 36 sale) owner false a costs)⟩
def privateSale_60462_5 : Article "CA:60462.5" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Amounts × Nat =>
    let (underLien,motor,qualified,a,costs) := q
    if underLien && motor && (!true || qualified) then some (full a + costs) else none)⟩
def privateSale_9012_5 : Article "CA:9012.5" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Amounts × Nat =>
    let (underLien,motor,qualified,a,costs) := q
    if underLien && motor && (!false || qualified) then some (full a + costs) else none)⟩
end TaxLaw.ExciseSecurity
