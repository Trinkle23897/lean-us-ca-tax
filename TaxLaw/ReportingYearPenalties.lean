import TaxLaw.MarketEntries
import TaxLaw.StatementPair

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

inductive ReportedItem where
  | s6041 | s6042 | s6044 | s6049 | s6050A | s6050N | s6051
  | s6050R | s110d | services6041A | directSales | s6043A | broker6045 | reporting6045d
  | s6045B | interest6050H | additional6050Hh | cash6050I | clerk6050Ig | s6050J | s6050K
  | s6050L | s6050P | s6050Q | s6050S | s6050T | s6052 | s6050V
  | s6053 | s1060 | s4101 | s338 | s264 | s6050U | s6039
  | s6050W | s6055 | s6056 | s6050Y | s6045A | s6050Z | s6050AA
  | s408i | s6047d | s6035 | foreignWithholding | s6031 | s6034A | s6037b
  | s6048b | s6226a2 | s6039K | s6039L | partnerSchedule
  deriving Repr, DecidableEq, ToJson, FromJson

/-- Category includes the precise statutory duty, e.g. regular §6045
    brokerage versus a §6045(d) return. -/
def reportingMethods (recipient : Bool) : List ReportedItem :=
  if recipient then
  [.s6031,.s6034A,.s6037b,.s6039,.s6041,.services6041A,.directSales,
   .s6042,.s6043A,.s6044,.broker6045,.reporting6045d,.s6045A,.s6045B,
   .s6049,.s6050A,.interest6050H,.additional6050Hh,.cash6050I,.clerk6050Ig,.s6050J,
   .s6050K,.s6050L,.s6050N,.s6050P,.s6050Q,.s6050R,.s6051,
   .s6052,.s6053,.s6048b,.s408i,.s6047d,.s6050S,.s264,
   .s6050T,.s6050U,.s6050W,.s6055,.s6056,.s6035,.s6226a2,
   .s6050Y,.s6050Z,.s6050AA,.s6039K,.s6039L,.foreignWithholding]
  else
  [.s6041,.s6042,.s6044,.s6049,.s6050A,.s6050N,.s6051,
   .s6050R,.s110d,.services6041A,.directSales,.s6043A,.broker6045,.reporting6045d,
   .s6045B,.interest6050H,.additional6050Hh,.cash6050I,.clerk6050Ig,.s6050J,.s6050K,
   .s6050L,.s6050P,.s6050Q,.s6050S,.s6050T,.s6052,.s6050V,
   .s6053,.s1060,.s4101,.s338,.s264,.s6050U,.s6039,
   .s6050W,.s6055,.s6056,.s6050Y,.s6045A,.s6050Z,.s6050AA,
   .s408i,.s6047d,.s6035,.foreignWithholding,.partnerSchedule]

def intentionalBasis (recipient : Bool) : ReportedItem → Preparers.AmountBasis
  | .broker6045 | .s6050K | .s6050L => .percentage5
  | .directSales | .s6050J | .interest6050H => .floorOnly
  | .clerk6050Ig | .additional6050Hh => if recipient then .other else .floorOnly
  | .cash6050I => if recipient then .other else .cashReturn6050I
  | .s6050V => .contractValue
  | _ => .other

/-- Each group represents distinct homogeneous returns. For duplicate defects
    combine all defects on a return and supply the last effective correction.
    Amounts are gross reportable dollars, cash, or contract benefit per return. -/
structure DocumentErrors where
  duty : ReportedItem
  count : Nat
  dueWithExtension : California.Date
  late : Bool := false
  incorrect : Bool := false
  corrected : Option California.Date := none
  disregard : Bool := false
  amountDollars : Nat := 0
  reasonableNonwillful : Bool := false
  amountOnly : Bool := false
  errorCents : Nat := 0
  withholdingErrorCents : Nat := 0
  correctionElectedOrException : Bool := false
  onlyElectronicMethod : Bool := false
  mandatory6011e4 : Bool := false
  allocatedMediaException : Nat := 0
  -- Effective categorization under §§301.6721-1(b)(6), (d)(4) and 301.6722-1.
  augustRule : Bool := false
  tinOnly6050SAndCertifiedInstitution : Bool := false
  distributionRolloverAndReliedOnCertification : Bool := false
  actualKnowledge : Bool := false
  deriving Repr, ToJson, FromJson

def waivedDocument (q : DocumentErrors) :=
  q.reasonableNonwillful || (q.duty == .s6050S && q.tinOnly6050SAndCertifiedInstitution) ||
    ((q.duty == .s6047d || q.duty == .s408i) &&
      q.distributionRolloverAndReliedOnCertification && !q.actualKnowledge)
def correctionsWindow (q : DocumentErrors) : Preparers.Window :=
  if !(q.late || q.incorrect || q.onlyElectronicMethod) then .noneNeeded else
  match q.corrected with
  | none => .laterOrUncorrected
  | some d =>
    if d.stamp ≤ q.dueWithExtension.stamp then .noneNeeded
    else if d.stamp ≤ (California.Statute.plusDays 30 q.dueWithExtension).stamp then .days30
    else if q.augustRule && d.stamp ≤ q.dueWithExtension.year*10000+801 then .byAugust else .laterOrUncorrected

def returnDefect (recipient : Bool) (q : DocumentErrors) : Preparers.Fault :=
  let waived := waivedDocument q
  ⟨q.count-q.allocatedMediaException, q.disregard && !waived, intentionalBasis recipient q.duty,
   q.amountDollars, waived, q.incorrect && q.amountOnly && !q.late && !q.onlyElectronicMethod,
   q.errorCents,q.withholdingErrorCents,q.correctionElectedOrException,correctionsWindow q,0⟩
structure FilingSet where
  totalRequired : Nat
  groups : List DocumentErrors
  deriving Repr, ToJson, FromJson
inductive OtherNotice where
  | sale6050K | tinOnForm | tinToOther | otherTinOnForm | mailingAndTin | tinToRecipient
  deriving Repr, DecidableEq, ToJson, FromJson
structure InformationYear where
  dueYear : Nat
  -- Average computed under §448(c)(2)–(3), including aggregation and short periods.
  averagePriorGroupReceiptsCents : Nat
  agency : FilingSet
  payees : FilingSet
  otherFailures : List OtherNotice := []
  deriving Repr, ToJson, FromJson
def informationSmall (x : InformationYear) := decide (x.averagePriorGroupReceiptsCents ≤ 500000000)
def reportedFailures (x : InformationYear) (recipient : Bool) :=
  if recipient then x.payees else x.agency
/-- Filing year 2025 rates from Rev. Proc. 2023-34 §§3.58–59.
    The 2026 branch reuses the project schedules in StatementPenalty. -/
def normal2025 (a : Preparers.Annual) :=
  let small := a.smallReceiptsRule
  let n := fun w => Preparers.category w a.failures
  min (if small then 1329000 else 3987000)
    (min (if small then 232500 else 664500) (60*n .days30) +
     min (if small then 664500 else 1993500) (130*n .byAugust) + 330*n .laterOrUncorrected)
def intentional2025 (f : Preparers.Fault) :=
  let n := f.affectedDollarsPerEntry
  match f.basis with
  | .other | .contractValue => max 66000 (10*n)
  | .percentage5 => max 66000 (5*n)
  | .floorOnly => 66000
  | .cashReturn6050I => max 3322000 (100*min n 132500)

/-- Count relief is limited to timely submissions with a qualifying
    August correction. Allocate by tier. Both capped tier charges are
    concave in their own counts, so one of the two endpoint allocations
    minimizes the total even when a tier is capped. -/
def allocateCorrections (recipient : Bool) (limit : Nat) :
    List DocumentErrors → List Preparers.Fault
  | [] => []
  | f :: rest =>
    let t := returnDefect recipient f
    let eligible := f.augustRule && f.incorrect && !f.late && !t.intentionalDisregard &&
      f.corrected.any (fun d => d.stamp ≤ f.dueWithExtension.year*10000+801)
    let free := if eligible then min limit (Preparers.chargeable t) else 0
    { t with numberIndependentlyAllocated6721c1Or6722c1 := free } ::
      allocateCorrections recipient (limit-free) rest
def normalAmount (year : Nat) (q : Preparers.Annual) :=
  if year == 2025 then normal2025 q else Preparers.totalNormal q
/-- §6724(c). Preserve explicit allocations and use the remaining
electronic-filing exception in submission order. -/
def exemptMediaOnly (left : Nat) : List DocumentErrors → List DocumentErrors
  | [] => []
  | q :: rest =>
    let eligible := q.onlyElectronicMethod && !q.mandatory6011e4 && !waivedDocument q &&
      correctionsWindow q != .noneNeeded
    let extra := if eligible then min left (q.count-q.allocatedMediaException) else 0
    {q with allocatedMediaException := q.allocatedMediaException+extra} ::
      exemptMediaOnly (left-extra) rest

def exemptAgencyMedia (x : InformationYear) :=
  let allocated := (x.agency.groups.map (·.allocatedMediaException)).sum
  exemptMediaOnly (10-allocated) x.agency.groups

def normalizedFaults (x : InformationYear) (recipient : Bool) : Preparers.Annual :=
  let q := reportedFailures x recipient
  let groups := if recipient then q.groups else exemptAgencyMedia x
  let (early,rest) := groups.partition (fun e => correctionsWindow e == .days30)
  let charge (gs : List DocumentErrors) : Preparers.Annual :=
    ⟨informationSmall x, q.totalRequired, allocateCorrections recipient (Preparers.countExempt q.totalRequired) gs,true⟩
  let a := charge (early ++ rest)
  let b := charge (rest ++ early)
  if normalAmount x.dueYear a < normalAmount x.dueYear b then a else b
def validFailures (x : InformationYear) (recipient : Bool) :=
  let p := reportedFailures x recipient
  (p.groups.map (·.count)).sum ≤ p.totalRequired &&
  (p.groups.map (·.allocatedMediaException)).sum ≤ 10 &&
  p.groups.all (fun q =>
    (reportingMethods recipient).contains q.duty &&
    q.dueWithExtension.year == x.dueYear && q.dueWithExtension.valid && q.corrected.all California.Date.valid &&
    !(q.disregard && q.reasonableNonwillful) && q.allocatedMediaException ≤ q.count &&
    (!q.onlyElectronicMethod || (!recipient && !q.incorrect && !q.late)) &&
    (q.allocatedMediaException == 0 || (q.onlyElectronicMethod && !q.mandatory6011e4))) &&
  Preparers.consistent (normalizedFaults x recipient)

structure InformationCharge where
  correctedIn30 : Nat
  correctedByAugust : Nat
  otherOrdinary : Nat
  ordinaryDollars : Nat
  disregardCents : Nat
  totalCents : Nat
  deriving Repr, DecidableEq, ToJson
def statementCharge (x : InformationYear) (recipient : Bool) : InformationCharge :=
  let q := normalizedFaults x recipient
  let n := fun w => Preparers.category w q.failures
  let normal := normalAmount x.dueYear q
  let intent := if x.dueYear == 2025 then
      ((q.failures.filter (·.intentionalDisregard)).map (fun f => Preparers.chargeable f * intentional2025 f)).sum
    else Preparers.totalDisregard recipient q
  ⟨n .days30,n .byAugust,n .laterOrUncorrected,normal,intent,100*normal+intent⟩
structure ReportingBill where
  agency : InformationCharge
  recipient : InformationCharge
  otherDollars : Nat
  totalCents : Nat
  deriving Repr, DecidableEq, ToJson
def assessReporting (x : InformationYear) : Option ReportingBill := do
  guard ((x.dueYear == 2025 || x.dueYear == 2026) && validFailures x false && validFailures x true)
  let a := statementCharge x false
  let b := statementCharge x true
  let n := min 100000 (50*x.otherFailures.length)
  return ⟨a,b,n,a.totalCents+b.totalCents+100*n⟩
def reportingCash : DocumentErrors :=
  { duty := .cash6050I, count := 1, dueWithExtension := ⟨2026,4,15⟩, disregard := true, late := true,
    amountDollars := 140000 }
def reportingExample : InformationYear :=
  ⟨2026,500000000,⟨100,[reportingCash]⟩,⟨100,[reportingCash]⟩,[]⟩
def withholdingDefect (election : Bool) : DocumentErrors :=
  { duty := .s6051, count := 11, dueWithExtension := ⟨2026,2,2⟩, incorrect := true, amountOnly := true,
    errorCents := 10000, withholdingErrorCents := 2500, correctionElectedOrException := election }
theorem electronic_filing_exception_covers_first_ten :
    let forms : DocumentErrors := {
      duty := .s6041, count := 12, dueWithExtension := ⟨2026,1,31⟩, onlyElectronicMethod := true }
    let x := {reportingExample with agency := ⟨12,[forms]⟩}
    (assessReporting x).map (·.agency.otherOrdinary) = some 2 ∧
      (assessReporting {x with agency := ⟨12,[{forms with mandatory6011e4 := true}]⟩}).map
        (·.agency.otherOrdinary) = some 12 := by decide +kernel

theorem return_and_payee_differ_on_cash :
    (statementCharge reportingExample false).disregardCents = 13650000 ∧
    (statementCharge reportingExample true).disregardCents = 1400000 := by decide +kernel
theorem election_changes_withholding_statement :
    Preparers.chargeable (returnDefect true (withholdingDefect false)) = 0 ∧
    Preparers.chargeable (returnDefect true (withholdingDefect true)) = 11 := by decide +kernel
theorem correction_windows_inclusive :
    correctionsWindow {reportingCash with corrected := some ⟨2026,5,15⟩} = .days30 ∧
    correctionsWindow {reportingCash with corrected := some ⟨2026,5,16⟩} = .laterOrUncorrected :=
  by decide +kernel


def augustCorrection (n : Nat) : DocumentErrors :=
  {duty := .s6051, count := n, incorrect := true, augustRule := true,
   dueWithExtension := ⟨2026,2,2⟩, corrected := some ⟨2026,8,1⟩}
def tierExample : InformationYear :=
  ⟨2026,1,⟨2000,[{augustCorrection 12 with corrected := some ⟨2026,2,12⟩},augustCorrection 7]⟩,⟨0,[]⟩,[]⟩
theorem higher_tier_absorbs_count_relief :
    (statementCharge tierExample false).ordinaryDollars = 540 := by decide +kernel

def incorrectAgencyReturnRows (x : InformationYear) : TradeRows :=
  let recipient := false
  let both := assessReporting x
  let valid := both.isSome
  let v := statementCharge x recipient
  let q := normalizedFaults x recipient
  let entries := (reportedFailures x recipient).groups
  let old := x.dueYear == 2025
  let small := informationSmall x
  let ok (b : Bool) := traceIf (valid && b) "Applicable category"
  let intent := ratioIf valid v.disregardCents 100
  let basis (t : Preparers.AmountBasis) := ok (q.failures.any (fun f => f.basis == t && f.intentionalDisregard))
  let shortCap : Nat := if small then (if old then 232500 else 239000) else if old then 664500 else 683000
  let augustCap : Nat := if small then (if old then 664500 else 683000) else if old then 1993500 else 2049000

  List.flatten
    [[[ratioIf valid v.totalCents 100],
      [ok (!q.failures.isEmpty)],
      [ok (entries.any (·.late))],
      [ok (entries.any (·.incorrect))],
      [countIf valid v.correctedIn30],
      [valueIf valid 60],
      [valueIf valid shortCap],
      [countIf valid v.correctedByAugust],
      [valueIf valid 130],
      [valueIf valid augustCap]],
     List.replicate 5 [countIf valid (q.failures.map (·.numberIndependentlyAllocated6721c1Or6722c1)).sum],
     [[countIf valid (Preparers.countExempt q.countAllRequired)],
      [countIf valid 10],
      [countIf valid (q.countAllRequired / 200)],
      [ok (q.failures.any Preparers.harmless)],
      [ok (q.failures.any Preparers.harmless)],
      [valueIf true 100],
      [valueIf true 25],
      [ok (q.failures.any Preparers.harmless)],
      [ok (entries.any (·.correctionElectedOrException))],
      [checkIf true "Regulatory anti-abuse limits"],
      [ok small],
      [valueIf small (if old then 1329000 else 1366000 : Nat)],
      [valueIf small shortCap],
      [valueIf small augustCap],
      [ok small],
      [checkIf true "§448(c)(2) and (3)"],
      [intent],
      [intent],
      [valueIf valid (if old then 660 else 680 : Nat)],
      [basis .other],
      [basis .percentage5],
      [basis .cashReturn6050I],
      [valueIf valid (if old then 33220 else 34150 : Nat)],
      [valueIf valid (if old then 132500 else 136500 : Nat)],
      [basis .contractValue]],
     List.replicate 3 [intent],
     List.replicate 4 [valueIf valid v.ordinaryDollars]]

def incorrectStatementRows (x : InformationYear) : TradeRows :=
  let recipient := true
  let both := assessReporting x
  let valid := both.isSome
  let v := statementCharge x recipient
  let q := normalizedFaults x recipient
  let entries := (reportedFailures x recipient).groups
  let old := x.dueYear == 2025
  let small := informationSmall x
  let ok (b : Bool) := traceIf (valid && b) "Applicable category"
  let intent := ratioIf valid v.disregardCents 100
  let basis (t : Preparers.AmountBasis) := ok (q.failures.any (fun f => f.basis == t && f.intentionalDisregard))
  let shortCap : Nat := if small then (if old then 232500 else 239000) else if old then 664500 else 683000
  let augustCap : Nat := if small then (if old then 664500 else 683000) else if old then 1993500 else 2049000

  List.flatten
    [[[ratioIf valid v.totalCents 100],
      [ok (!q.failures.isEmpty)],
      [ok (entries.any (·.late))],
      [ok (entries.any (·.incorrect))],
      [countIf valid v.correctedIn30],
      [valueIf valid 60],
      [valueIf valid shortCap],
      [countIf valid v.correctedByAugust],
      [valueIf valid 130],
      [valueIf valid augustCap]],
     List.replicate 5 [countIf valid (q.failures.map (·.numberIndependentlyAllocated6721c1Or6722c1)).sum],
     [[countIf valid (Preparers.countExempt q.countAllRequired)],
      [countIf valid 10],
      [countIf valid (q.countAllRequired / 200)],
      [ok (q.failures.any Preparers.harmless)],
      [ok (q.failures.any Preparers.harmless)],
      [valueIf true 100],
      [valueIf true 25],
      [ok (q.failures.any Preparers.harmless)],
      [ok (entries.any (·.correctionElectedOrException))],
      [checkIf true "Regulatory anti-abuse limits"],
      [ok small],
      [valueIf small (if old then 1329000 else 1366000 : Nat)],
      [valueIf small shortCap],
      [valueIf small augustCap],
      [ok small],
      [intent],
      [intent],
      [valueIf valid (if old then 660 else 680 : Nat)],
      [basis .other],
      [basis .percentage5]],
     List.replicate 3 [intent],
     List.replicate 4 [valueIf valid v.ordinaryDollars]]

def statementCategoriesRows (x : InformationYear) : TradeRows :=
  let both := assessReporting x
  let valid := both.isSome
  let ok (b : Bool) := traceIf (valid && b) "Applicable category"
  let allEntries := x.agency.groups ++ x.payees.groups
  let agency (ks : List ReportedItem) := ok (x.agency.groups.any (fun f => ks.contains f.duty))
  let payee (ks : List ReportedItem) := ok (x.payees.groups.any (fun f => ks.contains f.duty))
  let other (n : OtherNotice) := ok (x.otherFailures.contains n)

  List.flatten
    [[[ok (allEntries.any (·.reasonableNonwillful))],
      [traceIf both.isSome "Pay on demand"],
      [countIf both.isSome ((exemptAgencyMedia x).map (·.allocatedMediaException)).sum]],
     List.replicate 3 [countIf both.isSome x.agency.totalRequired],
     [[agency [.s6041]],
      [agency [.s6042]],
      [agency [.s6044]],
      [agency [.s6049]],
      [agency [.s6050A]],
      [agency [.s6050N]],
      [agency [.s6051]],
      [agency [.s6050R]],
      [agency [.s110d]],
      [countIf both.isSome x.agency.totalRequired],
      [agency [.services6041A,.directSales]],
      [agency [.s6043A]],
      [agency [.broker6045,.reporting6045d]],
      [agency [.s6045B]],
      [agency [.interest6050H,.additional6050Hh]],
      [agency [.cash6050I,.clerk6050Ig]],
      [agency [.s6050J]],
      [agency [.s6050K]],
      [agency [.s6050L]],
      [agency [.s6050P]],
      [agency [.s6050Q]],
      [agency [.s6050S]],
      [agency [.s6050T]],
      [agency [.s6052]],
      [agency [.s6050V]],
      [agency [.s6053]],
      [agency [.s1060]],
      [agency [.s4101]],
      [agency [.s338]],
      [agency [.s264]],
      [agency [.s6050U]],
      [agency [.s6039]],
      [agency [.s6050W]],
      [agency [.s6055]],
      [agency [.s6056]],
      [agency [.s6050Y]],
      [agency [.s6045A]],
      [agency [.s6050Z]],
      [agency [.s6050AA]],
      [countIf both.isSome x.agency.totalRequired],
      [agency [.s408i]],
      [agency [.s6047d]],
      [agency [.s6035]],
      [agency [.foreignWithholding]],
      [countIf both.isSome x.payees.totalRequired],
      [payee [.s6031,.s6034A,.s6037b]],
      [payee [.s6039]],
      [payee [.s6041]],
      [payee [.services6041A,.directSales]],
      [payee [.s6042]],
      [payee [.s6043A]],
      [payee [.s6044]],
      [payee [.broker6045,.reporting6045d]],
      [payee [.s6045A]],
      [payee [.s6045B]],
      [payee [.s6049]],
      [payee [.s6050A]],
      [payee [.interest6050H,.additional6050Hh]],
      [payee [.cash6050I,.clerk6050Ig]],
      [payee [.s6050J]],
      [payee [.s6050K]],
      [payee [.s6050L]],
      [payee [.s6050N]],
      [payee [.s6050P]],
      [payee [.s6050Q]],
      [payee [.s6050R]],
      [payee [.s6051]],
      [payee [.s6052]],
      [payee [.s6053]],
      [payee [.s6048b]],
      [payee [.s408i]],
      [payee [.s6047d]],
      [payee [.s6050S]],
      [payee [.s264]],
      [payee [.s6050T]],
      [payee [.s6050U]],
      [payee [.s6050W]],
      [payee [.s6055]],
      [payee [.s6056]],
      [payee [.s6035]],
      [payee [.s6226a2]],
      [payee [.s6050Y]],
      [payee [.s6050Z]],
      [payee [.s6050AA]],
      [payee [.s6039K]],
      [payee [.s6039L]],
      [payee [.foreignWithholding]],
      [countIf both.isSome x.otherFailures.length],
      [other .sale6050K],
      [ok (x.otherFailures.any (fun z => z == .tinOnForm || z == .tinToOther || z == .otherTinOnForm))],
      [other .tinOnForm],
      [other .tinToOther],
      [other .otherTinOnForm],
      [ok (x.otherFailures.any (fun z => z == .mailingAndTin || z == .tinToRecipient))],
      [other .mailingAndTin],
      [other .tinToRecipient],
      [traceIf true "Effective due date includes extensions"],
      [agency [.partnerSchedule]],
      [ok (allEntries.any (fun t => t.duty == .s6050S && t.tinOnly6050SAndCertifiedInstitution))]],
     List.replicate 5 [ok (allEntries.any (fun t => (t.duty == .s6047d || t.duty == .s408i) && t.distributionRolloverAndReliedOnCertification && !t.actualKnowledge))]]

def annualStatementsCalcRule (k : String) (x : InformationYear) : Option (Resolution ReportingBill) := do
  guard (["US:6721","US:6722","US:6724"].contains k)
  let r ← assessReporting x
  return .onlyWhen true r r

theorem annualStatementsCalc_exact (k : String) (x : InformationYear) (r : ReportingBill) :
    resolve (annualStatementsCalcRule k) x = some r ↔ permits (annualStatementsCalcRule k) x r :=
  prescribed_effect _ _ _

inductive AnnualStatementsQuestion where
  | incorrectAgencyReturn (facts : InformationYear)
  | incorrectStatement (facts : InformationYear)
  | statementCategories (facts : InformationYear)
  deriving Repr, ToJson, FromJson

def annualStatementsPlan : AnnualStatementsQuestion → Plan TradeEffect
  | .incorrectAgencyReturn x => ⟨"US:6721",incorrectAgencyReturnRows x⟩
  | .incorrectStatement x => ⟨"US:6722",incorrectStatementRows x⟩
  | .statementCategories x => ⟨"US:6724",statementCategoriesRows x⟩

abbrev annualStatementsRule := readPlan annualStatementsPlan
theorem annualStatements_cases (k : String) (x : AnnualStatementsQuestion) (v : Judgments TradeEffect) :
    resolve (annualStatementsRule k) x = some v ↔ permits (annualStatementsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
