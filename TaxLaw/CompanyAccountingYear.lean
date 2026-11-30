import TaxLaw.YearsAndShortReturns
import TaxLaw.CompanyBusinessTests

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open AccountingYear

structure CompanyAccountingTerm where
  period : Accounts.Period
  yearStarts : Nat
  firstFrom2000 : Bool
  week : Reference
  shortFacts : ShortFacts
  shortIncome : Nat
  annualTax : Nat
  deriving Repr, ToJson, FromJson

def accountingTermRows (q : CompanyAccountingTerm) : List Finding :=
  let a := q.period
  let r := q.week
  let w := r.election
  let p := Accounts.period true a
  let wk := a.regular == .weeks w.month w.weekday w.nearest &&
    a.regularBooks && a.electedWeeks && AccountingYear.valid true w
  let eligible := Accounts.eligibleAnnual a.regular &&
    (match a.regular with | .weeks .. => wk | _ => true)
  let normal := a.shortReturn.isNone && a.regularBooks && eligible
  let fallback := a.shortReturn.isNone && !normal
  let sub := wk && substitute true r.purpose r.date
  let covered := (coverage true w r.purpose r.date).filter (fun _ => sub)
  let facts := short true q.shortFacts
  let changing := q.shortFacts.company && facts.approvedChange && facts.change52Weeks && facts.days > 0
  let days := facts.days
  let annual := changing && Accounts.scale facts == .annual days 365
  [instructionIf (q.yearStarts < 2000) "Use the income year.",
   instructionIf (q.yearStarts ≥ 2000 && !q.firstFrom2000) "Use the taxable year.",
   instructionIf (q.yearStarts ≥ 2000 && q.firstFrom2000) "Include both the preceding income and the current taxable year.",
   instructionIf true (match if fallback then Accounts.Year.calendar else p with
     | .calendar => "TaxLaw.Accounts.Year.calendar"
     | .fiscal m => s!"TaxLaw.Accounts.Year.fiscal {m}"
     | .weeks m d nearest => s!"TaxLaw.Accounts.Year.weeks {m} {d} {nearest}"
     | .short first last => s!"Short period {first.stamp} to {last.stamp}."),
   instructionIf normal "Use the annual accounting period.",
   instructionIf fallback "Use the calendar year.",
   optionalDate (a.shortReturn.map (·.1)) ++ optionalDate (a.shortReturn.map (·.2)),
   instructionIf a.regularBooks "Books establish the annual accounting period.",
   instructionIf (fallback || p == .calendar) "Twelve months ending December 31.",
   instructionIf (normal && p != .calendar) "Fiscal year.",
   countIf wk (lengthDays (actual w)),
   dateIf (wk && !w.nearest) (actual w).last,
   dateIf (wk && w.nearest) (actual w).last,
   instructionIf wk "Election recognized for the regular weekly period ending after 1954.",
   instructionIf sub "Determine statutory dates using the nominal calendar endpoints.",
   optionalDate (covered.map (·.first)),
   optionalDate (covered.map (·.last)),
   countIf changing days,
   instructionIf (changing && (days < 7 || days ≥ 359)) "Omit §24636 annualization.",
   instructionIf (changing && days < 7) "Add these days to the following year.",
   shareIf annual (q.shortIncome*365) days ++ shareIf annual (q.annualTax*days) 365,
   instructionIf wk "Follow FTB weekly-year regulations.",
   instructionIf fallback "Calendar fallback for a full reporting period.",
   instructionIf (fallback && !a.regularBooks) "No regular books.",
   instructionIf (fallback && !Accounts.eligibleAnnual a.regular) "No qualifying annual accounting period.",
   instructionIf (fallback && !eligible) "No qualifying fiscal year."]

def weekEnding : CompanyAccountingTerm :=
  ⟨⟨true,.weeks 12 5 true,true,none,none,false,false,none⟩,2025,false,
   decemberWeek .applicabilityStart true true,stateShort false,0,0⟩

def chapterTwoPeriod (x : ShortFacts) : List Finding :=
  let q := short true x
  let valid := x.company && (mandates x).toOption.isSome
  let needed := valid && mandatedCA x
  [instructionIf needed "Short period required." ++ reviewIf (!valid) "Check annual election and transition dates.",
   instructionIf (valid && q.approvedChange) "From the day after the former closing through the day before the new opening.",
   instructionIf (valid && x.partYearExistence && !x.terminatesByF) "Short existence requires a return." ++
     instructionIf (valid && x.terminatesByF) "Exclude a mere §368(a)(1)(F) reorganization from this trigger.",
   instructionIf (valid && x.boardTerminationApplicable) "FTB jeopardy termination.",
   instructionIf (valid && x.federalShortRequired) "Federal short-year mandate applies.",
   instructionIf (needed && !x.federalShortRequired) "File in California independently.",
   instructionIf needed "Treat this period as a taxable year."]

structure ChapterTwoTaxChange where
  claim : ReliefClaim
  shortRequired : Bool
  amti : Nat
  fullTentative : Nat
  deriving Repr, ToJson, FromJson

def chapterTwoRelief (x : ChapterTwoTaxChange) : List Finding :=
  let t := x.claim.taxes
  let use := x.shortRequired && t.ca && t.company && t.caChapterTwo && t.approvedChangeShort
  let v := (annualize x.claim).toOption.filter (fun _ => use)
  let amt := (tentative t.months x.amti x.fullTentative).filter (fun _ => x.shortRequired)
  [reviewIf (use && v.isNone) "Check regular period, positive comparison income and filing prerequisites." ++
     optionalAmount (v.map (·.annualIncome)) ++ optionalAmount (v.map (·.shortTaxByScaling)),
   instructionIf (v.any (·.comparisonLooksBack)) "Substantial disposal shifts comparison to the 12 months ending at the close." ++
     instructionIf (v.any (·.fileFirstWithoutRelief)) "File initially without relief." ++
     optionalAmount (v.map (·.taxAfterApplication)) ++ optionalAmount (v.map (·.creditOrRefundClaim)),
   optionalAmount (amt.map (·.1)) ++ optionalAmount (amt.map (·.2))]

def shortChapterTrial : ChapterTwoTaxChange :=
  ⟨companyShortClaim false,true,190000,25200⟩

/-- Track one identified interest through the spread. All amounts in this
    record are allocable to that interest. Use rationals to preserve quarters. -/
structure OldServiceYear where
  orderedCorporateChange : Bool
  other17551_5Change : Bool
  multipleYearsIncluded : Bool
  partnerOrSHolder : Bool
  federalSpreading : Bool
  electedOut : Bool
  yearsFromFirstAfter1986 : Nat
  firstSaleYear : Option Nat
  excess : Nat
  deriving Repr, ToJson, FromJson

def serviceInclusion (q : OldServiceYear) :=
  let k := q.yearsFromFirstAfter1986
  let sale := if q.partnerOrSHolder then q.firstSaleYear else none
  Accounts.transitionSpread k (q.federalSpreading && !q.electedOut)
    (sale == some k) (!sale.any (· < k)) q.excess

def servicePeriodRows (q : OldServiceYear) : List Finding :=
  let change := q.orderedCorporateChange || q.other17551_5Change
  let ok := change && q.multipleYearsIncluded
  let spread := ok && q.federalSpreading && !q.electedOut
  let n := q.yearsFromFirstAfter1986
  [instructionIf q.orderedCorporateChange "Treat the mandated 1986 Act change as company-initiated with FTB consent.",
   shareIf ok (serviceInclusion q) 4,
   instructionIf (ok && !q.federalSpreading) "Immediate inclusion.",
   instructionIf spread "Track the four years starting with the first after 1986.",
   amountIf (spread && q.partnerOrSHolder && n == 0) q.excess,
   shareIf (spread && q.partnerOrSHolder && n < 3 && q.firstSaleYear == some n)
     ((3-n)*q.excess) 4]

def partnerSale (k : Nat) : OldServiceYear :=
  ⟨false,true,true,true,true,false,k,some 1,45678⟩

theorem selling_interest_in_second_year_closes_spread :
    serviceInclusion (partnerSale 0) + serviceInclusion (partnerSale 1) = 4*45678 ∧
    serviceInclusion (partnerSale 2) = 0 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
