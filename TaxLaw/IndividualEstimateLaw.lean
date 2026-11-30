import TaxLaw.EstimatedTaxProfile

namespace TaxLaw.IncomeDeductionsLaw
open Lean Payments CodeConstructionLaw

abbrev EstimateLine := List (Norm Effect)
def taxLine (a : Bool) (s : String) : EstimateLine := [clause a False (.instruction s)]
def taxUnless (a e : Bool) (s : String) : EstimateLine := [clause a e (.instruction s)]
def missingEstimate (a : Bool) (s : String) : EstimateLine := [clause a False (.review s)]
def installmentLine (a : Bool) (n : Nat) : EstimateLine := [clause a False (.cents n)]
def baseLine (a : Bool) (n : Nat) : EstimateLine := [clause a False (.dollars n)]
def quarterDate (a : Bool) (d : Date) : EstimateLine := [clause a False (.date d)]
def bands (a : Bool) (q : Four) : EstimateLine :=
  [clause a False (.cents q.first),clause a False (.cents q.second),
   clause a False (.cents q.third),clause a False (.cents q.last)]

def nominalDay (period : Nat) : Date :=
  match period with
  | 1 => ⟨2025,4,15⟩ | 2 => ⟨2025,6,15⟩ | 3 => ⟨2025,9,15⟩ | _ => ⟨2026,1,15⟩

-- 0–14, §6654(a)–(c). Separate the unpaid amount on the due
-- date from the daily charges on successively paid portions.
def additionRows (x : FullTaxYear) : List EstimateLine :=
  let result := regularPenalty6654 x
  let covered := (schedule6654 x).isSome && validSlot x
  let complete := result.isSome
  let dues := (schedule6654 x).getD ⟨0,0,0,0⟩
  let installment := itemAt dues x.period
  let day := nominalDay x.period
  let collected := paidBeforeDeadline x day
  let timely := Additions.paidHere (beforeSlot dues x.period) installment collected
  let cost := ((result.map DatedPenalty.onceRoundedCents).getD 0)
  let short := complete && timely < installment
  [installmentLine complete (netCharge cost x.relief) ++
     missingEstimate (!complete && !estateWaiver x.person) "Verify the installment, special payment calendar, dates and waiver before charging interest.",
   taxLine covered "Use the §6621 underpayment rate. The ordinary 2025 Form 2210 worksheet uses 7%.",
   installmentLine complete (installment-timely),
   taxLine short "Charge each unpaid portion only until its payment or the statutory cutoff.",
   taxLine covered "Measure each installment independently.",
   installmentLine complete (installment-timely),installmentLine covered installment,installmentLine complete timely,
   quarterDate short day,quarterDate short ⟨2026,4,15⟩,
   taxLine short "A partial payment stops accrual on the amount actually applied on that day.",
   taxLine covered "Credit the oldest outstanding installment first.",
   taxUnless covered (!ordinaryEstimates x) "Use the regular calendar.",
   [clause covered (!ordinaryEstimates x) (.count 4)],
   quarterDate (covered && ordinaryEstimates x) day ++
     taxLine (covered && x.period==2) "June 16, 2025 is timely. A later payment accrues from the statutory June 15 date."]

-- 15–37, §6654(d).
def annualizationRows (x : FullTaxYear) : List EstimateLine :=
  let ordinary := statutorySchedule x
  let known := (schedule6654 x).isSome && validSlot x
  let normal := known && !harvest x
  let prior := x.prior.any fun p => p.yearOfTwelveMonths && p.filed
  let high := x.prior.any fun p => p.adjustedGrossIncome > (if x.separate then 75000 else 150000)
  let old := (x.prior.map Prior.taxAfterCredits).getD 0
  let annual := x.election.annualTaxDollars
  let method := normal && annual.isSome
  let due := (schedule6654 x).getD ordinary
  let paid := beforeSlot due x.period
  let carried := beforeSlot ordinary x.period-paid
  let ceiling := itemAt ordinary x.period+carried
  let target := itemAt (targets .federal (annual.getD ⟨0,0,0,0⟩)) x.period
  let lower := method && target-paid < ceiling
  let priorCfc := method && x.cfcAnnualizationElection
  [taxLine normal "Determine the regular annual payment before spreading withholding.",
   taxUnless normal (lower || x.person==Taxpayer6654.nonresident6072c) "Begin with one quarter of the regular annual amount.",
   installmentLine normal (safeCents .federal x.separate 0 (beforeWithholding x.amounts)
     (Additions.deposits x.prior (credit31 x.amounts) x.deposits)),
   installmentLine normal (90*beforeWithholding x.amounts),
   [clause (normal && prior) high (.dollars old)],
   taxLine (normal && !prior) "Disregard the prior-year return amount.",
   installmentLine (normal && prior && high) (110*old),
   baseLine (normal && x.separate) 75000,
   taxLine (normal && fiduciary6654 x.person) "Determine prior AGI under §67(e).",
   installmentLine lower (target-paid),
   installmentLine method (itemAt due x.period),
   installmentLine method carried,
   installmentLine method (target-paid),
   installmentLine method target,
   installmentLine method paid,
   taxLine method "Calculate tax on the period's annualized bases.",
   taxLine method "Use the prescribed periods and annualization rules for taxable income, AMTI and adjusted self-employment income.",
   bands method (targets .federal (annual.getD ⟨0,0,0,0⟩)),
   taxLine method "Annualize wages in computing the §1402(b) earnings subject to tax.",
   taxUnless method x.cfcAnnualizationElection "Time §951(a) income and its credits like partnership inclusions.",
   taxLine priorCfc "Apply the election for the taxable year.",
   taxLine priorCfc "Displace the partnership timing convention.",
   [clause priorCfc False (.count (prior951 (x.period+1-firstSlot x))),
    clause priorCfc False (.instruction "Use ratable income and credits from the specified preceding return.")]]

-- 38–59, §6654(e)–(h).
def individualReliefRows (x : FullTaxYear) : List EstimateLine :=
  let b := x.amounts
  let a := calendarYear x && amountsKnown x
  let full := x.prior.any Prior.yearOfTwelveMonths
  let zero := x.prior.any fun p => p.taxAfterCredits == 0
  let resident := x.prior.any Prior.usCitizenOrResidentAllYear
  let v := x.relief
  let historic := recentEvent v
  let event := olderRetirement v || v.becameDisabled
  let ontime := early2025 false x.election.filedAndSettled
  [taxLine (a && beforeWithholding b-credit31 b < 1000) "No addition for the small net amount.",
   taxLine (a && full && zero && resident) "No addition for the prior year without liability.",
   taxLine full "Prior year covers 12 months.",taxLine zero "No prior liability.",taxLine resident "Full-year citizenship or residence condition met.",
   installmentLine (a && v.unusualCircumstancesAgainstEquityDetermined) v.allowedCasualtyReliefCents,
   taxLine (a && reliefOnRetirement v) "Cancel the addition for the qualifying underpayment.",
   taxLine event "Retirement or disability event.",
   taxLine (olderRetirement v) "Retired at age 62 or later.",taxLine v.becameDisabled "Became disabled.",
   taxLine (a && historic) "The event occurred this year or last year.",
   taxLine v.secretaryFoundReasonableCauseWithoutWillfulNeglect "The Secretary found reasonable cause without willful neglect.",
   baseLine a (beforeWithholding b),baseLine a (b.chapter1-b.included143m),
   baseLine a (b.chapter2+b.additionalWageMedicareNotWithheld),baseLine a b.chapter2A,
   baseLine a b.creditsPartIVExcluding31,
   baseLine a (credit31 b) ++
     taxLine a "Spread §31 among due dates unless all actual withholding dates for the applicable group are established.",
   taxLine a "Wage and other withholding may use separate methods.",
   baseLine a b.wageCredit31,baseLine a b.otherCredit31,
   taxUnless (a && ontime) (harvest x || x.person==Taxpayer6654.nonresident6072c)
      "Excuse the January installment. Test the earlier periods on their own dates."]

-- 60–87, §6654(i)–(o).
def specialEstimateRows (x : FullTaxYear) : List EstimateLine :=
  let active := (schedule6654 x).isSome
  let farm := active && harvest x
  let foreign := active && x.person == Taxpayer6654.nonresident6072c
  let youngEstate := match x.person with | .estate w => w | _ => false
  let (youngTrust,owned,residue,exemptTrust) := match x.person with
    | .trust recent held receives exempt => (recent,held,receives,exempt)
    | _ => (false,false,false,false)
  let trust := youngTrust && owned && residue
  [taxLine farm "Apply the special farm or fishing schedule.",
   taxLine farm "Include qualifying oyster farming.",[clause farm False (.count 1)],
   quarterDate farm ⟨2026,1,15⟩,installmentLine farm (harvestDue x),
   taxLine (farm && early2025 true x.election.filedAndSettled) "No addition after timely filing and full payment.",
   quarterDate farm ⟨2026,3,2⟩,taxLine farm "Treat the single required payment as the fourth installment for early-return relief.",
   taxLine (harvest x) "Current or prior farm/fishing gross income meets two thirds.",
   taxLine (currentHarvest x) "Current-year test satisfied.",taxLine (priorHarvest x) "Preceding-return test satisfied.",
   taxLine foreign "Apply the §6072(c) nonresident alien exception.",
   [clause foreign False (.count 3)],quarterDate (foreign && validSlot x) (nominalDay x.period),
   installmentLine foreign (statutorySchedule x).second,
   taxLine foreign "On Form 2210 Schedule AI skip column (a). Use columns (b), (c) and (d).",
   taxLine (x.opened.valid && (x.opened.month != 1 || x.opened.day != 1)) "Shift the dates to corresponding fiscal months.",
   missingEstimate (!x.twelveMonths) "Compute the short year using the prescribed regulations.",
   taxUnless (fiduciary6654 x.person) (estateWaiver x.person) "Apply the estimated-payment rules to the estate or trust.",
   taxLine (youngEstate || trust) "Year ends strictly before the second anniversary of death.",
   taxLine youngEstate "Exclude the decedent's estate.",taxLine trust "Exclude the qualifying trust.",
   taxLine owned "Decedent owned the entire trust for grantor-trust purposes.",
   taxLine residue "Residuary beneficiary under the will, or responsible trust if no will was admitted.",
   taxLine exemptTrust "Exclude the §511 trust or private foundation.",
   taxLine (active && fiduciary6654 x.person) "End annualization periods one month earlier.",
   baseLine (amountsKnown x) x.amounts.additionalWageMedicareNotWithheld,
   taxLine true "The Secretary prescribes necessary regulations."]

def section6654 (q : FullTaxYear) : Plan Effect :=
  ⟨"US:6654",additionRows q ++ annualizationRows q ++ individualReliefRows q ++ specialEstimateRows q⟩
end TaxLaw.IncomeDeductionsLaw
