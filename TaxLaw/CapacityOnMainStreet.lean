import TaxLaw.TwoMainStreetRounds
import TaxLaw.CaliforniaLinkedCredits

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open StateCreditLaw

structure AfterMainStreet where
  small : SmallApplicant
  legacySalesElection : Bool
  payrollMonth : MonthWork
  currentUseYear : Nat
  extensionsUnderStateCap : Nat
  sCorporation : Bool
  disallowedUnder6902_10 : Nat
  deriving Repr, ToJson, FromJson

def mainStreetUse (s : AfterMainStreet) : Option Posting := do
  let p := reviseReceipts s.small
  guard (s.currentUseYear ≥ 2021 && Incentives.actual2021 p)
  let r := Incentives.useMain p
  match p.venue with
  | .sales _ => return ⟨r.salesUsed,r.retained,r.forfeitedWithoutInterest⟩
  | .income =>
    return post (Incentives.grant r.starting (some (5+s.extensionsUnderStateCap))) p.currentIncomeCapacity (s.currentUseYear-2021)

def benefitFromHeadcount (corporate : Bool) (s : AfterMainStreet) : List Finding :=
  let y := s.small
  let x := reviseReceipts y
  let effective := x.verifiedGroupDateElectionsEarliestUseAndAverages
  let credit := smallIncrease y
  let sales := x.venue != .income
  let use := mainStreetUse s
  let m := monthlyUnits s.payrollMonth
  let fraction := fun (test : Bool) => ratioIf (test && m.isSome) (m.getD (0,1)).1 (m.getD (0,1)).2
  let hourly := match s.payrollMonth with | .hourly _ => true | _ => false
  let salary : Option (Nat × Nat) := match s.payrollMonth with | .salary n b => some (n,b) | _ => none
  let allowed := hourly || salary.isSome
  let ratio := fun (n : Nat) => ratioIf effective n 1000
  let lower := min x.aprJun21 x.jul20Jun21
  let increase := lower-x.aprJun20
  let fiscal : Option (Nat × Nat × Nat) := match y.receipts with | .fiscal a b c => some (a,b,c) | _ => none
  let calendar := match y.receipts with | .calendar .. => true | _ => false
  let (base,one,two) := fiscal.getD (0,0,0)
  let period := fun (cond : Bool) => ratioIf (effective && cond && x.baseGross > 0) x.comparisonGross x.baseGross
  [stateCreditBasis corporate ++ instructionIf effective "Credit originates only in 2021 with tentative reservation.",
   optionalAmount credit ++ reviewIf use.isNone "Check wage aggregation, receipts, elections, dates and prior use.",
   amountIf effective (min 150000 increase),amountIf effective x.formerAllocationOrReservation,
   amountIf (effective && s.legacySalesElection) x.formerAllocationOrReservation,
   amountIf (effective && !s.legacySalesElection) x.formerAllocationOrReservation,
   instructionIf true "Monthly employment measures.",fraction true,fraction hourly,fraction salary.isSome,
   instructionIf allowed "Qualified employee paid withheld wages.",
   instructionIf (!allowed) "Exclude nonwithheld or double-counted wages except the prior-round credit.",
   countIf (effective && Incentives.qualifiedSmall x) x.dec2020HeadCount,
   period calendar,period fiscal.isSome,ratioIf (base > 0) one base,ratioIf (base > 0) (one+two) (2*base),
   period (!calendar && fiscal.isNone),
   instructionIf x.combinedReportRequiredOrAuthorized "No combined reporting employer.",
   instructionIf allowed "Wages subject to Division 6 withholding.",
   ratioIf (salary.isSome && m.isSome) (salary.getD (0,0)).2 10000,
   ratioIf (salary.isSome && m.isSome) (min (100*(salary.getD (0,0)).1) (433*7)) 700,
   ratio increase,ratio x.aprJun20,ratio lower,ratio x.jul20Jun21,ratio x.aprJun21,
   awardUse (use.filter (fun _ => !sales)) (some (5+s.extensionsUnderStateCap)) ++ optionalAmount (use.map (·.expired)),
   optionalAmount credit ++ instructionIf effective "Reduce wage deduction by credit allowed.",
   instructionIf effective "Employment counting rules.",
   instructionIf effective "Aggregate related employees under §267, §318 and §707." ,
   instructionIf effective "Treat a change in business form as continuation.",
   optionalAmount ((use.filter (fun _ => s.sCorporation && sales)).map (·.used)) ++
     instructionIf (s.sCorporation && sales) "Full sales-tax allocation. No shareholder income offset.",
   amountIf (s.disallowedUnder6902_10 > 0) s.disallowedUnder6902_10 ++
     instructionIf (s.disallowedUnder6902_10 > 0) "Assess as mathematical error.",
   instructionIf true "FTB may regulate.",instructionIf true "Other implementing guidance outside APA.",
   instructionIf true "Permit exchange of administration information with CDTFA.",
   countIf true 2021,dateIf true ⟨2026,12,1⟩]

def priorShop (whenUsed : Nat) : AfterMainStreet :=
  ⟨⟨Incentives.smallCarry false,.calendar 1000000 800000⟩,false,.salary 31 8000,whenUsed,0,false,0⟩

theorem fifth_carry_year_has_no_later_remainder :
    mainStreetUse (priorShop 2025) = some ⟨2000,2500,0⟩ ∧
    mainStreetUse (priorShop 2026) = some ⟨2000,0,2500⟩ ∧
    mainStreetUse (priorShop 2027) = some ⟨0,0,4500⟩ := by decide +kernel
end TaxLaw.CorporateEarningsLaw
