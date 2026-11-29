import TaxLaw.ResearchFee
namespace TaxLaw.InsuranceCases
open Lean

inductive Task where
  | insStatus (facts : Insurers.Company)
  | insIncome (facts : Insurers.Casualty)
  | insPremium (facts : Insurers.StateBook)
  | insOcean (facts : Insurers.Sea)
  | insLife (facts : Insurers.LifeCase)
  | insCost (facts : Insurers.Acquisition)
  | insQuarters (facts : Insurers.SeparateFund)
  | insForeign (facts : Insurers.YieldFacts)
  | insSchedule (facts : Insurers.DepositPlan)
  | insPay (facts : Insurers.Pay)
  | insNotice (facts : Insurers.ReviewCase)
  | insPermit (facts : Insurers.License)
  | insCourt (facts : Insurers.RefundAction)
  | insDirect (facts : Insurers.DirectCase)
  | insPCOR (facts : Insurers.PlanFee)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | insStatus (r : Insurers.FederalClass)
  | insIncome (r : Insurers.Regular)
  | insPremium (r : Insurers.StateBill)
  | insOcean (r : Insurers.SeaResult)
  | insLife (r : Insurers.LifeBill)
  | insCost (r : Insurers.Amortized)
  | insQuarters (r : Insurers.QuarterStatus)
  | insForeign (r : Insurers.ForeignReturn)
  | insSchedule (r : Insurers.Calendar)
  | insPay (r : Insurers.PaidLate)
  | insNotice (r : Insurers.ExamResult)
  | insPermit (r : Insurers.Authority)
  | insCourt (r : Insurers.Court)
  | insDirect (r : Insurers.Excise)
  | insPCOR (r : Insurers.ResearchBill)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .insStatus q => toJson q
    | .insIncome q => toJson q
    | .insPremium q => toJson q
    | .insOcean q => toJson q
    | .insLife q => toJson q
    | .insCost q => toJson q
    | .insQuarters q => toJson q
    | .insForeign q => toJson q
    | .insSchedule q => toJson q
    | .insPay q => toJson q
    | .insNotice q => toJson q
    | .insPermit q => toJson q
    | .insCourt q => toJson q
    | .insDirect q => toJson q
    | .insPCOR q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .insStatus x => return .insStatus (← Insurers.determine x)
  | .insIncome x => return .insIncome (← Insurers.casualty x)
  | .insPremium x => return .insPremium (← Insurers.calculateCA x)
  | .insOcean x => return .insOcean (← Insurers.marineTax x)
  | .insLife x => return .insLife (← Insurers.lifeTax x)
  | .insCost x => return .insCost (← Insurers.purchaseCosts x)
  | .insQuarters x => return .insQuarters (← Insurers.quarters x)
  | .insForeign x => return .insForeign (← Insurers.foreignTax x)
  | .insSchedule x => return .insSchedule (← Insurers.schedule x)
  | .insPay x => return .insPay (← Insurers.lateCharge x)
  | .insNotice x => return .insNotice (← Insurers.assess x)
  | .insPermit x => return .insPermit (Insurers.licenseCase x)
  | .insCourt x => return .insCourt (← Insurers.denied x)
  | .insDirect x => return .insDirect (← Insurers.nonadmitted x)
  | .insPCOR x => return .insPCOR (← Insurers.calculatePlanFee x)
end TaxLaw.InsuranceCases
