import TaxLaw.AfterDisasterBill
import TaxLaw.HistoricalDisasterRevenue
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive HistoricalCountyAidQuestion where
  | ca195x92 (facts : DisasterAccount)
  | ca195x94 (facts : DisasterAccount)
  | ca195x95 (facts : DisasterAccount)
  | ca195x97 (facts : DisasterAccount)
  | ca195x98 (facts : DisasterAccount)
  | ca195x100 (facts : DisasterAccount)
  | ca195x101 (facts : DisasterAccount)
  | ca195x103 (facts : DisasterAccount)
  | ca195x104 (facts : DisasterAccount)
  | ca195x106 (facts : DisasterAccount)
  | ca195x107 (facts : DisasterAccount)
  | ca195x109 (facts : DisasterAccount)
  | ca195x110 (facts : DisasterAccount)
  | ca195x112 (facts : DisasterAccount)
  | ca195x116 (facts : DisasterAccount)
  | ca195x118 (facts : DisasterAccount)
  | ca195x120 (facts : DisasterAccount)
  | ca195x122 (facts : DisasterAccount)
  | ca195x123 (facts : DisasterAccount)
  | ca195x125 (facts : DisasterAccount)
  | ca195x128 (facts : DisasterAccount)
  | ca195x130 (facts : DisasterAccount)
  | ca195x131 (facts : DisasterAccount)
  | ca195x133 (facts : DisasterAccount)
  | ca195x134 (facts : DisasterAccount)
  | ca195x136 (facts : DisasterAccount)
  | ca195x137 (facts : DisasterAccount)
  | ca195x139 (facts : DisasterAccount)
  | ca195x140 (facts : DisasterAccount)
  | ca195x142 (facts : DisasterAccount)
  | ca195x143 (facts : DisasterAccount)
  | ca195x145 (facts : DisasterAccount)
  | ca195x164 (facts : DisasterAccount)
  | ca195x166 (facts : DisasterAccount)
  | ca195x167 (facts : DisasterAccount)
  | ca195x169 (facts : DisasterAccount)
  | ca195x170 (facts : DisasterAccount)
  | ca195x172 (facts : DisasterAccount)
  | ca195x176 (facts : DisasterAccount)
  | ca195x178 (facts : DisasterAccount)
  | ca196x4 (facts : DisasterAccount)
  | ca196x6 (facts : DisasterAccount)
  deriving Repr, ToJson, FromJson

def historicalCountyAidPlan : HistoricalCountyAidQuestion → Plan Effect
  | .ca195x92 x => historicalRevenueRows "195.92" TaxLaw.Weather.terms195_92 false x
  | .ca195x94 x => historicalRevenueRows "195.94" TaxLaw.Weather.terms195_92 true x
  | .ca195x95 x => historicalRevenueRows "195.95" TaxLaw.Weather.terms195_95 false x
  | .ca195x97 x => historicalRevenueRows "195.97" TaxLaw.Weather.terms195_95 true x
  | .ca195x98 x => historicalRevenueRows "195.98" TaxLaw.Weather.terms195_98 false x
  | .ca195x100 x => historicalRevenueRows "195.100" TaxLaw.Weather.terms195_98 true x
  | .ca195x101 x => historicalRevenueRows "195.101" TaxLaw.Weather.terms195_101 false x
  | .ca195x103 x => historicalRevenueRows "195.103" TaxLaw.Weather.terms195_101 true x
  | .ca195x104 x => historicalRevenueRows "195.104" TaxLaw.Weather.terms195_104 false x
  | .ca195x106 x => historicalRevenueRows "195.106" TaxLaw.Weather.terms195_104 true x
  | .ca195x107 x => historicalRevenueRows "195.107" TaxLaw.Weather.terms195_107 false x
  | .ca195x109 x => historicalRevenueRows "195.109" TaxLaw.Weather.terms195_107 true x
  | .ca195x110 x => historicalRevenueRows "195.110" TaxLaw.Weather.terms195_110 false x
  | .ca195x112 x => historicalRevenueRows "195.112" TaxLaw.Weather.terms195_110 true x
  | .ca195x116 x => historicalRevenueRows "195.116" TaxLaw.Weather.terms195_116 false x
  | .ca195x118 x => historicalRevenueRows "195.118" TaxLaw.Weather.terms195_116 true x
  | .ca195x120 x => historicalRevenueRows "195.120" TaxLaw.Weather.terms195_120 false x
  | .ca195x122 x => historicalRevenueRows "195.122" TaxLaw.Weather.terms195_120 true x
  | .ca195x123 x => historicalRevenueRows "195.123" TaxLaw.Weather.terms195_123 false x
  | .ca195x125 x => historicalRevenueRows "195.125" TaxLaw.Weather.terms195_123 true x
  | .ca195x128 x => historicalRevenueRows "195.128" TaxLaw.Weather.terms195_128 false x
  | .ca195x130 x => historicalRevenueRows "195.130" TaxLaw.Weather.terms195_128 true x
  | .ca195x131 x => historicalRevenueRows "195.131" TaxLaw.Weather.terms195_131 false x
  | .ca195x133 x => historicalRevenueRows "195.133" TaxLaw.Weather.terms195_131 true x
  | .ca195x134 x => historicalRevenueRows "195.134" TaxLaw.Weather.terms195_134 false x
  | .ca195x136 x => historicalRevenueRows "195.136" TaxLaw.Weather.terms195_134 true x
  | .ca195x137 x => historicalRevenueRows "195.137" TaxLaw.Weather.terms195_137 false x
  | .ca195x139 x => historicalRevenueRows "195.139" TaxLaw.Weather.terms195_137 true x
  | .ca195x140 x => historicalRevenueRows "195.140" TaxLaw.Weather.terms195_140 false x
  | .ca195x142 x => historicalRevenueRows "195.142" TaxLaw.Weather.terms195_140 true x
  | .ca195x143 x => historicalRevenueRows "195.143" TaxLaw.Weather.terms195_143 false x
  | .ca195x145 x => historicalRevenueRows "195.145" TaxLaw.Weather.terms195_143 true x
  | .ca195x164 x => historicalRevenueRows "195.164" TaxLaw.Weather.terms195_164 false x
  | .ca195x166 x => historicalRevenueRows "195.166" TaxLaw.Weather.terms195_164 true x
  | .ca195x167 x => historicalRevenueRows "195.167" TaxLaw.Weather.terms195_167 false x
  | .ca195x169 x => historicalRevenueRows "195.169" TaxLaw.Weather.terms195_167 true x
  | .ca195x170 x => historicalRevenueRows "195.170" TaxLaw.Weather.terms195_170 false x
  | .ca195x172 x => historicalRevenueRows "195.172" TaxLaw.Weather.terms195_170 true x
  | .ca195x176 x => historicalRevenueRows "195.176" TaxLaw.Weather.terms195_176 false x
  | .ca195x178 x => historicalRevenueRows "195.178" TaxLaw.Weather.terms195_176 true x
  | .ca196x4 x => historicalRevenueRows "196.4" TaxLaw.Weather.terms196_4 false x
  | .ca196x6 x => historicalRevenueRows "196.6" TaxLaw.Weather.terms196_4 true x

abbrev historicalCountyAidRule := readPlan historicalCountyAidPlan
theorem historicalCountyAid_cases (key : String) (x : HistoricalCountyAidQuestion) (v : Judgments Effect) :
    resolve (historicalCountyAidRule key) x = some v ↔ permits (historicalCountyAidRule key) x v :=
  prescribed_effect _ _ _

inductive DisasterInstallmentQuestion where
  | ca194 (facts : DisasterInstallment)
  | ca194x1 (facts : DisasterInstallment)
  | ca197 (facts : DisasterInstallment)
  | ca197x1 (facts : DisasterInstallment)
  deriving Repr, ToJson, FromJson

def disasterInstallmentPlan : DisasterInstallmentQuestion → Plan Effect
  | .ca194 x => disasterDefinitionsRows "194" false x
  | .ca194x1 x => disasterDeferralRows "194.1" false x
  | .ca197 x => disasterDefinitionsRows "197" true x
  | .ca197x1 x => disasterDeferralRows "197.1" true x

abbrev disasterInstallmentRule := readPlan disasterInstallmentPlan
theorem disasterInstallment_cases (key : String) (x : DisasterInstallmentQuestion) (v : Judgments Effect) :
    resolve (disasterInstallmentRule key) x = some v ↔ permits (disasterInstallmentRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
