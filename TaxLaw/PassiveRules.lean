import TaxLaw.RiskCredit
import TaxLaw.SourceReading

namespace TaxLaw.Passive
open SourceReading

inductive Owner where
  | person
  | estateOrTrust
  | company (close holding service : Bool)
  | regulatedQualifiedPTPOnly

structure RiskSubject where
  owner : Owner
  incomeProducing : Bool
  legacyOrSpecialExclusion : Bool
  equipmentException : Bool
  staff : Staff
  year : OwnerYear

def subject465 (companiesOnly : Bool) (z : RiskSubject) :=
  z.incomeProducing && (match z.owner with
    | .company close _ _ => close
    | .regulatedQualifiedPTPOnly => false
    | _ => !companiesOnly)

def exempt465 (z : RiskSubject) :=
  z.legacyOrSpecialExclusion || (match z.owner with
    | .company c h s => !corporateRestriction c h s z.equipmentException z.staff
    | _ => false)

def limitPage (applyRisk : Bool) (x : RiskSubject) :=
  limit {x.year with riskTestApplies := applyRisk}

def riskRule (company : Bool) :=
  checked (subject465 company) exempt465 (limitPage true) (limitPage false)
    (fun x => limitPage (!(exempt465 x)) x) (by intros; split <;> simp_all)

def lossAtRisk : Article "US:465" := ⟨riskRule false⟩
def stateRisk : Article "CA:24691" := ⟨riskRule true⟩
def creditAtRisk : Article "US:49" :=
  ⟨checked Investment.riskTaxpayerActivityAndCoveredBase
    (fun x => decide (nonqualified x = 0)) initialBase Investment.base initialBase
    (by intros; simp [initialBase]; grind)⟩

/-- Company filing as a pass-through tests the distributed item at
    owner level. Only the PTP items enter for a regulated company
    outside the other taxpayer classes. -/
def subject469 (ca personalReturn : Bool) : Owner → Bool
  | .person | .estateOrTrust => !ca || personalReturn
  | .company close _ service => (!ca || !personalReturn) && (close || service)
  | .regulatedQualifiedPTPOnly => !ca || !personalReturn

structure Activity where
  owner : Owner
  eligibleRentOrTrade : Bool
  useOfTangiblePropertyForPayments : Bool
  use : Use
  realty : Bool
  material : Bool
  propertyBusinessUS : Bool
  oilOrGasWorkingNonpassive : Bool
  kind : IncomeType
  ordinaryCourse : Bool
  investmentOfWorkingCapital : Bool
  netAfterPrior : Int
  recharacterizedPositive : Nat
  credit : Credit
  transfer? : Option Exit

def covered (ca pit : Bool) (x : Activity) :=
  subject469 ca pit x.owner && x.eligibleRentOrTrade &&
    (!x.useOfTangiblePropertyForPayments || 0 < x.use.den)

def personalRental (x : Activity) := x.useOfTangiblePropertyForPayments && rental x.use
def outside469 (ca : Bool) (x : Activity) :=
  !(inPool x.kind x.ordinaryCourse x.investmentOfWorkingCapital) || x.oilOrGasWorkingNonpassive ||
    !(isPassive (personalRental x) x.realty (!ca && x.propertyBusinessUS) x.material)

structure Entry where
  passiveNet : Int
  outsidePool : Int
  listedCredit : Bool
  creditDollarLimitRemoved : Bool
  release : Option Release
  deriving DecidableEq

def entry (ca excluded : Bool) (x : Activity) : Entry :=
  let n := if excluded then x.netAfterPrior else (min x.netAfterPrior.toNat x.recharacterizedPositive:Int)
  ⟨x.netAfterPrior-n,n,listed ca x.credit,ca && decide (x.credit = .housing),
    x.transfer?.bind (transfer ca)⟩

def classified (ca : Bool) (x : Activity) := entry ca (outside469 ca x) x

theorem balanced_activity (ca : Bool) (x : Activity) :
    let r := classified ca x
    r.passiveNet + r.outsidePool = x.netAfterPrior ∧
      (outside469 ca x = true → r.passiveNet = 0) ∧
      (outside469 ca x = false → x.netAfterPrior < 0 → r.passiveNet = x.netAfterPrior) := by
  cases h : outside469 ca x <;> simp [classified,entry,h]; omega

def passiveRule (ca pit : Bool) :=
  checked (covered ca pit) (outside469 ca) (entry ca false) (entry ca true)
    (classified ca) (by intros; split <;> simp_all [classified])

def activityLoss : Article "US:469" := ⟨passiveRule false false⟩
def tenant : Article "CA:17561" := ⟨passiveRule true true⟩
def companyTenant : Article "CA:24692" := ⟨passiveRule true false⟩

end TaxLaw.Passive
