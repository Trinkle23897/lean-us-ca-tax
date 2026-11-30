import TaxLaw.CharityBaseAndCohorts

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open Charity

structure CompanyGiving where
  taxableAfterDeductions : Int
  charitable : Nat
  partVIIIExcept248 : Nat
  lossCarryback : Nat
  capitalCarryback : Nat
  section199g : Nat
  currentOrdinary : Nat
  ordinaryVintage : Nat
  remainingVintageAfterEarlierContributions : Nat
  conservation : Nat
  sharesNontraded : Bool
  nativeCorporation : Bool
  conveyedUnderANCSA : Bool
  deriving Repr,ToJson,FromJson,Inhabited

def restoredCompanyBase (c : CompanyGiving) :=
  (c.taxableAfterDeductions+c.charitable+c.partVIIIExcept248+c.lossCarryback+c.capitalCarryback+c.section199g).toNat

/-- Interpret the two bounds on the aggregate in (b)(2)(A) in
    cents. The floor carries only when there is excess over the ceiling. -/
def corporationNormal170 (year base requested : Nat) :=
  let floor := if year≥2026 then base else 0
  let cap := 10*base
  let allowed := min cap (100*requested) - floor
  (allowed,if 100*requested>cap then 100*requested-allowed else 0)

theorem corporation_excess_conserved (y b n : Nat) (overCap : 10*b < 100*n) :
    let q := corporationNormal170 y b n
    q.1+q.2=100*n := by
  unfold corporationNormal170
  split <;> simp [overCap] <;> omega

def farmCompanyQCC (x : YearOfCharity) (c : CompanyGiving) :=
  farmer x.farmGross x.allGross && c.sharesNontraded && x.farmlandAvailable && x.requiredToRemainAvailable
def nativeQCC (c : CompanyGiving) := c.nativeCorporation && c.conveyedUnderANCSA
def generalCompanyGifts (x : YearOfCharity) (c : CompanyGiving) :=
  c.currentOrdinary + if farmCompanyQCC x c || nativeQCC c then 0 else c.conservation

def corporateCeilings (x : YearOfCharity) (c : CompanyGiving) : List EstimateLine :=
  let ok := x.corporation && (x.year==2025 || x.year==2026)
  let b := restoredCompanyBase c
  let normal := (corporationNormal170 x.year b (generalCompanyGifts x c)).1
  let farm := ok && farmCompanyQCC x c
  let native := ok && nativeQCC c
  let used := if farm || native then min (100*c.conservation) (100*b-normal) else 0
  let excess := 100*c.conservation-used
  let addBack := baseLine ok
  [installmentLine ok (normal+used),installmentLine ok normal,
   installmentLine (ok && x.year≥2026) b,installmentLine ok (10*b),
   taxLine farm "Special conservation limit",
   taxLine (ok && farmer x.farmGross x.allGross && c.sharesNontraded) "Unlisted farming corporation",
   taxLine (ok && x.farmlandAvailable && x.requiredToRemainAvailable) "Land kept available for production",
   installmentLine farm used,installmentLine farm excess ++ numbers (farm && excess>0) (x.year+15),
   taxLine native "Special Native Corporation limit",taxLine (ok && c.nativeCorporation) "Native Corporation",
   taxLine (ok && c.conveyedUnderANCSA) "Alaska settlement land",installmentLine native used,
   installmentLine native excess ++ numbers (native && excess>0) (x.year+15),
   taxLine (ok && c.nativeCorporation) "Settlement Act definition",
   addBack b,addBack c.charitable,addBack c.partVIIIExcept248,addBack c.lossCarryback,
   addBack c.capitalCarryback,addBack c.section199g]

def corporateCarryRows (x : YearOfCharity) (c : CompanyGiving) : List EstimateLine :=
  let ok := x.corporation && (x.year==2025 || x.year==2026)
  let base := restoredCompanyBase c
  let current := generalCompanyGifts x c
  let after := corporationNormal170 x.year base current
  let carries := ok && c.ordinaryVintage<x.year && x.year≤c.ordinaryVintage+5
  let total := corporationNormal170 x.year base (current+c.remainingVintageAfterEarlierContributions)
  [installmentLine ok after.2 ++ installmentLine carries (total.1-after.1),
   numbers carries (c.ordinaryVintage+5) ++ taxLine ok "Current year first, oldest balances next",
   installmentLine (ok && x.year≥2026 && after.2>0) base,
   installmentLine ok (after.2-100*x.lossOffsetOnExcess)]

def recipientConditions (x : YearOfCharity) (studentExpensesQualify : Bool) : List EstimateLine :=
  let o := x.gift.recipient
  let good := donee false x.corporation o
  let charity := o matches .charity ..
  let (inside,permitted,priv,lob,election,trust,used) :=
    match o with
    | .charity a b c d e f g => (a,b,c,d,e,f,g)
    | .warVeterans a c => (a,false,c,false,false,false,false)
    | _ => (false,false,false,false,false,false,false)
  let veteran := o matches .warVeterans ..
  let inUS := x.corporation && charity && trust
  [taxLine good "Eligible charitable donee",
   taxLine (good && (o matches .government ..)) "Exclusively public purpose",
   taxLine (good && charity) "Qualifying domestic charity",
   taxLine (charity && inside) "US organization",
   taxLine (charity && permitted) "Exclusive statutory purposes",
   taxLine (charity && priv) "No private inurement",
   taxLine (charity && lob && election) "Satisfies legislation and political campaign tests",
   taxUnless inUS (!used) "Corporate gift for eligible domestic use",
   taxLine (good && veteran) "Veterans' post or auxiliary",
   taxLine (veteran && inside) "Organized domestically",taxLine (veteran && priv) "No private inurement",
   taxLine (good && (o matches .lodge ..)) "Individual qualifying lodge support",
   taxLine (good && (o matches .burial ..)) "Qualified cemetery",taxLine (o==.chartered501c19) "Chartered veterans' organization",
   taxLine studentExpensesQualify "Student support deemed for use of organization"]

def outsideItemization (x : YearOfCharity) : List EstimateLine :=
  let current := x.nonitemizer && !x.corporation && x.year≥2026
  let eligible := recognizedNow x && isMoney x.gift.item && recordsSufficient false false x.gift &&
    major false x.gift.forUse x.gift.group && !x.supports509a3 && !x.gift.donorFund
  [baseLine current (currentCashNonitemizer x.year x.filing false x.contributionBaseNoLossCarryback
     x.allQualifiedCurrentCashExcludingAdvisedAnd509a3) ++ taxLine (current && eligible) "Include current payment in cash pool",
   taxLine (current && x.supports509a3) "Exclude supporting organization payment",
   taxLine (current && x.gift.donorFund) "Exclude donor-advised establishment or maintenance"]

end TaxLaw.IncomeDeductionsLaw
