import TaxLaw.PastCounty
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.RealEstateLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)
open Weather (Delinquencies)
deriving instance Repr, ToJson, FromJson for Delinquencies

-- Claims at 5pm refer only to the affected event, the relevant roll
-- and the ordinance and cutoff in the cited section.
inductive DisasterAccounts where
  | flood (z : Delinquencies)
  | notify (fiscalStart : Nat) (eligible specialOrdinance : Bool)
          (regularDeferred firstSupplementDeferred timelySupplementClaims : Nat)
  | certify (fiscalStart : Nat) (eligible andCertified : Bool) (amount : Nat)
  | settle (fiscalStart : Nat) (eligible ordinance : Bool) (allocation specifiedLostRevenue : Nat)
  | procedure (eligibleCountyOrChapterMatter : Bool)
  deriving Repr, ToJson, FromJson

inductive FiscalAssistance where
  | outside
  | collectorCertifiesToFinance (byDate : Date) (amount : Nat) (priorBasisPoints : List Nat)
  | financeToController (numerator denominator : Nat) (verificationWithin : Option Nat)
                        (workingDaysFromReceiptToAllocate : Nat)
  | settleWithGeneralFund (byDate : Date) (difference : Int) (mustPayNegativeBack : Bool)
  | controllerReviewAndAudit
  | claimReviewStandardsWithoutOAL (includeController : Bool)
  | informEligibleOwnersWithEveryReasonableEffort
  deriving Repr, ToJson, DecidableEq

def historicalRollBalance (y a loss : Nat) (returnDeficit : Bool) :=
  FiscalAssistance.settleWithGeneralFund ⟨y+1,12,31⟩ ((a:Int)-loss)
                         (returnDeficit && a<loss)

def accountsForDisaster (k : String) : DisasterAccounts → Option (Resolution FiscalAssistance)
  | .flood q => do
    let avg := q.bp1982+q.bp1983+q.bp1984
    guard (q.bp1982≤10000 && q.bp1983≤10000 && q.bp1984≤10000 &&
       q.collectedToCertification≤q.delinquentAt5April10 && q.delinquentAt5April10≤q.unpaidAt5April10)
    if k=="182" then
      return .onlyWhen q.eligible .outside
        (.collectorCertifiesToFinance ⟨1986,5,31⟩ (q.delinquentAt5April10-q.collectedToCertification)
         [q.bp1982,q.bp1983,q.bp1984])
    guard (k=="183")
    return .onlyWhen (q.eligible && q.certified) .outside
              (.financeToController (q.unpaidAt5April10*(30000-avg)) 30000 none 10)
  | .notify y eligible ordinance r s claims => do
    match k with
    | "182.5" => return .onlyWhen (y==1985 && eligible && ordinance)
                       .outside (.collectorCertifiesToFinance ⟨1986,5,1⟩ claims [])
    | "197.2" => return .onlyWhen (y==1989 && eligible)
                       .outside (.collectorCertifiesToFinance ⟨1990,1,15⟩ (r+s) [])
    | "197.3" => return .onlyWhen (y==1989 && eligible && ordinance)
                       .outside (.collectorCertifiesToFinance ⟨1990,1,31⟩ claims [])
    | _ => none
  | .certify y eligible certified total => do
    guard (k=="184" || k=="197.4")
    let quake := k=="197.4"
    return .onlyWhen (eligible && certified && y==(if quake then 1989 else 1985))
              .outside (.financeToController total 1 (if quake then some 30 else none) 10)
  | .settle y eligible ordinance allocation losses => do
    guard (["187","187.5","197.5","197.6"].contains k)
    let supplement := k=="187.5" || k=="197.6"
    let quake := k=="197.5" || k=="197.6"
    return .onlyWhen (y==(if quake then 1989 else 1985) && eligible && (ordinance || !supplement))
                    .outside (historicalRollBalance y allocation losses (k != "187.5"))
  | .procedure ok => do
    match k with
    | "188" | "197.8" => return .onlyWhen ok .outside .controllerReviewAndAudit
    | "188.5" | "198" => return .onlyWhen ok .outside (.claimReviewStandardsWithoutOAL (k=="188.5"))
    | "189" => return .onlyWhen ok .outside .informEligibleOwnersWithEveryReasonableEffort
    | _ => none

theorem opposite_direction (a loss : Nat) (short : a<loss) :
    historicalRollBalance 1989 a loss true =
      .settleWithGeneralFund ⟨1990,12,31⟩ (-((loss-a:Nat):Int)) true := by
  simp [historicalRollBalance,short]
  omega

def oldRoll (quake : Bool) (loss : Nat) : DisasterAccounts :=
   .settle (if quake then 1989 else 1985) true true 750000 loss

def affectedReceipts : DisasterAccounts := .flood ⟨true,500000,430000,70000,100,300,200,true⟩

theorem two_pct_retained :
    resolve (accountsForDisaster "183") affectedReceipts =
        some (.financeToController (490000*30000) 30000 none 10) := by decide +kernel

theorem different_negative_duties :
    resolve (accountsForDisaster "187.5") (oldRoll false 780000) =
         some (.settleWithGeneralFund ⟨1986,12,31⟩ (-30000) false) ∧
    resolve (accountsForDisaster "197.6") (oldRoll true 780000) =
         some (.settleWithGeneralFund ⟨1990,12,31⟩ (-30000) true) := by decide +kernel

theorem lost_tax_distribution (k : String) (x : DisasterAccounts) (v : FiscalAssistance) :
    resolve (accountsForDisaster k) x=some v ↔ permits (accountsForDisaster k) x v :=
  prescribed_effect (accountsForDisaster k) x v
end TaxLaw.RealEstateLaw
