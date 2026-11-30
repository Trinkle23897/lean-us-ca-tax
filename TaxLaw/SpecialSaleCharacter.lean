import TaxLaw.ExemptionComponents
import TaxLaw.DealerInvestments
import TaxLaw.TransfersOfInventions

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open AssetCharacterLaw (Dealer Improver Patent AlienFirm)

def patentAssignment (p : Patent) : List EstimateLine :=
  let answer := AssetCharacterLaw.patent p
  let ok := answer==some true
  let maker := p.individual && p.maker
  let related := AssetCharacterLaw.related p.toMaker
  let buyer := p.individual && p.paidBeforeReduction && !p.employer && !related
  let t := metTest
  [taxLine ok "Long-term capital asset sale or exchange." ++ missingEstimate answer.isNone "Invalid ownership share.",
   t (ok && p.periodicOrContingentPayments),t (ok && p.periodicOrContingentPayments),
   t (maker || buyer),t maker,t buyer,t p.employer,t related,t (AssetCharacterLaw.related p.toAcquirer),
   t (p.toAcquirer.fractions.any (fun a=>a.valid && a.owned*4≥a.total)),
   t p.toAcquirer.spouseAncestorOrDescendant,numbers p.individual 871]

def investmentDealer (d : Dealer) : List EstimateLine :=
  let special := AssetCharacterLaw.specialist d
  let c := AssetCharacterLaw.barred d
  let t := metTest
  [taxLine c.1 "Capital asset treatment barred for gain.",t (AssetCharacterLaw.timely d),t (!d.heldForCustomersAfterCutoff),
   taxUnless (d.securitySaleByDealer && d.firstInvestmentRecordDay.isSome) d.bank582 "Ordinary treatment barred for loss.",
   t d.securitySaleByDealer,t special,numbers special 7,t special,
   t (d.nationalExchangeMember && d.registeredSpecialist && d.meetsSEC),t d.nationalExchangeMember,t d.registeredSpecialist,t d.meetsSEC,
   taxLine (d.purchaseRightIdentifiedDayAcquired==some false) "Acquired security ineligible through option."]

structure LotToSell where
  tract : Markets.Tract
  selected : Nat
  outsideSubstantialValueEnhancingImprovements : List Improver := []
  previouslyContiguous : Bool := false
  exceptBarrier : Bool := false
  deriving Repr, ToJson, FromJson

namespace LotToSell
def adjusted (x : LotToSell) : Markets.Tract :=
  let newWork := x.outsideSubstantialValueEnhancingImprovements.any AssetCharacterLaw.ownerImproved
  let f := fun (a : Markets.LandLot) =>
    {a with relevantSubstantialImprovementAndEnhancement:=a.relevantSubstantialImprovementAndEnhancement || newWork}
  {x.tract with lotsThisYear:=x.tract.lotsThisYear.modify x.selected f}
def ordinary (x : LotToSell) : Option Nat := do
  let p ← AssetCharacterLaw.sixthYear x.adjusted
  p.2[x.selected]?
def lines (x : LotToSell) : List EstimateLine :=
  let p := x.adjusted
  let n := x.ordinary
  let a := p.lotsThisYear[x.selected]?
  let group := fun (e : Improver) => match e with | .lessee _ => 1 | .government _ => 2 | _ => 0
  let byWhom := fun i => metTest (x.outsideSubstantialValueEnhancingImprovements.any
    (fun u => group u==i && AssetCharacterLaw.ownerImproved u))
  let t := fun f=>metTest (a.any f)
  [taxLine n.isSome "Subdivision or activities incident to sale alone do not create dealer property.",
   metTest (!p.otherPropertyHeldForCustomersThisYear && !p.anyPiecePreviouslyDealerOutsideException),
   t (fun l=> !l.relevantSubstantialImprovementAndEnhancement),byWhom 0,byWhom 1,byWhom 2,
   t (fun l=>l.inheritedOrDevised || l.completeHoldingYears≥5),
   fractionLine (n.isSome && Markets.sixth p) (n.getD 0) 20,
   baseLine n.isSome ((a.map (·.sellingExpenses)).getD 0),
   t (fun l=>l.completeHoldingYears≥10 && l.onlyNecessaryRoadsAndUtilitiesApproved && l.waivedAllBasisAdjustments),
   t (·.onlyNecessaryRoadsAndUtilitiesApproved),t (·.onlyNecessaryRoadsAndUtilitiesApproved),t (·.waivedAllBasisAdjustments),
   taxLine (x.previouslyContiguous || x.exceptBarrier) "Count connected pieces together."
     ++ taxLine p.completedFiveYearGapBeforeFirstSale "Start a new tract."]
end LotToSell

def familyAssetSold (x : Markets.Transfer × Int) : List EstimateLine :=
  let (p,_) := x
  let byType := fun (u : Markets.Relation) => match u with
    | .corporation _ => 6 | .partnership .. => 7 | .entity267b3_10_11_12 => 8
    | .beneficiaryOrSpouse _ => 3 | .executorBeneficiary _ => 4 | .employerOrRelatedAndControlled419eFund => 10
  let found := fun i => p.linksAfterAttribution.any (fun u=>byType u==i && Markets.connected u)
  let control := found 6 || found 7 || found 8
  let y := AssetCharacterLaw.byValue x
  let t := fun i=>metTest (found i)
  [knownDollars y ++ missingEstimate y.isNone "Check attributed fractions.",
   metTest (p.linksAfterAttribution.any Markets.connected),metTest control,t 3,t 4,metTest control,t 6,t 7,t 8,
   taxLine control "Apply modified §267(c) attribution.",t 10,t 10,t 10,metTest p.patentApplication]

def outboundIntangibles (q : AlienFirm) :=
  [knownDollars (AssetCharacterLaw.byVote q) ++ missingEstimate (!q.votesAfter958.valid) "Check §958 voting power.",
   metTest q.votesAfter958.majority]

deriving instance DecidableEq for Markets.Retained

def retainedRights (q : Markets.License) : List EstimateLine :=
  let ok := q.franchiseTrademarkOrTradeName && q.transferIncludingRenewal
  let n := Markets.licenseEffect q
  let contingent := ok && q.contingentOnProductivityUseOrDisposition
  let regular := q.annualIncludingOptionsAndExpectedRenewals && q.similarAmountOrFixedFormula
  let t := metTest
  let held := fun i=>t (ok && q.retained.contains i)
  [taxLine (ok && !q.retained.isEmpty) "Bar capital asset treatment of transfer.",
   t ok,t q.franchiseTrademarkOrTradeName,t (!q.retained.isEmpty),held .disapproveAssignment,held .terminateAtWill,
   held .quality,held .exclusiveSalesOrAdvertising,held .substantiallyAllPurchases,held .substantialVariableProceeds,
   t q.transferIncludingRenewal,taxLine contingent "Contingent receipts have ordinary character.",
   baseLine ok n.deductible162,t (contingent && regular),t contingent,t regular,t q.annualIncludingOptionsAndExpectedRenewals,
   t q.similarAmountOrFixedFormula,baseLine ok n.toCapitalAccount,taxLine ok "Include option and expected renewal terms."]

def finalSubdivision (rent : Bool) : LotToSell :=
  {tract:=AssetCharacterLaw.parcels 4, selected:=0,outsideSubstantialValueEnhancingImprovements:=[.lessee rent]}
def technologyPaidAbroad : AlienFirm := ⟨true,62000,⟨501,1000⟩⟩

theorem asset_rights_and_improvements :
    (finalSubdivision false).ordinary=some 4000 ∧ (finalSubdivision true).ordinary=none ∧
    AssetCharacterLaw.byValue (AssetCharacterLaw.application 500)=some 0 ∧
    AssetCharacterLaw.byVote technologyPaidAbroad=some 62000 := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
