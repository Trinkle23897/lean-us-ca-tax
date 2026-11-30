import TaxLaw.CasualtyTax
import TaxLaw.InsuranceCorporationTax
import TaxLaw.CompanyBusinessTests

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open Insurers (Casualty Regular)
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

abbrev NonlifeTaxpayer := Insurers.Casualty
abbrev NonlifeTaxes := Insurers.Regular

def smallCompanyRows (p : Casualty × List Bool) : List Finding :=
  let (q,regularFromFirstYearThroughLast) := p
  let e := q.election
  let r := (Insurers.casualty q).toOption
  let ok := r.isSome
  let f := (r.map (·.federalCents)).getD 0
  let eligible := Insurers.alternative e
  let spread := Insurers.spread e
  let alt := ok && eligible
  let owners := e.interests.filter Insurers.specified
  let count := fun (g : Insurers.Holder → Bool) => countIf ok (owners.filter g).length
  let tell := instructionIf ok
  let checked := !regularFromFirstYearThroughLast.isEmpty &&
    regularFromFirstYearThroughLast.getLast? == some (!eligible)
  let closed := ok && checked && !Insurers.regularNOLBridge regularFromFirstYearThroughLast
  [centsIf (ok && !eligible) f ++
     reviewIf (!ok) "Check nonlife classification, related premiums, ownership, election and taxpayer status.",
   centsIf alt f,instructionIf alt "Use §834 taxable investment income.",
   amountIf ok (max e.groupNetIncludingOwn e.groupDirectIncludingOwn),
   instructionIf (ok && (spread || owners.all Insurers.acceptable)) "Diversification requirement satisfied.",
   instructionIf (ok && Insurers.activeElection e) "Election is in force.",
   tell "Election continues for eligible years until consented revocation.",
   instructionIf alt "At least one diversification test holds.",
   ratioIf ok (e.aggregatedUnderlyingPolicyholderPremiums.foldl max 0) e.aggregatedUnderlyingPolicyholderPremiums.sum ++
     instructionIf (ok && spread) "Each aggregated policyholder contributes at most 20%.",
   countIf (ok && !spread) (owners.filter (fun h => !Insurers.acceptable h)).length,
   count (fun h => h.additionalInsurerInterestOfCitizenSpouseBP > 0),countIf ok owners.length,
   count (·.descendedFromAssetOwnerOrSpouseIncludesAdoption),count (·.spouseOfSuchDescendant),
   count (·.nonCitizenSpouseOfAssetOwner),
   tell "Compare direct and indirect ownership percentages.",
   tell "Limit specified assets to the relevant holder-family pool.",
   tell "Use insured trades, businesses, rights or assets.",
   tell "Trace interests through estates, trusts, corporations and partnerships.",
   ratioIf ok 2 100,tell "Aggregate related premiums.",
   amountIf ok e.groupNetIncludingOwn ++ amountIf ok e.groupDirectIncludingOwn,
   countIf ok e.aggregatedUnderlyingPolicyholderPremiums.length,
   tell "Apply modified §1563(a).",tell "Use more than 50% ownership.",
   tell "Disapply §1563(a)(4) and (b)(2)(D).",
   tell "Look through fronting, reinsurance and intermediaries to underlying policyholders.",
   amountIf ok 2850000,amountIf ok 2200000,tell "§1(f) adjustment using 2013.",
   amountIf ok 50000,
   instructionIf closed "No §172 loss may cross the ineligible year." ++
     reviewIf (!regularFromFirstYearThroughLast.isEmpty && !checked) "Reconcile the final year with this return.",
   instructionIf (closed && (eligible || regularFromFirstYearThroughLast.head? == some false)) "An endpoint is outside §831(a).",
   instructionIf (closed && regularFromFirstYearThroughLast.tail.dropLast.contains false) "Intervening year outside §831(a).",
   tell "Apply §816(a) insurance business test.",
   instructionIf alt "Report the information required for diversification.",
   instructionIf true "Foreign carriers use §842.",
   instructionIf true "Determine exemption under §501(c)(15) before applying §831."]

def nonlifeAnnualRule (k : String) (q : Casualty) : Option (Resolution Regular) :=
  if !["US:831","US:832","US:833","US:834","US:846"].contains k then none
  else (Insurers.casualty q).toOption.map (fun r => .onlyWhen true r r)
theorem nonlifeAnnual_cases (k : String) (q : Casualty) (r : Regular) :
    resolve (nonlifeAnnualRule k) q = some r ↔ permits (nonlifeAnnualRule k) q r :=
  prescribed_effect _ _ _
def electionResult (premiums gap : Nat) :=
  (Insurers.casualty (Insurers.propertyExample premiums true gap)).toOption.map (·.investmentOnly)
set_option maxRecDepth 60000 in
theorem small_insurer_premium_and_holder_edges :
    electionResult 2850000 200 = some true ∧ electionResult 2850001 200 = some false ∧
    electionResult 2850000 201 = some false := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
