import TaxLaw.QualifiedDisability
namespace TaxLaw.ExclusionLaw
open Lean
-- §529A(f). Federal amount if a single State can and
-- does file. The validity of a Medi-Cal claim, including
-- restrictions specific to California, is an external fact.
structure AssistanceClaim where
  ownerDied : Bool
  soleStateLawfulClaimFiled : Bool
  balance : Nat
  outstandingQualifiedDisabilityExpenses : Nat
  assistanceSinceEstablished : Nat
  buyInPremiumsFromAccountOrPaidByOrForBeneficiary : Nat
  deriving Repr, ToJson, FromJson
structure PaidPriority where
  reserved : Nat
  stateAsCreditor : Nat
  remainder : Nat
  additionalTaxOnClaim : Nat
  deriving Repr, ToJson, DecidableEq
def toCreditor (x : AssistanceClaim) : Option PaidPriority :=
 if !x.ownerDied || !x.soleStateLawfulClaimFiled then none
 else
   let free:=x.balance-x.outstandingQualifiedDisabilityExpenses
   let net:=x.assistanceSinceEstablished-x.buyInPremiumsFromAccountOrPaidByOrForBeneficiary
   some ⟨x.balance-free,min free net,free-net,0⟩
theorem after_outstanding (x : AssistanceClaim) (v : PaidPriority) :
 toCreditor x=some v ↔ x.ownerDied ∧ x.soleStateLawfulClaimFiled ∧
 v.reserved=min x.outstandingQualifiedDisabilityExpenses x.balance ∧
 v.reserved+v.stateAsCreditor+v.remainder=x.balance ∧
 v.stateAsCreditor≤x.assistanceSinceEstablished-x.buyInPremiumsFromAccountOrPaidByOrForBeneficiary ∧
 (v.remainder=0 ∨ v.stateAsCreditor=x.assistanceSinceEstablished-x.buyInPremiumsFromAccountOrPaidByOrForBeneficiary) ∧
 v.additionalTaxOnClaim=0 := by cases v;simp [toCreditor];grind

-- No personal details are inputs. FTB receives the required
-- copy under §17140.4(c) or §23711.4(c). Public research
-- may not identify an individual even indirectly.
inductive DisabilityRecord
 | treasuryReport (requiredOfficerOrDesigneeSecretaryAndBeneficiary simultaneousFTBCopy : Bool)
 | openingNotice (nameAndInformationSentAsRequiredToSecretary : Bool)
 | stateToSSA (electronicMonthlyAllBalancesAndRelevantDistributionsInSpecifiedForm : Bool)
 | publicResearch (aggregatesByDiagnosisAndCharacteristicsCanIdentifySomeone : Bool)
 deriving Repr,ToJson,FromJson
def submitted (ca : Bool) : DisabilityRecord → Bool
 | .treasuryReport ok copy => ok && (!ca || copy)
 | .openingNotice ok | .stateToSSA ok => ok
 | .publicResearch identifying => !identifying
theorem restricted_reports (ca : Bool) (k : DisabilityRecord) (v : Bool) :
 some (submitted ca k)=some v ↔ (v=true ↔ match k with
 | .treasuryReport ok copy => ok=true ∧ (ca=true → copy=true)
 | .openingNotice ok | .stateToSSA ok => ok=true
 | .publicResearch identifying => identifying=false) := by
 cases k <;> simp [submitted,sameAnswer v] <;> grind

structure RaisedLimit where
 oneRecordPerNewAccount : List Disability
 submission : California.Date
 treasurerToLegislatureUnder9795 : Bool
 reportedCount : Nat
 deriving Repr,ToJson,FromJson
def newByAge (x : Disability) := eligiblePerson x && !eligiblePerson {x with year:=2025}
theorem counting_rule (x : Disability) :
 newByAge x ↔ DisabilityTest x ∧ x.year≥2026 ∧ x.onsetAge≥26 := by
 have h := onset_first {x with year:=2025}
 simp [DisabilityTest] at h
 simp [newByAge,onset_first,DisabilityTest];grind
def by2030 (x : RaisedLimit) : Option (Nat × Bool) :=
 if !x.submission.valid || x.submission.year<2026 || x.oneRecordPerNewAccount.any (·.year>x.submission.year) then none
 else let n:=(x.oneRecordPerNewAccount.filter newByAge).length
      some (n,x.treasurerToLegislatureUnder9795 && x.submission.stamp≤20300101 && n==x.reportedCount)
theorem indicator_and_deadline (x : RaisedLimit) (v : Nat × Bool) :
 by2030 x=some v ↔ x.submission.valid ∧ 2026≤x.submission.year ∧
 (∀ a ∈ x.oneRecordPerNewAccount, a.year≤x.submission.year) ∧
 v.1=(x.oneRecordPerNewAccount.filter newByAge).length ∧
 (v.2=true ↔ x.treasurerToLegislatureUnder9795 ∧ x.submission.stamp<20300102 ∧
             x.reportedCount=v.1) := by cases v;simp [by2030];grind
def ageReport (day : Nat) : RaisedLimit :=
 ⟨[diagnosed 25 2026,diagnosed 26 2026,diagnosed 45 2027],⟨2030,1,day⟩,true,2⟩
end TaxLaw.ExclusionLaw
