import TaxLaw.PublicTaxWarrants
import TaxLaw.DifferentLiens

namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean

-- Ranking relative to a single competing claim. Timestamps share one
-- chronological scale; when the time within a day matters, use that
-- precision. A security interest perfected before the first state filing
-- stays protected if the state has yet to file.
structure InsolvencyClaim where
  owedUnderPart : ExciseSecurity.Amounts
  insolvent : Bool
  voluntaryAssignment : Bool
  estateHeldByExecutorsAdministratorsOrHeirs : Bool
  estateAssets : Nat
  decedentDebts : Nat
  absent : Bool
  absconding : Bool
  concealed : Bool
  lawfullyLeviedEstateOrEffects : Bool
  stateRecordedOrFiled7171 : Option Nat
  otherLienOrSecurityInterestRecordedOrPerfected : Option Nat
  personalServices1204 : Bool
  personalServices1206 : Bool
  deriving Repr, ToJson, FromJson

def insolvencyRank (q : InsolvencyClaim) : Merchants.Rank :=
  ⟨q.insolvent, q.voluntaryAssignment,
   q.estateHeldByExecutorsAdministratorsOrHeirs && q.estateAssets < q.decedentDebts,
   (q.absent || q.absconding || q.concealed) && q.lawfullyLeviedEstateOrEffects,
   q.otherLienOrSecurityInterestRecordedOrPerfected.any fun t =>
      q.stateRecordedOrFiled7171.all (fun s => t < s),
   q.personalServices1204 || q.personalServices1206⟩

def preferredAmount (src : String) (q : InsolvencyClaim) :=
  ExciseSecurity.priorDebt (src != "50138") (insolvencyRank q) q.owedUnderPart
def preferenceRows (src : String) (q : InsolvencyClaim) : Plan Effect :=
  let r := insolvencyRank q
  let trigger := r.insolvent || r.voluntarilyAssigned || r.insufficientEstate ||
    r.absentConcealedOrAbscondedAndLevy
  let excepted := r.priorRecordedOrPerfected || r.preferredPersonalServices1204or1206
  ⟨src,[
    [clause trigger excepted (.instruction "Satisfy the covered state debt first relative to this competing claim."),
     clause trigger excepted (.cents (preferredAmount src q))],
    directRow r.insolvent "Insolvency supports priority.",
    directRow r.voluntarilyAssigned "Voluntary assignment supports priority.",
    directRow r.insufficientEstate "The estate held for the decedent cannot pay all debts.",
    directRow r.absentConcealedOrAbscondedAndLevy "Legal process reached this absent, concealed or absconding person's estate.",
    directRow (trigger && r.priorRecordedOrPerfected) "This section gives no preference over the earlier recorded or perfected interest.",
    directRow (trigger && r.preferredPersonalServices1204or1206)
      "State priority is subordinate to the preferred CCP personal service claim."]⟩
def rankExample : InsolvencyClaim :=
  ⟨⟨600,25,70⟩,false,false,true,800,801,false,false,false,false,some 100,some 100,false,false⟩
theorem lien_rank_and_amount :
    preferredAmount "50138" rankExample = 670 ∧
    preferredAmount "19253" rankExample = 695 ∧
    preferredAmount "19253" {rankExample with estateAssets := 801} = 0 ∧
    preferredAmount "19253" {rankExample with stateRecordedOrFiled7171 := some 101} = 0 ∧
    preferredAmount "19253" {rankExample with personalServices1206 := true} = 0 :=
  by decide +kernel
end TaxLaw.StateProcedureLaw
