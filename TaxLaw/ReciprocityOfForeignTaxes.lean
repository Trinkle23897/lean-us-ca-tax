import TaxLaw.CompanyBusinessTests
import TaxLaw.Treaty

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California (Date)
deriving instance Repr, ToJson, FromJson for International.Transparency, International.ReserveBank
deriving instance Repr, DecidableEq, ToJson, FromJson for International.Parity

structure TreatyItem where
  transparency : International.Transparency
  nraOrForeignCorporation : Bool
  connectedUSBusiness : Bool
  expatriation877b : Bool
  ordinaryWithholdingBP : Nat
  treatyWithholdingBP : Nat
  item : Nat
  deriving Repr, ToJson, FromJson
def deemedWithoutPE (x : TreatyItem) :=
  x.nraOrForeignCorporation && !x.connectedUSBusiness && !x.expatriation877b
def treatyWithheld (x : TreatyItem) : Option Nat := do
  guard (x.treatyWithholdingBP ≤ x.ordinaryWithholdingBP && x.ordinaryWithholdingBP ≤ 10000)
  let relief := International.treatyAllowance x.transparency
  return Withheld.cents x.item (if relief then x.treatyWithholdingBP else x.ordinaryWithholdingBP)
def treatyReliefRows (x : TreatyItem) : List Finding :=
  let t := x.transparency
  let z := treatyWithheld x
  [centsIf z.isSome (z.getD 0) ++ reviewIf z.isNone "Check withholding rates and treaty documentation.",
   instructionIf true "Apply §7852(d) to treaty conflicts.",
   instructionIf (deemedWithoutPE x) "Deem no U.S. permanent establishment for treaty exemption or reduction on this item.",
   instructionIf (International.denied894 t) "Deny the foreign person's reduced withholding rate.",
   instructionIf (!t.itemOfInvestorThere) "Foreign law does not attribute this item to the investor.",
   instructionIf (!t.treatyAddressesPartnership) "Partnership income provision absent.",
   instructionIf (!t.taxesDistributionThere) "Foreign country does not tax this distribution.",
   reviewIf (!t.ordinaryTreatyConditionsAndRegulationsMet) "Confirm other treaty entitlements and §1.894-1 transparency rules."]
def dividendThroughPartnership (attributed : Bool) : TreatyItem :=
  ⟨⟨true,attributed,false,false,true⟩,true,false,false,3000,1500,50000⟩
def bankExemption (x : International.ReserveBank) :=
  if International.coveredBank x && !x.commercialBankingOrActivity then x.receipt else 0
def bankExemptionRows (x : International.ReserveBank) : List Finding :=
  [amountIf true (bankExemption x)]
theorem withholding_and_reserve_uses :
    treatyWithheld (dividendThroughPartnership false) = some 1500000 ∧
    treatyWithheld (dividendThroughPartnership true) = some 750000 ∧
    bankExemption ⟨true,false,true,true,6000⟩ = 0 := by decide +kernel

-- Dates and findings are hypothetical. §§891 and 896 use different start rules.
structure PresidentialAction where
  begins : Date
  ends : Date
  imposed : Date
  lifted : Option Date
  coveredFindingAndCountry : Bool
  baseTaxCents : Nat
  deriving Repr, ToJson, FromJson
def validAction (x : PresidentialAction) :=
  x.begins.valid && x.ends.valid && x.begins.stamp ≤ x.ends.stamp &&
    x.imposed.valid && x.lifted.all (fun d => d.valid && x.imposed.stamp ≤ d.stamp)
def proclamationOf (x : PresidentialAction) : International.Proclamation :=
  ⟨civilDay x.begins,civilDay x.ends,civilDay x.imposed,x.lifted.map civilDay,x.coveredFindingAndCountry⟩
structure DiscriminatoryTax extends PresidentialAction where
  sectionNumber : Nat
  taxableBefore151AndPartVIII : Nat
  deriving Repr, ToJson, FromJson
def annualDiscriminatoryTax (x : DiscriminatoryTax) : Option Nat := do
  guard (validAction x.toPresidentialAction)
  let applies := International.sameYear (proclamationOf x.toPresidentialAction) &&
    [1,3,11,801,831,852,871,881].contains x.sectionNumber
  return if applies then International.doubledCents x.baseTaxCents x.taxableBefore151AndPartVIII else x.baseTaxCents
def discriminatoryTaxRows (x : DiscriminatoryTax) : List Finding :=
  let n := annualDiscriminatoryTax x
  [centsIf n.isSome (n.getD 0) ++ reviewIf n.isNone "Check the year and proclamation dates."]

structure UnequalBurden extends PresidentialAction where
  remedy : International.Parity
  noticeBothHouses : Date
  withdrawalNoticeBothHouses : Option Date
  failureToReviseAfterRequest : Bool
  publicInterest : Bool
  adjustedComparableTaxCentsUnderProclamation : Nat
  deriving Repr, ToJson, FromJson
def advanceCongressNotice (notice issued : Date) :=
  notice.valid && civilDay notice+30 ≤ civilDay issued
def validParity (x : UnequalBurden) :=
  validAction x.toPresidentialAction && advanceCongressNotice x.noticeBothHouses x.imposed &&
  x.lifted.all (fun d => x.withdrawalNoticeBothHouses.any (advanceCongressNotice · d))
def activeParity (x : UnequalBurden) :=
  let q := proclamationOf x.toPresidentialAction
  validParity x && x.failureToReviseAfterRequest && x.publicInterest &&
    International.stillApplies q && q.declared < q.firstDay
def parityTax (x : UnequalBurden) : Option Nat :=
  if !validParity x then none
  else some (if activeParity x then x.adjustedComparableTaxCentsUnderProclamation else x.baseTaxCents)
def parityRows (x : UnequalBurden) : List Finding :=
  let a := x.remedy == .pre1967
  let act := activeParity x
  let lifted := validParity x && x.lifted.any (fun d => d.stamp < x.begins.stamp)
  let n := parityTax x
  [dateIf a x.imposed,
   instructionIf (a && x.coveredFindingAndCountry) "Comparable foreign source tax more burdensome than U.S. tax on similar domestic source income.",
   instructionIf (a && x.failureToReviseAfterRequest) "Requested revision refused.",
   instructionIf (a && x.publicInterest) "Pre-1967 provisions in the public interest.",
   centsIf (a && act) x.adjustedComparableTaxCentsUnderProclamation,
   dateIf (!a) x.imposed,
   instructionIf (!a && x.coveredFindingAndCountry) "Effective rate higher than for similar local taxpayers.",
   instructionIf (!a && x.failureToReviseAfterRequest) "Requested elimination refused.",
   instructionIf (!a && x.publicInterest) "Effective rate adjustment in the public interest.",
   centsIf (!a && act) x.adjustedComparableTaxCentsUnderProclamation ++
     instructionIf (!a && act) "Match comparable effective tax by adjusting deductions, credits, exemptions or rate.",
   optionalDate x.lifted,
   instructionIf (a && lifted) "Removed the greater burden.",
   instructionIf (!a && lifted) "Removed the higher effective rate.",
   centsIf lifted x.baseTaxCents,
   dateIf (validParity x) x.noticeBothHouses ++ reviewIf n.isNone "Both houses require thirty days of notice, including for withdrawal.",
   centsIf n.isSome (n.getD 0)]
def modeledProclamation (day : Date) : PresidentialAction :=
  ⟨⟨2025,1,1⟩,⟨2025,12,31⟩,day,none,true,490000⟩
def discriminatorySample : DiscriminatoryTax :=
  ⟨{modeledProclamation ⟨2025,1,1⟩ with baseTaxCents := 210000},11,10000⟩
def paritySample (imposed notice : Date) : UnequalBurden :=
  ⟨modeledProclamation imposed,.matchEffectiveRate,notice,none,true,true,620000⟩
theorem calendar_start_and_congress_notice :
    annualDiscriminatoryTax discriminatorySample = some 420000 ∧
    International.doubledCents 490000 10000 = 800000 ∧
    parityTax (paritySample ⟨2025,1,1⟩ ⟨2024,12,2⟩) = some 490000 ∧
    parityTax (paritySample ⟨2024,12,31⟩ ⟨2024,12,1⟩) = some 620000 ∧
    parityTax (paritySample ⟨2024,12,31⟩ ⟨2024,12,2⟩) = none := by decide +kernel
end TaxLaw.CorporateEarningsLaw
