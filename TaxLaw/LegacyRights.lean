import TaxLaw.LeasePossession
namespace TaxLaw.Parcel
open SourceReading Procedure Merchants Lean
def finalDeLuz := 19551225
def end1963 := 19630726
structure Extension where
  acted : Date
  authorizedWithoutAnyReductionForValuationIncrease : Bool
  deriving Repr,ToJson,FromJson
structure Legacy where
  taxableInterestExemptLand : Bool
  productionRight : Bool
  leaseOutsideAllHydrocarbonRights : Bool
  created : Date
  changes : List Extension
  previouslyReducedForInclusiveValuationBefore107_2 : Bool
  previouslyReducedForInclusiveValuationBefore107_3 : Bool
  openMarket : Nat
  unexpiredRentPresentValue : Nat
  exemptShareValue : Nat
  deriving Repr,ToJson,FromJson
def oldNet (l : Legacy) := l.taxableInterestExemptLand && l.leaseOutsideAllHydrocarbonRights &&
  !l.productionRight && l.created.stamp < finalDeLuz &&
    !l.changes.any (fun d => d.acted.stamp ≥ finalDeLuz)
def oil (l : Legacy) := l.taxableInterestExemptLand && l.productionRight
def excludedExtension (d : Extension) :=
  d.acted.stamp > finalDeLuz && !d.authorizedWithoutAnyReductionForValuationIncrease
def firstLoss (l : Legacy) :=
  l.changes.any (fun d => excludedExtension d && d.acted.stamp ≤ end1963)
def secondLoss (l : Legacy) :=
  l.changes.any (fun d => excludedExtension d && d.acted.stamp > end1963)
def preOil (l : Legacy) := oil l && l.created.stamp < finalDeLuz &&
  !firstLoss l && !secondLoss l && !l.previouslyReducedForInclusiveValuationBefore107_2
def midOil (l : Legacy) := oil l && l.created.stamp ≤ end1963 &&
  (l.created.stamp ≥ finalDeLuz || firstLoss l) && !secondLoss l &&
  !l.previouslyReducedForInclusiveValuationBefore107_3
def excludedRoyalties (l : Legacy) := l.openMarket - l.exemptShareValue
def leaseRent : Article "CA:107.1" :=
  ⟨direct oldNet (fun l => (l.openMarket-l.unexpiredRentPresentValue,"Lessee, same percentage as tangible property on roll"))⟩
def exemptShareA : Article "CA:107.2" := ⟨direct preOil excludedRoyalties⟩
def exemptShareB : Article "CA:107.3" := ⟨direct midOil excludedRoyalties⟩
theorem unique_period (l : Legacy) (h : preOil l) : midOil l = false := by
  simp [preOil] at h
  simp [midOil,h.1.1.2, Nat.not_le.mpr h.1.1.1.2]
structure LeaseValue where
  under107_1 : Bool
  under107_2 : Bool
  under107_3 : Bool
  valueUnderLegacyRule : Option Nat
  deriving Repr,DecidableEq,ToJson
def legacy (l : Legacy) : Except String LeaseValue := do
  if !l.created.valid || l.created.year > 2025 || l.exemptShareValue > l.openMarket ||
      (l.leaseOutsideAllHydrocarbonRights && l.productionRight) ||
      !l.changes.all (fun d => d.acted.valid && d.acted.stamp ≥ l.created.stamp &&
                             d.acted.stamp != finalDeLuz && d.acted.year ≤ 2025) then
    throw "Review the effective interests, precise date of finality, adjustment grounds and appraisals."
  return ⟨oldNet l,preOil l,midOil l,if oldNet l then some (l.openMarket - l.unexpiredRentPresentValue)
    else if preOil l || midOil l then some (excludedRoyalties l) else none⟩
def createdBefore (gas : Bool) (renewal : Nat) (protectedRate : Bool) : Legacy :=
  ⟨true,gas,!gas,⟨1954,7,1⟩,if renewal=0 then [] else [⟨⟨1963,7,renewal⟩,protectedRate⟩],
    false,false,1200000,530000,if gas then 76000 else 0⟩
end TaxLaw.Parcel
