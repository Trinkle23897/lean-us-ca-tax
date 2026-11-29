import TaxLaw.DealerAdvance
import TaxLaw.Households
namespace TaxLaw.ReturnsData
open SourceReading Procedure Merchants Lean
structure Copies where
  federalSection : String
  federalRequired : Bool
  newPartIIIFrom2009 : Bool
  directSales6041AbOrCriminal6050Ig : Bool
  nontaxableInterest : Bool
  ftbInstructsCopy : Bool
  federalRequiresRecipientStatement : Bool
def incorporated (x : Copies) :=
  x.federalRequired && x.ftbInstructsCopy && !x.directSales6041AbOrCriminal6050Ig && !x.nontaxableInterest &&
   (x.newPartIIIFrom2009 ||
    ["6034A","6039","6039C","6041","6041A","6042","6045","6049","6050H","6050I",
     "6050J","6050K","6050L","6050N","6050P","6050Q","6050R","6050S","6052",
     "6034(a)","6039I","6039J","6050V","6050W"].contains x.federalSection)
def stateCopy : Article "CA:18631" :=
  ⟨onFacts (fun x : Copies => (incorporated x,incorporated x && x.federalRequiresRecipientStatement))⟩
theorem must_first (x : Copies) (a : incorporated x) :
    x.federalRequired = true ∧ x.ftbInstructsCopy = true := by simp only [incorporated, Bool.and_eq_true] at a; grind
structure Network where
  belongsToCoveredNetwork : Bool
  caAddress : Bool
  qualifyingAppDriver : Bool
  networkCompanyPayor : Bool
  count : Nat
  reportableGrossDollars : Nat
  cardNotThirdParty : Bool
  ftbRequiresCorrespondingCopy : Bool
  deriving Repr,ToJson,FromJson
def federalK (x : Network) :=
  x.belongsToCoveredNetwork && x.count>0 &&
   (x.cardNotThirdParty || (x.reportableGrossDollars>20000 && x.count>200))
def formK : Article "US:6050W" := ⟨onFacts federalK⟩
def appDriver (x : Network) :=
  x.belongsToCoveredNetwork && !x.cardNotThirdParty && x.caAddress &&
    x.qualifyingAppDriver && x.networkCompanyPayor && x.reportableGrossDollars ≥ 600
def stateK (x : Network) :=
  incorporated ⟨"6050W", federalK x,false,false,false,x.ftbRequiresCorrespondingCopy,true⟩ || appDriver x
theorem driver_alone (x : Network) (only : appDriver x) (few : x.count ≤ 200) :
    stateK x = true ∧ federalK x = false := by
  have h : x.cardNotThirdParty = false := by simp [appDriver] at only; grind
  simp [stateK,federalK,h,only,Nat.not_lt.mpr few]
end TaxLaw.ReturnsData
