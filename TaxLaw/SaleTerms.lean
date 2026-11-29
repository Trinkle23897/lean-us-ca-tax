import TaxLaw.ZoneFinding
import TaxLaw.LocalReading
import TaxLaw.Resale
namespace TaxLaw.Conditional
open Lean
def saleBurden : Rule := ⟨.unlessTrailing,
  "he takes from the purchaser a certificate to the effect that the property is purchased for resale",
  "The burden of proving that a sale of tangible personal property is not a sale at retail is upon the person who makes the sale"⟩

def useBurden : Rule := ⟨.unlessTrailing,
  "he takes from the purchaser a certificate to the effect that the property is purchased for resale",
  "The burden of proving the contrary is upon the person who makes the sale"⟩

def salePermit : Rule := ⟨.onlyIf,
  "taken in good faith from a person who is engaged in the business of selling tangible personal property and who holds the permit provided for in Article 2 (commencing with Section 6066) of this chapter",
  "The certificate relieves the seller from liability for sales tax"⟩

def usePermit : Rule := ⟨.onlyIf,
  "taken in good faith from a person who is engaged in the business of selling tangible personal property and who holds the permit provided for by Article 2 (commencing with Section 6066) of Chapter 2 of this part",
  "The certificate relieves the person selling the property from the duty of collecting the use tax"⟩
end TaxLaw.Conditional
