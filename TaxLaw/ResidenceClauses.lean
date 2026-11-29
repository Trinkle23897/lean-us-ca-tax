import TaxLaw.SaleExclusion
import TaxLaw.GuardApplication
import TaxLaw.FireAssessment
import TaxLaw.ConversionRules
import TaxLaw.IntegrationChecks
namespace TaxLaw.Rebuilding
open Lean
open Conditional
def tacking1033 : Rule := ⟨.ifLeading,
  "the basis of the property sold or exchanged is determined (in whole or in part) under section 1033(b) (relating to basis of property acquired through involuntary conversion)",
  "then the holding and use by the taxpayer of the converted property shall be treated as holding and use by the taxpayer of the property sold or exchanged"⟩

def oneSuspension : Rule := ⟨.ifTrailing,
  "such an election is in effect with respect to any other property",
  "An election under subparagraph (A) with respect to any property may not be made"⟩

def prior1031 : Rule := ⟨.ifLeading,
  "a taxpayer acquires property in an exchange with respect to which gain is not recognized (in whole or in part) to the taxpayer under subsection (a) or (b) of section 1031",
  "subsection (a) shall not apply to the sale or exchange of such property by such taxpayer (or by any person whose basis in such property is determined, in whole or in part, by reference to the basis in the hands of such taxpayer) during the 5-year period beginning with the date of such acquisition"⟩

def expatriate : Rule := ⟨.ifTrailing,
  "the treatment provided by section 877(a)(1) applies to such individual",
  "This section shall not apply to any sale or exchange by an individual"⟩

def insideStock : Rule := ⟨.ifLeading,
  "the basis of stock in a corporation is decreased under paragraph (2)",
  "an amount equal to such decrease shall also be applied to reduce the basis of property held by the corporation at the time the taxpayer acquired control (as defined in subsection (a)(2)(E)) of such corporation"⟩

def insideAllocation : Rule := ⟨.ifLeading,
  "more than 1 property is described in a clause of subparagraph (C)",
  "the reduction under this paragraph shall be allocated among such property in proportion to the adjusted bases of such property (as so determined)"⟩

def livestockExtra : Rule := ⟨.ifTrailing,
  "the weather-related conditions which resulted in such application continue for more than 3 years",
  "The Secretary may extend on a regional basis the period for replacement under this section (after the application of subparagraph (A)) for such additional time as the Secretary determines appropriate"⟩

def businessType : Rule := ⟨.ifLeading,
  "a taxpayer’s property held for productive use in a trade or business or for investment is located in a disaster area and is compulsorily or involuntarily converted as a result of a federally declared disaster",
  "tangible property of a type held for productive use in a trade or business shall be treated for purposes of subsection (a) as property similar or related in service or use to the property so converted"⟩

def relations : Rule := ⟨.ifTrailing,
  "the person bears a relationship to the other person described in section 267(b) or 707(b)(1)",
  "For purposes of this subsection, a person is related to another person"⟩
end TaxLaw.Rebuilding
