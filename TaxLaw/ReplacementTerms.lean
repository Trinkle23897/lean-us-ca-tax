import TaxLaw.SaleDispositions
import TaxLaw.Reconstruction
namespace TaxLaw.Conditional
open Lean
def sameFire : Rule := ⟨.ifLeading,
  "the owner or owners of substantially damaged or destroyed property receive property tax relief under this section",
  "that property shall not be eligible for property tax relief under subdivision (c) of Section 70 in the event of its reconstruction"⟩

def transfer120 : Rule := ⟨.ifLeading,
  "the full cash value of the comparable replacement property does not exceed 120 percent of the full cash value of the property substantially damaged or destroyed",
  "then the adjusted base year value of the property substantially damaged or destroyed shall be transferred to the comparable replacement property as its replacement base year value"⟩

def exceeds120 : Rule := ⟨.ifLeading,
  "the full cash value of the replacement property exceeds 120 percent of the full cash value of the property substantially damaged or destroyed",
  "then the amount of the full cash value over 120 percent of the full cash value of the property substantially damaged or destroyed shall be added to the adjusted base year value of the property substantially damaged or destroyed"⟩

def lessThanPrior : Rule := ⟨.ifLeading,
  "the full cash value of the comparable replacement property is less than the adjusted base year value of the property substantially damaged or destroyed",
  "then that lower value shall become the replacement property’s base year value"⟩

def lostHalf : Rule := ⟨.ifTrailing,
  "either the land or the improvements sustain physical damage amounting to more than 50 percent of either the land’s or the improvement’s full cash value immediately prior to the disaster",
  "Property is substantially damaged or destroyed"⟩

def equalUse : Rule := ⟨.ifTrailing,
  "it is similar in size, utility, and function to the property which it replaces",
  "Replacement property is comparable to the property substantially damaged or destroyed"⟩

def zoned : Rule := ⟨.ifTrailing,
  "the replacement property is subject to similar governmental restrictions, such as zoning",
  "Property is similar in function"⟩

def deadlineExtension : Rule := ⟨.ifTrailing,
  "the last day to transfer the base year value of the qualified property was on or after March 4, 2020, but on or before the COVID-19 emergency termination date or March 4, 2022, whichever is sooner",
  "Notwithstanding any other law, the time period specified in subdivision (a) to transfer the base year value of qualified property to comparable property, that is within the same county and that is acquired or newly constructed as a replacement for the qualified property, is extended by two years"⟩

def damageExtension : Rule := ⟨.ifTrailing,
  "the qualified property was substantially damaged or destroyed on or after March 4, 2020, but on or before the COVID-19 emergency termination date or March 4, 2022, whichever is sooner",
  "Notwithstanding any other law, the time period specified in subdivision (a) to transfer the base year value of qualified property to comparable property, that is within the same county and that is acquired or newly constructed as a replacement for the qualified property, is extended by two years"⟩

def campExtension : Rule := ⟨.ifTrailing,
  "the qualified property was substantially damaged or destroyed on or after November 1, 2018, but on or before November 20, 2018",
  "Notwithstanding any law, the time period specified in subdivision (a) to transfer the base year value of qualified property that is substantially damaged or destroyed by a disaster, as declared by the Governor, to comparable property, that is within the same county and that is acquired or newly constructed as a replacement for the property, is extended by three years"⟩
end TaxLaw.Conditional
