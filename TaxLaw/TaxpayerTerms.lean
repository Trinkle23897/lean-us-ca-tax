import TaxLaw.PublisherCompany
import TaxLaw.PassiveReturn
import TaxLaw.Empowerment
namespace TaxLaw.Conditional
open Lean
def realtyJoint : Rule := ⟨.exactlyIf,
  "either spouse separately satisfies such requirements",
  "In the case of a joint return, the requirements of the preceding sentence are satisfied"⟩

def realtyClosely : Rule := ⟨.ifTrailing,
  "more than 50 percent of the gross receipts of such corporation for such taxable year are derived from real property trades or businesses in which the corporation materially participates",
  "In the case of a closely held C corporation, the requirements of subparagraph (B) shall be treated as met for any taxable year"⟩

def realtyEmployer : Rule := ⟨.ifTrailing,
  "such employee is a 5-percent owner (as defined in section 416(i)(1)(B)) in the employer",
  "The preceding sentence shall not apply"⟩

def personalService : Rule := ⟨.unlessTrailing,
  "more than 10 percent of the stock (by value) in such corporation is held by employee-owners (within the meaning of section 269A(b)(2), as modified by the preceding sentence)",
  "A corporation shall not be treated as a personal service corporation"⟩

def zoneHalf : Rule := ⟨.exactlyIf,
  "at least 50 percent of the rental of such property is by enterprise zone businesses or by residents of an empowerment zone",
  "The rental to others of tangible personal property shall be treated as a qualified business"⟩
end TaxLaw.Conditional
