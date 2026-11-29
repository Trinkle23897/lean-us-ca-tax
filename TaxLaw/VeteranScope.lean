import TaxLaw.InjuredOwner
namespace TaxLaw.Subclauses
open Lean
def veteranPlace (i : Nat) := Place.mk "CA:205.5@RTC205.5.20255493" "4f91c92e9c27cb6d04cea405eaf4a9580a51699747c46ba311ecc1a520b40565" i [toString i]
def armed1 : Heading :=
  ⟨veteranPlace 1,4,"(b) (1) ",⟨.forPurposes,.sectionLaw,none⟩,.prose,"“veteran” means either of the following:"⟩
def armed4 : Heading :=
  ⟨veteranPlace 4,5,"(2) ",⟨.forPurposes,.sectionLaw,none⟩,.prose,"property is deemed to be the principal place of residence of a veteran, disabled as described in subdivision (a), if either of the following applies:"⟩
def armed17 : Heading :=
  ⟨veteranPlace 17,23,"(d) ",⟨.asUsed,.sectionLaw,none⟩,.prose,"“property that is owned by a veteran” or “property that is owned by the veteran’s unmarried surviving spouse” includes all of the following:"⟩
def armed23 : Heading :=
  ⟨veteranPlace 23,24,"(e) ",⟨.forPurposes,.sectionLaw,none⟩,.prose,"being blind in both eyes means having a visual acuity of 5/200 or less, or concentric contraction of the visual field to 5 degrees or less; losing the use of a limb means that the limb has been amputated or its use has been lost by reason of ankylosis, progressive muscular dystrophies, or paralysis; and being totally disabled means that the United States Department of Veterans Affairs or the military service from which the veteran was discharged has rated the disability at 100 percent or has rated the disability compensation at 100 percent by reason of being unable to secure or follow a substantially gainful occupation."⟩

def armedCatalog := [armed1,armed4,armed17,armed23]
def vetReference (destination : Place) : IndexedUse :=
  ⟨armedCatalog,⟨⟨veteranPlace 2,destination,[⟨armed1,destination,true⟩]⟩,none⟩⟩
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000
theorem service_reference :
    (scopeUse (vetReference (veteranPlace 0))).allStepsConfirmed ∧
    ¬(scopeUse (vetReference place0)).allStepsConfirmed := by decide +kernel
-- Even with the correct scope the service, valuation and use
-- requirements of the recipient clause must be proved.
theorem scope_and_rating (p : InjuredOwner) (s : Service) (z : Injury)
    (condition : Relief.meets (armedClaim s z) = some true) :
    (scopeUse (vetReference (veteranPlace 0))).allStepsConfirmed ∧
    Relief.disabled (injuryRating z) ∧
    (issuedRoll {p with service:=s,injury:=z} true).exemptCents =
       min (if p.annuallyClaimedLowIncome ∧ priorIncome p.household2024 ≤ 7871800
        then 26295000 else 17529800) (California.Property.assessedCents p.base p.marketValue) := by
  refine ⟨service_reference.1,?_,no_added_homeowner _⟩
  simp [Relief.meets,armedClaim] at condition
  grind
end TaxLaw.Subclauses
