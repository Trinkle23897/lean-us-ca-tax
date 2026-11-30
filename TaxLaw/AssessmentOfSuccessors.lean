import TaxLaw.SecondaryIncomeLiability
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw

def secondaryAssessmentRows (src : String) (q : SecondaryObligation) : Plan Effect :=
  let today := q.taxpayer.facts.asOf
  let current := today.valid && q.arose.valid && q.arose.stamp ≤ today.stamp
  let transferred := current && propertyRecipient q
  let fiduciary := current && estateFiduciary q
  let special := transferred || fiduciary
  let ordinary := current && otherSecondary q
  let remaining := outstandingSecondary q
  let state := secondaryPeriod q
  let finalDay := fullSecondaryEnd q
  let initial := transferred && q.succession == .direct
  let next := transferred && !initial
  let suspension := !(derivativeStops q today).isEmpty
  let covered (p : Bool) (rule : String) :=
    [clause p False (Effect.instruction rule),clause p False (limitEffect finalDay),
     clause (p && finalDay.any (periodStillOpen today)) False (.cents remaining)]
  if src == "19071" then
    ⟨src,[covered ordinary "Assess the other liable person in the deficiency manner within the taxpayer's assessment period." ++
      directRow (ordinary && suspension)
        "After the §19033 mailing, suspend the secondary period during the taxpayer's §§19041, 19045 or 19048 remedies."]⟩
  else if src == "19072" then
    ⟨src,[[clause (ordinary || special) False (.instruction "Apply collection provisions to the secondary obligor with the same extent and force as to the taxpayer."),
           clause (ordinary || special) False (.cents remaining)]]⟩
  else if src == "19073" then
    ⟨src,[covered special "Subject to §§19073–19074 use the deficiency assessment, collection and payment rules, including delinquency after demand, court collection and restrictions on refund claims or suits.",
          directRow transferred "Include property transferee liability at law or in equity, interest and statutory additions.",
          directRow fiduciary "Include the Part 10 fiduciary's duty to pay tax from the taxpayer's estate.",
          [clause (special && q.returnTaxCents > 0) False (.instruction "Tax shown on a return is within the liability."),
           clause (special && q.deficiencyCents > 0) False (.instruction "Deficiency is within the liability.")]]⟩
  else
    ⟨src,[covered special "Use the period for this transferee or fiduciary.",
          directRow initial "Initial property transferee has one year after the taxpayer's limitation period.",
          [clause next False (.instruction "Allow one year after the predecessor's period, ordinarily limited to three years after the taxpayer's period."),
           clause (next && state.any (·.executionRule)) False (.instruction "Timely judicial collection against the taxpayer or last predecessor replaces the ordinary limit with one year after return of execution.")],
          directRow fiduciary "Use the later of one year after liability arose and expiration of the underlying collection period.",
          [clause (special && (state.bind (·.agreement)).isSome) False (.instruction "Use the timely mutual written extension and any timely written renewals."),
           clause (special && (state.bind (·.agreement)).isSome) False (.deadline ((state.bind (·.agreement)).getD today))],
          directRow (transferred && suspension) "Suspend the transferee's assessment period while the taxpayer exercises an administrative remedy under §19041, §19045 or §19048."]⟩
end TaxLaw.StateProcedureLaw
