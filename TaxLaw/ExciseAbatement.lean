import TaxLaw.ElectronicRemit
namespace TaxLaw.ElectronicExcise
open SourceReading Procedure Merchants Lean
structure Untimely where
 imposedUnder : String
 failureCovered : Bool
 facts : Cause
 foundDisaster : Bool
 emergency : Procedure.Emergency
 otherAcceptedReliefCriteria : Bool
 amountCents : Nat
 agencyAllowedCents : Nat
 deriving Repr,ToJson,FromJson
structure Waiver where
 covered : Bool
 normalFinding : Bool
 emergencyRoute : Bool
 waivedCents : Nat
 stillDue : Nat
 deriving Repr,ToJson,DecidableEq
def abatement (interestOnly : Bool) (refs : List String) (q : Untimely) : Waiver :=
 let covered := refs.contains q.imposedUnder && q.failureCovered
 let c := q.facts
 let cause := if interestOnly then q.foundDisaster && c.ordinaryCare && !c.willfulNeglect
                else excused c
 let normal := covered && cause && (c.factsUnderPenaltyOfPerjuryFiled ||
   (!interestOnly && q.otherAcceptedReliefCriteria))
 let emergency := covered && mayExtend q.emergency
 let amt := if normal || emergency then min q.amountCents q.agencyAllowedCents else 0
 ⟨covered,normal,emergency,amt,q.amountCents-amt⟩
theorem specific_refs_only (i : Bool) (refs : List String) (q : Untimely)
 (h : q.imposedUnder ∉ refs) : (abatement i refs q).waivedCents=0 := by
 simp [abatement,h]
theorem waiver_needs_actual_grant (i : Bool) (refs : List String) (q : Untimely)
 (h : q.agencyAllowedCents=0) : (abatement i refs q).waivedCents=0 := by simp [abatement,h]
def maxExtension (tobacco oldOverride alcohol phone cause disaster : Bool)
 (due : Date) (request : Option Date) : Option (Date × Bool) :=
 let cutoff := months due (if disaster then 3 else 1)
 if (disaster || cause) && !(tobacco && oldOverride && !disaster) &&
     ((alcohol && !disaster) || request.any (·.stamp≤cutoff.stamp)) then
      some (cutoff,!phone)
 else none
structure Written extends SpecialAssets.Request where
 boardSoFinds : Bool
 copiesSwornOtherDocuments : Bool
 transaction : Date
 rescissionSent : Option Date
 invalidatingLawEffective : Option Date
 deriving Repr,ToJson,FromJson
def requestRelief (coveredOwnBoard : Bool) (q : Written) :=
 if coveredOwnBoard && q.boardSoFinds && q.copiesSwornOtherDocuments &&
   q.specificRequestWritten && q.allMaterialFacts && q.writtenSpecificReply &&
   q.reasonableDirectCause && q.missedReportingOrPayment &&
   !(q.rescissionSent.toList++q.invalidatingLawEffective.toList).any (·.stamp≤q.transaction.stamp) then
     some (q.lateTax,q.relatedCharges)
 else none
theorem individual_advice_only (q : Written) : requestRelief false q = none := by
 simp [requestRelief]
def penaltyAuthority_30282 : Article "CA:30282" :=
  ⟨onFacts (abatement false ["30171","30190","30221","30264","30281"])⟩
def penaltyAuthority_32255 : Article "CA:32255" :=
  ⟨onFacts (abatement false ["32252","32260","32291","32305"])⟩
def penaltyAuthority_38452 : Article "CA:38452" :=
  ⟨onFacts (abatement false ["38421","38451"])⟩
def penaltyAuthority_40102 : Article "CA:40102" :=
  ⟨onFacts (abatement false ["40067","40081","40096","40101"])⟩
def penaltyAuthority_41096 : Article "CA:41096" :=
  ⟨onFacts (abatement false ["41060","41080","41090","41095"])⟩
def penaltyAuthority_45155 : Article "CA:45155" :=
  ⟨onFacts (abatement false ["45153","45160","45306"])⟩
def penaltyAuthority_46156 : Article "CA:46156" :=
  ⟨onFacts (abatement false ["46154","46154.1","46160","46251","46356"])⟩
def penaltyAuthority_50112_2 : Article "CA:50112.2" :=
  ⟨onFacts (abatement false ["50112","50112.7","50119"])⟩
def penaltyAuthority_55044 : Article "CA:55044" :=
  ⟨onFacts (abatement false ["34013","55042","55050","55086"])⟩
def penaltyAuthority_60209 : Article "CA:60209" :=
  ⟨onFacts (abatement false ["60207","60250","60301","60338","60355"])⟩
def penaltyAuthority_7657 : Article "CA:7657" :=
  ⟨onFacts (abatement false ["7655","7659.5","7659.6","7659.9","7660","7705","7713"])⟩
def penaltyAuthority_8877 : Article "CA:8877" :=
  ⟨onFacts (abatement false ["8760","8801","8854","8876"])⟩
def penaltyAuthority_43157 : Article "CA:43157" :=
  ⟨onFacts (abatement false ["43155","43155.01","43170","43306"])⟩
def disasterAuthority_30283 : Article "CA:30283" :=
  ⟨onFacts (abatement true ["30171","30185","30190","30223","30281"])⟩
def disasterAuthority_32256 : Article "CA:32256" :=
  ⟨onFacts (abatement true ["32252","32253","32260","32291"])⟩
def disasterAuthority_38453 : Article "CA:38453" :=
  ⟨onFacts (abatement true ["38405","38423","38451"])⟩
def disasterAuthority_40103 : Article "CA:40103" :=
  ⟨onFacts (abatement true ["40065","40067","40083","40101"])⟩
def disasterAuthority_41097 : Article "CA:41097" :=
  ⟨onFacts (abatement true ["41054","41060","41082","41095"])⟩
def disasterAuthority_45156 : Article "CA:45156" :=
  ⟨onFacts (abatement true ["45152","45153","45160","45201"])⟩
def disasterAuthority_46157 : Article "CA:46157" :=
  ⟨onFacts (abatement true ["46153","46154","46160","46253"])⟩
def disasterAuthority_50112_3 : Article "CA:50112.3" :=
  ⟨onFacts (abatement true ["50111","50112","50112.7"])⟩
def disasterAuthority_55046_5 : Article "CA:55046.5" :=
  ⟨onFacts (abatement true ["55041","55042","55050","55061"])⟩
def disasterAuthority_60211 : Article "CA:60211" :=
  ⟨onFacts (abatement true ["60207","60208","60250","60302","60339"])⟩
def disasterAuthority_7658 : Article "CA:7658" :=
  ⟨onFacts (abatement true ["7655","7656","7659.9","7661","7706"])⟩
def disasterAuthority_8878 : Article "CA:8878" :=
  ⟨onFacts (abatement true ["8754","8760","8803","8876"])⟩
def disasterAuthority_43158 : Article "CA:43158" :=
  ⟨onFacts (abatement true ["43154","43155","43155.01","43170","43201","43201.01"])⟩
def advised_11408 : Article "CA:11408" :=
  ⟨onFacts (fun q : Bool × Written =>
    let (ownTransaction,facts) := q
    requestRelief ownTransaction facts)⟩
def advised_30284 : Article "CA:30284" :=
  ⟨advised_11408.rule⟩
def advised_32257 : Article "CA:32257" :=
  ⟨advised_11408.rule⟩
def advised_38454 : Article "CA:38454" :=
  ⟨advised_11408.rule⟩
def advised_40104 : Article "CA:40104" :=
  ⟨advised_11408.rule⟩
def advised_41098 : Article "CA:41098" :=
  ⟨advised_11408.rule⟩
def advised_43159 : Article "CA:43159" :=
  ⟨advised_11408.rule⟩
def advised_45157 : Article "CA:45157" :=
  ⟨advised_11408.rule⟩
def advised_46158 : Article "CA:46158" :=
  ⟨advised_11408.rule⟩
def advised_50112_5 : Article "CA:50112.5" :=
  ⟨advised_11408.rule⟩
def advised_55045 : Article "CA:55045" :=
  ⟨advised_11408.rule⟩
def advised_60210 : Article "CA:60210" :=
  ⟨advised_11408.rule⟩
def advised_7657_1 : Article "CA:7657.1" :=
  ⟨advised_11408.rule⟩
def advised_8879 : Article "CA:8879" :=
  ⟨advised_11408.rule⟩
def extended_32253 : Article "CA:32253" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Date × Option Date =>
    let (overridden30172,cause,disaster,due,request) := q
    maxExtension false overridden30172 true false cause disaster due request)⟩
def extended_40065 : Article "CA:40065" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Date × Option Date =>
    let (overridden30172,cause,disaster,due,request) := q
    maxExtension false overridden30172 false false cause disaster due request)⟩
def extended_43154 : Article "CA:43154" :=
  ⟨extended_40065.rule⟩
def extended_45152 : Article "CA:45152" :=
  ⟨extended_40065.rule⟩
def extended_46153 : Article "CA:46153" :=
  ⟨extended_40065.rule⟩
def extended_50111 : Article "CA:50111" :=
  ⟨extended_40065.rule⟩
def extended_55041 : Article "CA:55041" :=
  ⟨extended_40065.rule⟩
def extended_60208 : Article "CA:60208" :=
  ⟨extended_40065.rule⟩
def extended_7656 : Article "CA:7656" :=
  ⟨extended_40065.rule⟩
def extended_8754 : Article "CA:8754" :=
  ⟨extended_40065.rule⟩
def extended_38405 : Article "CA:38405" :=
  ⟨extended_40065.rule⟩
def extended_41054 : Article "CA:41054" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Date × Option Date =>
    let (overridden30172,cause,disaster,due,request) := q
    maxExtension false overridden30172 false true cause disaster due request)⟩
def extended_30185 : Article "CA:30185" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Date × Option Date =>
    let (overridden30172,cause,disaster,due,request) := q
    maxExtension true overridden30172 false false cause disaster due request)⟩
end TaxLaw.ElectronicExcise
