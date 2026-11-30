import TaxLaw.ResidenceExceptions
import TaxLaw.RealizedHomeValue
import TaxLaw.AssistanceAcrossEmployers

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

structure PriorDwellingPeriod where
  source : Rebuilding.SourcePeriod
  held : Nat
  used : Nat
  deriving Repr, ToJson, FromJson

-- Tacking and duty are inquiries about constructing the ownership/use
-- history. Supply the resulting nonoverlapping test periods in sale.
structure DwellingGain where
  sale : RealLaw.Sale
  previous : Option PriorDwellingPeriod := none
  service : Option Rebuilding.Assignment := none
  dutyMonths : Nat := 0
  involuntary : Bool := false
  remainder : Bool := false
  electRemainder : Bool := false
  related267or707 : Bool := false
  otherInterestAfterRemainder : Bool := false
  jointBar18521 : Bool := false
  electedOldLaw312 : Option Bool := none
  incomeBeforeSale : Option Personal.Input := none
  deriving Repr, ToJson, FromJson

def allowsRemainder (x : DwellingGain) :=
  !x.otherInterestAfterRemainder && (!x.remainder || (x.electRemainder && !x.related267or707))

def homeAward (ca : Bool) (q : DwellingGain) : Option Nat :=
  if q.electedOldLaw312 == some true then none
  else do
    let r ← RealLaw.exclusion ca q.sale
    return if allowsRemainder q then r.excluded else 0

-- The standard return path handles an ordinary whole-property sale.
def returnWithDwelling (q : DwellingGain) : Option (Int × Int) := do
  let income ← q.incomeBeforeSale
  guard (income.base.household.filing == q.sale.filing && !q.jointBar18521 &&
    !q.remainder && !q.otherInterestAfterRemainder && !q.involuntary && q.electedOldLaw312 != some true)
  let (_,input) ← (Home.includeSale income q.sale.residence).toOption
  let result ← (Personal.calculate input).toOption
  return (result.federal.line.netTax,result.california.netTax)

def reportedDwelling (q : DwellingGain) : EstimateLine :=
  let totals := returnWithDwelling q
  let line := totals.getD (0,0)
  taxLine totals.isSome "Annual federal and California net taxes, respectively" ++
    [clause totals.isSome False (.signedDollars line.1),
     clause totals.isSome False (.signedDollars line.2)] ++
    missingEstimate (totals.isNone && q.incomeBeforeSale.isSome)
      "Check household return or special transaction separately"

theorem remainder_and_related_interests (ca : Bool) (x : DwellingGain) (n : Nat)
    (used : homeAward ca x = some n) (pos : n > 0) :
    ¬x.otherInterestAfterRemainder ∧ (x.remainder → x.electRemainder ∧ ¬x.related267or707) := by
  unfold homeAward at used
  split at used
  · contradiction
  cases h : RealLaw.exclusion ca x.sale <;> simp [h] at used
  have v : allowsRemainder x = true := by split at used <;> grind
  simp [allowsRemainder] at v
  grind

def saleThresholds (q : DwellingGain) : List EstimateLine :=
  let p := q.sale.residence
  let a := p.head
  let b := p.spouse.getD p.head
  let n := homeAward false q
  let ready := n.isSome
  let ok := ready && !Home.disallow p && allowsRemainder q
  let r := Home.compute p false
  let dollars := fun (test : Bool) => baseLine (ok && test)
  let months := fun (test : Bool) => numbers (ok && test)
  let own := p.ownedInWindow
  let joint := p.spouse.isSome
  let useBoth := joint && Home.residence a ≥ 24 && Home.residence b ≥ 24
  let twoYears := joint && a.sincePreviousExclusion ≥ 24 && b.sincePreviousExclusion ≥ 24
  let both := useBoth && twoYears && own≥24
  let prior := a.sincePreviousExclusion<24 || (joint && b.sincePreviousExclusion<24)
  let d := p.periods
  let total := Home.nonqualified d
  let full := Home.full false own
  let partialYear := fun (t : Home.Occupant) => !full t && t.reason != .none
  let partialExclusion := partialYear a || (joint && partialYear b)
  let part := fun (v : Home.Occupant → Nat) =>
    months (partialYear a) (v a) ++ months (joint && partialYear b) (v b)
  -- (a), (b)(1)–(5)
  [baseLine ready (n.getD 0) ++ missingEstimate (!ready) "Check dates, basis, period partition and special-sale scope" ++
       reportedDwelling q,
   dollars true 250000,dollars joint r.limit,dollars both 500000,
   months (joint && own≥24) own,taxLine (ok && useBoth) "Both meet use period",
   taxLine (ok && twoYears) "Neither used a recent exclusion",dollars (joint && !both) r.limit,
   taxUnless (ok && prior) partialExclusion "Apply exclusion frequency limit to affected spouse",
   dollars (Home.survivor p) r.limit,
   dollars true r.nonqualifyingGain,[clause ok False (.rate total d.total)],
   months true total,months true d.total,taxLine ok "Nonqualifying periods within ownership",
   months true d.nonprincipalAfter2008,months true (d.nonprincipalAfter2008-total),
   months true d.afterLastUseWithinWindow,months true d.qualifiedDuty,months true d.temporaryForCause,
   taxLine ok "Apply depreciation rule first",dollars true r.depreciationGain,
   dollars true (r.gain-r.depreciationGain),
   -- (c), (d)(1)
   dollars partialExclusion r.limit,
   part (Home.numerator false own),
   part (fun h => min own (min (Home.residence h) h.sincePreviousExclusion)),
   part (fun h => min own (Home.residence h)),part (·.sincePreviousExclusion),months partialExclusion 24,
   taxLine (ok && partialExclusion) "Reduced limit for qualifying change",
   taxLine (ok && (!full a || (joint && !full b))) "Full exclusion tests failed",
   taxLine (ok && (own<24 || Home.residence a<24 || (joint && Home.residence b<24))) "Ownership or use insufficient",
   taxLine (ok && prior) "Exclusion within prior two years",
   taxLine (ok && partialExclusion) "Employment, health or unforeseen circumstance",
   dollars (joint && own≥24 && (Home.residence a≥24 || Home.residence b≥24)) r.limit]

def tenureCases (x : DwellingGain) : List EstimateLine :=
  let s := x.sale.residence
  let p := x.previous
  let typ := p.map (·.source)
  let times := (p.map fun z => Rebuilding.creditPeriods z.source z.held z.used).getD (0,0)
  let periods := fun (k : Rebuilding.SourcePeriod) => numbers (typ == some k) times.1 ++ numbers (typ == some k) times.2
  let separation := match typ with | some (.grantedToSpouseFormerOrCurrent d true) => some d | _ => none
  let part := fun k => numbers (separation == some k) times.2
  let n := homeAward false x
  let occupied := s.head :: s.spouse.toList
  let ill := occupied.any (·.incapableOfSelfCare)
  let cared := fun (z : Home.Occupant) => z.incapableOfSelfCare && z.usedWhileOwned ≥ 12
  let coop := typ == some .cooperativeTenant216
  -- (d)(2)–(8)
  [periods .widowWhileUnmarried,taxLine p.isSome "Check transferred or spouse-use periods",
   periods .gift1041,numbers separation.isSome times.2,
   taxLine (separation.isSome && separation != some .other) "Qualifying divorce or separation instrument",
   part .qualifyingDecreeOrIncidentWriting,part .writtenSeparation,part .otherDecreeSpousalSupport,
   taxLine coop "Cooperative housing interest",numbers coop times.1,numbers coop times.2,
   taxLine x.involuntary "Treat involuntary conversion as sale",
   baseLine (x.involuntary && n.isSome) (s.grossProceeds-s.sellingExpenses-n.getD 0),periods (.converted true),
   baseLine n.isSome (Home.compute s false).depreciationGain,
   taxLine (occupied.any cared) "Licensed care facility use exception",taxLine ill "Incapable of self-care",
   taxLine (occupied.any cared) "At least twelve months owned and used",
   numbers (cared s.head) (Home.residence s.head) ++
     numbers (s.spouse.any cared) ((s.spouse.map Home.residence).getD 0),
   taxLine (x.remainder || x.otherInterestAfterRemainder) "Separate interests",
   taxUnless (x.electRemainder && x.remainder) (!allowsRemainder x) "Allow remainder and bar other separate interests",
   taxLine (x.remainder && x.related267or707) "Related purchaser bars remainder election"]

def serviceYears (x : DwellingGain) : List EstimateLine :=
  let order := x.service
  let k := order.map (·.agencyOrService)
  let call := order.map (fun a => Rebuilding.orders a x.dutyMonths)
  let eligible := call.any DwellingSale.eligible
  let official := call.any Rebuilding.official
  let months := (call.map DwellingSale.months).getD 60
  let classOf := fun d => taxLine (eligible && call.any (fun v => v.serviceByIndividualOrSpouse == d))
      "Eligible duty category"
  let intel := fun (a : Bool) => taxLine (a && order.any (·.employee2105)) "Listed agency employee"
  let name := fun a => intel (k == some a)
  let corps := k == some .peaceEmployee || k == some .peaceVolunteerOrLeader
  let s := x.sale.residence
  let tack := x.previous.filter (fun p => p.source == .rollover1034EffectiveBeforeRepeal)
  -- (d)(9)–(12), (e)–(g)
  [numbers (eligible && official) months,classOf .uniformed,classOf .foreignService,classOf .intelligence,
   numbers (eligible && official) (months-60),taxLine official "Official extended duty",
   taxLine (call.any DwellingSale.extended) "Station distance or required government quarters",
   taxLine (k == some .uniformed10_101) "Uniformed services",
   taxLine (k == some .foreign103_1to5) "Foreign Service",classOf .intelligence,
   name .odni,name .cia,name .nsa,name .dia,name .nga,name .nro,name .defenseIntelligenceByReconnaissance,
   intel (k.any fun a => [.armyIntel,.navyIntel,.airForceIntel,.marineIntel,.fbiIntel,
      .treasuryIntel,.energyIntel,.coastGuardIntel].contains a),
   name .stateINR,name .homelandForeignIntelAnalysis,
   taxLine (order.any fun a => a.orderIndefinite || a.orderedDays>90) "Extended duty",
   taxLine (order.any (·.anotherPropertyAlreadyUnderElection)) "Cannot suspend two properties simultaneously",
   taxLine (order.any (·.revoked)) "Election revoked",
   taxLine (s.acquiredIn1031 && s.sold.stamp < (ISO.afterMonths s.acquired 60).stamp) "Bar like-kind property for five years",
   taxLine true "Former paragraph (11) repealed",
   numbers (eligible && corps) months,classOf .peaceCorpsEmployee,classOf .peaceCorpsVolunteer,
   numbers (eligible && corps) (months-60),
   taxLine s.expatriate877 "Section 877 disqualification", taxLine s.optedOut "Election out",
   numbers tack.isSome ((tack.map (·.held)).getD 0) ++ numbers tack.isSome ((tack.map (·.used)).getD 0)]

def stateHomeLines (q : DwellingGain) : List EstimateLine :=
  let s := q.sale.residence
  let n := homeAward true q
  let value := baseLine n.isSome (n.getD 0)
  let serv := q.service.any (fun a => a.suspensionOnThisHouse || a.revoked)
  [value ++ missingEstimate n.isNone "Check periods, dates, filing and elections" ++ reportedDwelling q,
   numbers n.isSome (Home.requiredMonths true s.head) ++
     numbers (n.isSome && s.spouse.isSome) ((s.spouse.map (Home.requiredMonths true)).getD 0),
   baseLine (n.isSome && q.jointBar18521 && q.sale.filing == .mfj) (Home.limit true s),
   baseLine (s.optedOut && n.isSome) (Home.compute s true).gain,
   taxLine (!s.optedOut) "No separate state election under 121(f)",
   taxLine (q.electedOldLaw312 == some true) "Follow federal section 312(d) election",
   taxLine (q.electedOldLaw312 == some false) "Apply 1997 amendments including Chapter 610",
   taxLine serv "Federal suspension election or revocation binds",
   taxLine (!serv) "Cannot independently suspend period",
   taxLine true "No paragraph 121(d)(11)",
   taxLine (s.sold.year≥2010) "Apply revised duty categories",
   taxLine (s.sold.year≥2010) "Apply surviving spouse changes"]

def householdPeaceCorps (months : Nat) : DwellingGain :=
  let p := Cases.principalDwelling
  {sale := ⟨.single,{p with head := {p.head with peaceCorpsInFiveYears := months}}⟩}

theorem peace_time_only_changes_state :
    homeAward false (householdPeaceCorps 6) = some 0 ∧
    homeAward true (householdPeaceCorps 5) = some 0 ∧
    homeAward true (householdPeaceCorps 6) = some 250000 ∧
    homeAward true {(householdPeaceCorps 6) with remainder := true, electRemainder := true,
                                                 related267or707 := true} = some 0 := by decide +kernel

def peaceReturn (months : Nat) := {(householdPeaceCorps months) with incomeBeforeSale := some Cases.baseline}

set_option maxRecDepth 100000 in
theorem peace_service_return :
    returnWithDwelling (peaceReturn 5) = some (66055,33336) ∧
    returnWithDwelling (peaceReturn 6) = some (66055,9858) := by decide +kernel

def principalHomeLaw (f : DwellingGain) :=
  saleThresholds f ++ tenureCases f ++ serviceYears f

end TaxLaw.IncomeDeductionsLaw
