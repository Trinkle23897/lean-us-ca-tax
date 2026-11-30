import TaxLaw.StateProcedureJudicialParcelRefundsRules
namespace TaxLaw.StateProcedureJudicialParcelRefundsLaw
open Lean
open TaxLaw.StateProcedureLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def judicialParcelRefundsCode : JudicialParcelRefundsQuestion → Code
  | .ca5141 .. => .ca5141
  | .ca5142 .. => .ca5142
  | .ca5145 .. => .ca5145
  | .ca5145x5 .. => .ca5145x5
  | .ca5146 .. => .ca5146
  | .ca5147 .. => .ca5147
  | .ca5148 .. => .ca5148
  | .ca5151 .. => .ca5151
  | .ca5161 .. => .ca5161

theorem judicialParcelRefunds_every_paragraph (x : JudicialParcelRefundsQuestion) :
    coveredRows (judicialParcelRefundsPlan x) (judicialParcelRefundsCode x).words ∧
    consequence ⟨judicialParcelRefundsCode x,some true,.judicialParcelRefunds x⟩ = .effect (.judicialParcelRefunds (decidePlan (judicialParcelRefundsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def animalsAndAirframesCode : AnimalsAndAirframesQuestion → Code
  | .ca5303 .. => .ca5303
  | .ca5367 .. => .ca5367
  | .ca5720x6 .. => .ca5720x6
  | .ca5722 .. => .ca5722
  | .ca5765 .. => .ca5765
  | .ca5790 .. => .ca5790
  | .ca5096x3 .. => .ca5096x3

theorem animalsAndAirframes_every_paragraph (x : AnimalsAndAirframesQuestion) :
    coveredRows (animalsAndAirframesPlan x) (animalsAndAirframesCode x).words ∧
    consequence ⟨animalsAndAirframesCode x,some true,.animalsAndAirframes x⟩ = .effect (.animalsAndAirframes (decidePlan (animalsAndAirframesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def countyBillChannelsCode : CountyBillChannelsQuestion → Code
  | .ca2503x2 .. => .ca2503x2
  | .ca2509 .. => .ca2509
  | .ca2510 .. => .ca2510
  | .ca2505 .. => .ca2505
  | .ca2511x1 .. => .ca2511x1
  | .ca2512 .. => .ca2512
  | .ca2513 .. => .ca2513
  | .ca2514 .. => .ca2514
  | .ca2515 .. => .ca2515

theorem countyBillChannels_every_paragraph (x : CountyBillChannelsQuestion) :
    coveredRows (countyBillChannelsPlan x) (countyBillChannelsCode x).words ∧
    consequence ⟨countyBillChannelsCode x,some true,.countyBillChannels x⟩ = .effect (.countyBillChannels (decidePlan (countyBillChannelsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def countyBillPreparationCode : CountyBillPreparationQuestion → Code
  | .ca2601 .. => .ca2601
  | .ca2609 .. => .ca2609
  | .ca2611 .. => .ca2611
  | .ca2611x2 .. => .ca2611x2
  | .ca2611x6 .. => .ca2611x6
  | .ca2612x5 .. => .ca2612x5
  | .ca2615 .. => .ca2615
  | .ca2615x6 .. => .ca2615x6
  | .ca2910x5 .. => .ca2910x5
  | .ca2913 .. => .ca2913
  | .ca2611x5 .. => .ca2611x5
  | .ca2611x7 .. => .ca2611x7
  | .ca2616 .. => .ca2616
  | .ca2623 .. => .ca2623
  | .ca2626 .. => .ca2626
  | .ca2627 .. => .ca2627

theorem countyBillPreparation_every_paragraph (x : CountyBillPreparationQuestion) :
    coveredRows (countyBillPreparationPlan x) (countyBillPreparationCode x).words ∧
    consequence ⟨countyBillPreparationCode x,some true,.countyBillPreparation x⟩ = .effect (.countyBillPreparation (decidePlan (countyBillPreparationPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def unsecuredBillEnforcementCode : UnsecuredBillEnforcementQuestion → Code
  | .ca2910x1 .. => .ca2910x1
  | .ca2922 .. => .ca2922
  | .ca2922x5 .. => .ca2922x5
  | .ca2951 .. => .ca2951
  | .ca2953 .. => .ca2953
  | .ca2954 .. => .ca2954
  | .ca2958 .. => .ca2958
  | .ca3006 .. => .ca3006
  | .ca3101 .. => .ca3101
  | .ca3107 .. => .ca3107
  | .ca3205 .. => .ca3205

theorem unsecuredBillEnforcement_every_paragraph (x : UnsecuredBillEnforcementQuestion) :
    coveredRows (unsecuredBillEnforcementPlan x) (unsecuredBillEnforcementCode x).words ∧
    consequence ⟨unsecuredBillEnforcementCode x,some true,.unsecuredBillEnforcement x⟩ = .effect (.unsecuredBillEnforcement (decidePlan (unsecuredBillEnforcementPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def cumulativeParcelRollsCode : CumulativeParcelRollsQuestion → Code
  | .ca2152 .. => .ca2152
  | .ca2188x2 .. => .ca2188x2
  | .ca2188x4 .. => .ca2188x4
  | .ca2188x5 .. => .ca2188x5
  | .ca2188x6 .. => .ca2188x6
  | .ca2188x7 .. => .ca2188x7
  | .ca2188x8 .. => .ca2188x8
  | .ca2188x9 .. => .ca2188x9
  | .ca2188x10 .. => .ca2188x10

theorem cumulativeParcelRolls_every_paragraph (x : CumulativeParcelRollsQuestion) :
    coveredRows (cumulativeParcelRollsPlan x) (cumulativeParcelRollsCode x).words ∧
    consequence ⟨cumulativeParcelRollsCode x,some true,.cumulativeParcelRolls x⟩ = .effect (.cumulativeParcelRolls (decidePlan (cumulativeParcelRollsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def relatedLandLiensCode : RelatedLandLiensQuestion → Code
  | .ca2189 .. => .ca2189
  | .ca2189x3 .. => .ca2189x3
  | .ca2189x7 .. => .ca2189x7
  | .ca2189x5 .. => .ca2189x5
  | .ca2189x6 .. => .ca2189x6
  | .ca2190 .. => .ca2190
  | .ca2191x3 .. => .ca2191x3
  | .ca2191x4 .. => .ca2191x4
  | .ca2194 .. => .ca2194
  | .ca2196 .. => .ca2196
  | .ca2191x6 .. => .ca2191x6

theorem relatedLandLiens_every_paragraph (x : RelatedLandLiensQuestion) :
    coveredRows (relatedLandLiensPlan x) (relatedLandLiensCode x).words ∧
    consequence ⟨relatedLandLiensCode x,some true,.relatedLandLiens x⟩ = .effect (.relatedLandLiens (decidePlan (relatedLandLiensPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def localFinanceBasisCode : LocalFinanceBasisQuestion → Code
  | .ca2209 .. => .ca2209
  | .ca2227 .. => .ca2227
  | .ca2228x1 .. => .ca2228x1
  | .ca2228 .. => .ca2228
  | .ca2229 .. => .ca2229
  | .ca2230 .. => .ca2230
  | .ca2241 .. => .ca2241
  | .ca2233 .. => .ca2233
  | .ca2237x2 .. => .ca2237x2

theorem localFinanceBasis_every_paragraph (x : LocalFinanceBasisQuestion) :
    coveredRows (localFinanceBasisPlan x) (localFinanceBasisCode x).words ∧
    consequence ⟨localFinanceBasisCode x,some true,.localFinanceBasis x⟩ = .effect (.localFinanceBasis (decidePlan (localFinanceBasisPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def localCeilingsCode : LocalCeilingsQuestion → Code
  | .ca2261x1 .. => .ca2261x1
  | .ca2262 .. => .ca2262
  | .ca2263x1 .. => .ca2263x1
  | .ca2263 .. => .ca2263
  | .ca2263x4 .. => .ca2263x4
  | .ca2264 .. => .ca2264
  | .ca2266 .. => .ca2266
  | .ca2266x5 .. => .ca2266x5
  | .ca2266x1 .. => .ca2266x1
  | .ca2271 .. => .ca2271
  | .ca2271x1 .. => .ca2271x1
  | .ca2273 .. => .ca2273
  | .ca2273x1 .. => .ca2273x1
  | .ca2274 .. => .ca2274
  | .ca2280 .. => .ca2280

theorem localCeilings_every_paragraph (x : LocalCeilingsQuestion) :
    coveredRows (localCeilingsPlan x) (localCeilingsCode x).words ∧
    consequence ⟨localCeilingsCode x,some true,.localCeilings x⟩ = .effect (.localCeilings (decidePlan (localCeilingsPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def localMandateVotesCode : LocalMandateVotesQuestion → Code
  | .ca2285 .. => .ca2285
  | .ca2286 .. => .ca2286
  | .ca2280x01 .. => .ca2280x01
  | .ca2287x5 .. => .ca2287x5
  | .ca2288 .. => .ca2288
  | .ca2307 .. => .ca2307
  | .ca2308 .. => .ca2308

theorem localMandateVotes_every_paragraph (x : LocalMandateVotesQuestion) :
    coveredRows (localMandateVotesPlan x) (localMandateVotesCode x).words ∧
    consequence ⟨localMandateVotesCode x,some true,.localMandateVotes x⟩ = .effect (.localMandateVotes (decidePlan (localMandateVotesPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def countyDocketCode : CountyDocketQuestion → Code
  | .ca1603 .. => .ca1603
  | .ca1603x5 .. => .ca1603x5
  | .ca1604 .. => .ca1604
  | .ca1605 .. => .ca1605
  | .ca1605x5 .. => .ca1605x5
  | .ca1606 .. => .ca1606
  | .ca1609x4 .. => .ca1609x4
  | .ca1601 .. => .ca1601
  | .ca1610x8 .. => .ca1610x8
  | .ca1611x5 .. => .ca1611x5
  | .ca1614 .. => .ca1614
  | .ca1616 .. => .ca1616
  | .ca1630 .. => .ca1630
  | .ca1752x4 .. => .ca1752x4

theorem countyDocket_every_paragraph (x : CountyDocketQuestion) :
    coveredRows (countyDocketPlan x) (countyDocketCode x).words ∧
    consequence ⟨countyDocketCode x,some true,.countyDocket x⟩ = .effect (.countyDocket (decidePlan (countyDocketPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .ca5141 => interpretationOf library judicialParcelRefundsCode judicialParcelRefundsPlan
      .judicialParcelRefunds .judicialParcelRefunds judicialParcelRefunds_every_paragraph (.ca5141 suitAfterSilence)
  | .ca5142 => interpretationOf library judicialParcelRefundsCode judicialParcelRefundsPlan
      .judicialParcelRefunds .judicialParcelRefunds judicialParcelRefunds_every_paragraph (.ca5142 suitAfterSilence)
  | .ca5145 => interpretationOf library judicialParcelRefundsCode judicialParcelRefundsPlan
      .judicialParcelRefunds .judicialParcelRefunds judicialParcelRefunds_every_paragraph (.ca5145 (installedSuit true))
  | .ca5145x5 => interpretationOf library judicialParcelRefundsCode judicialParcelRefundsPlan
      .judicialParcelRefunds .judicialParcelRefunds judicialParcelRefunds_every_paragraph (.ca5145x5 (installedSuit false))
  | .ca5146 => interpretationOf library judicialParcelRefundsCode judicialParcelRefundsPlan
      .judicialParcelRefunds .judicialParcelRefunds judicialParcelRefunds_every_paragraph (.ca5146 {apportionedSuit with state721 := false, countyReceivedSummons := some ⟨2026,2,14⟩})
  | .ca5147 => interpretationOf library judicialParcelRefundsCode judicialParcelRefundsPlan
      .judicialParcelRefunds .judicialParcelRefunds judicialParcelRefunds_every_paragraph (.ca5147 ⟨⟨2025,2,9⟩,some ⟨2025,2,9⟩,none,none,⟨2026,2,10⟩,none,.dismissalMotion⟩)
  | .ca5148 => interpretationOf library judicialParcelRefundsCode judicialParcelRefundsPlan
      .judicialParcelRefunds .judicialParcelRefunds judicialParcelRefunds_every_paragraph (.ca5148 apportionedSuit)
  | .ca5151 => interpretationOf library judicialParcelRefundsCode judicialParcelRefundsPlan
      .judicialParcelRefunds .judicialParcelRefunds judicialParcelRefunds_every_paragraph (.ca5151 thresholdPool)
  | .ca5161 => interpretationOf library judicialParcelRefundsCode judicialParcelRefundsPlan
      .judicialParcelRefunds .judicialParcelRefunds judicialParcelRefunds_every_paragraph (.ca5161 ⟨true,[1,3],4,3,⟨2026,9,12⟩,⟨2026,9,2⟩,⟨2026,9,7⟩,true,false,false,false,false,false⟩)
  | .ca5303 => interpretationOf library animalsAndAirframesCode animalsAndAirframesPlan
      .animalsAndAirframes .animalsAndAirframes animalsAndAirframes_every_paragraph (.ca5303 ⟨true,true,false,false,true,true,false,false,true,⟨2025,6,2⟩,none,7000000,true,true,false,true⟩)
  | .ca5367 => interpretationOf library animalsAndAirframesCode animalsAndAirframesPlan
      .animalsAndAirframes .animalsAndAirframes animalsAndAirframes_every_paragraph (.ca5367 ⟨true,true,false,false,true,true,false,false,true,⟨2025,6,2⟩,none,7000000,true,true,false,true⟩)
  | .ca5720x6 => interpretationOf library animalsAndAirframesCode animalsAndAirframesPlan
      .animalsAndAirframes .animalsAndAirframes animalsAndAirframes_every_paragraph (.ca5720x6 stallionDistricts)
  | .ca5722 => interpretationOf library animalsAndAirframesCode animalsAndAirframesPlan
      .animalsAndAirframes .animalsAndAirframes animalsAndAirframes_every_paragraph (.ca5722 stallionDistricts)
  | .ca5765 => interpretationOf library animalsAndAirframesCode animalsAndAirframesPlan
      .animalsAndAirframes .animalsAndAirframes animalsAndAirframes_every_paragraph (.ca5765 stallionDistricts)
  | .ca5790 => interpretationOf library animalsAndAirframesCode animalsAndAirframesPlan
      .animalsAndAirframes .animalsAndAirframes animalsAndAirframes_every_paragraph (.ca5790 stallionDistricts)
  | .ca5096x3 => interpretationOf library animalsAndAirframesCode animalsAndAirframesPlan
      .animalsAndAirframes .animalsAndAirframes animalsAndAirframes_every_paragraph (.ca5096x3 historicalCarrier)
  | .ca2503x2 => interpretationOf library countyBillChannelsCode countyBillChannelsPlan
      .countyBillChannels .countyBillChannels countyBillChannels_every_paragraph (.ca2503x2 (countyTender .wire))
  | .ca2509 => interpretationOf library countyBillChannelsCode countyBillChannelsPlan
      .countyBillChannels .countyBillChannels countyBillChannels_every_paragraph (.ca2509 (countyTender .check))
  | .ca2510 => interpretationOf library countyBillChannelsCode countyBillChannelsPlan
      .countyBillChannels .countyBillChannels countyBillChannels_every_paragraph (.ca2510 (countyTender .check))
  | .ca2505 => interpretationOf library countyBillChannelsCode countyBillChannelsPlan
      .countyBillChannels .countyBillChannels countyBillChannels_every_paragraph (.ca2505 (countyTender .certificate))
  | .ca2511x1 => interpretationOf library countyBillChannelsCode countyBillChannelsPlan
      .countyBillChannels .countyBillChannels countyBillChannels_every_paragraph (.ca2511x1 ⟨countyTender .card,true,true,false,true,true,true,true,true,true,true,some 3000,3000,true⟩)
  | .ca2512 => interpretationOf library countyBillChannelsCode countyBillChannelsPlan
      .countyBillChannels .countyBillChannels countyBillChannels_every_paragraph (.ca2512 stampedPayment)
  | .ca2513 => interpretationOf library countyBillChannelsCode countyBillChannelsPlan
      .countyBillChannels .countyBillChannels countyBillChannels_every_paragraph (.ca2513 stampedPayment)
  | .ca2514 => interpretationOf library countyBillChannelsCode countyBillChannelsPlan
      .countyBillChannels .countyBillChannels countyBillChannels_every_paragraph (.ca2514 ⟨"20602",some ⟨2025,12,10⟩,some ⟨2025,12,8⟩,190000,true,⟨2025,12,11⟩,some ⟨2026,5,6⟩,some ⟨2026,5,10⟩,some ⟨2025,12,12⟩⟩)
  | .ca2515 => interpretationOf library countyBillChannelsCode countyBillChannelsPlan
      .countyBillChannels .countyBillChannels countyBillChannels_every_paragraph (.ca2515 ⟨"20602",some ⟨2025,12,10⟩,some ⟨2025,12,8⟩,190000,true,⟨2025,12,11⟩,some ⟨2026,5,6⟩,some ⟨2026,5,10⟩,some ⟨2025,12,12⟩⟩)
  | .ca2601 => interpretationOf library countyBillPreparationCode countyBillPreparationPlan
      .countyBillPreparation .countyBillPreparation countyBillPreparation_every_paragraph (.ca2601 ⟨2025,true,true,true,false,true,true,[120000,80000]⟩)
  | .ca2609 => interpretationOf library countyBillPreparationCode countyBillPreparationPlan
      .countyBillPreparation .countyBillPreparation countyBillPreparation_every_paragraph (.ca2609 ⟨2025,true,true,true,false,true,true,[120000,80000]⟩)
  | .ca2611 => interpretationOf library countyBillPreparationCode countyBillPreparationPlan
      .countyBillPreparation .countyBillPreparation countyBillPreparation_every_paragraph (.ca2611 annualSchoolBill)
  | .ca2611x2 => interpretationOf library countyBillPreparationCode countyBillPreparationPlan
      .countyBillPreparation .countyBillPreparation countyBillPreparation_every_paragraph (.ca2611x2 annualSchoolBill)
  | .ca2611x6 => interpretationOf library countyBillPreparationCode countyBillPreparationPlan
      .countyBillPreparation .countyBillPreparation countyBillPreparation_every_paragraph (.ca2611x6 annualSchoolBill)
  | .ca2612x5 => interpretationOf library countyBillPreparationCode countyBillPreparationPlan
      .countyBillPreparation .countyBillPreparation countyBillPreparation_every_paragraph (.ca2612x5 annualSchoolBill)
  | .ca2615 => interpretationOf library countyBillPreparationCode countyBillPreparationPlan
      .countyBillPreparation .countyBillPreparation countyBillPreparation_every_paragraph (.ca2615 annualSchoolBill)
  | .ca2615x6 => interpretationOf library countyBillPreparationCode countyBillPreparationPlan
      .countyBillPreparation .countyBillPreparation countyBillPreparation_every_paragraph (.ca2615x6 annualSchoolBill)
  | .ca2910x5 => interpretationOf library countyBillPreparationCode countyBillPreparationPlan
      .countyBillPreparation .countyBillPreparation countyBillPreparation_every_paragraph (.ca2910x5 annualSchoolBill)
  | .ca2913 => interpretationOf library countyBillPreparationCode countyBillPreparationPlan
      .countyBillPreparation .countyBillPreparation countyBillPreparation_every_paragraph (.ca2913 annualSchoolBill)
  | .ca2611x5 => interpretationOf library countyBillPreparationCode countyBillPreparationPlan
      .countyBillPreparation .countyBillPreparation countyBillPreparation_every_paragraph (.ca2611x5 (TaxLaw.BillPayment.balanceCase 92000,true))
  | .ca2611x7 => interpretationOf library countyBillPreparationCode countyBillPreparationPlan
      .countyBillPreparation .countyBillPreparation countyBillPreparation_every_paragraph (.ca2611x7 ⟨true,true,⟨2025,9,1⟩,2025,2029,["5","8"],["5","8"],false,1800,1500⟩)
  | .ca2616 => interpretationOf library countyBillPreparationCode countyBillPreparationPlan
      .countyBillPreparation .countyBillPreparation countyBillPreparation_every_paragraph (.ca2616 ⟨2025,⟨2025,6,1⟩,⟨2025,6,1⟩,false,[1000,1200],true,true,[11000,13200],false,0,⟨2026,6,1⟩,2000⟩)
  | .ca2623 => interpretationOf library countyBillPreparationCode countyBillPreparationPlan
      .countyBillPreparation .countyBillPreparation countyBillPreparation_every_paragraph (.ca2623 ⟨2025,⟨2025,6,1⟩,⟨2025,6,1⟩,false,[1000,1200],true,true,[11000,13200],false,0,⟨2026,6,1⟩,2000⟩)
  | .ca2626 => interpretationOf library countyBillPreparationCode countyBillPreparationPlan
      .countyBillPreparation .countyBillPreparation countyBillPreparation_every_paragraph (.ca2626 ⟨2025,⟨2025,6,1⟩,⟨2025,6,1⟩,false,[1000,1200],true,true,[11000,13200],false,0,⟨2026,6,1⟩,2000⟩)
  | .ca2627 => interpretationOf library countyBillPreparationCode countyBillPreparationPlan
      .countyBillPreparation .countyBillPreparation countyBillPreparation_every_paragraph (.ca2627 ⟨2025,⟨2025,6,1⟩,⟨2025,6,1⟩,false,[1000,1200],true,true,[11000,13200],false,0,⟨2026,6,1⟩,2000⟩)
  | .ca2910x1 => interpretationOf library unsecuredBillEnforcementCode unsecuredBillEnforcementPlan
      .unsecuredBillEnforcement .unsecuredBillEnforcement unsecuredBillEnforcement_every_paragraph (.ca2910x1 (unsecuredDispute false))
  | .ca2922 => interpretationOf library unsecuredBillEnforcementCode unsecuredBillEnforcementPlan
      .unsecuredBillEnforcement .unsecuredBillEnforcement unsecuredBillEnforcement_every_paragraph (.ca2922 (unsecuredDispute false))
  | .ca2922x5 => interpretationOf library unsecuredBillEnforcementCode unsecuredBillEnforcementPlan
      .unsecuredBillEnforcement .unsecuredBillEnforcement unsecuredBillEnforcement_every_paragraph (.ca2922x5 (unsecuredDispute true))
  | .ca2951 => interpretationOf library unsecuredBillEnforcementCode unsecuredBillEnforcementPlan
      .unsecuredBillEnforcement .unsecuredBillEnforcement unsecuredBillEnforcement_every_paragraph (.ca2951 costOfAttachment)
  | .ca2953 => interpretationOf library unsecuredBillEnforcementCode unsecuredBillEnforcementPlan
      .unsecuredBillEnforcement .unsecuredBillEnforcement unsecuredBillEnforcement_every_paragraph (.ca2953 costOfAttachment)
  | .ca2954 => interpretationOf library unsecuredBillEnforcementCode unsecuredBillEnforcementPlan
      .unsecuredBillEnforcement .unsecuredBillEnforcement unsecuredBillEnforcement_every_paragraph (.ca2954 costOfAttachment)
  | .ca2958 => interpretationOf library unsecuredBillEnforcementCode unsecuredBillEnforcementPlan
      .unsecuredBillEnforcement .unsecuredBillEnforcement unsecuredBillEnforcement_every_paragraph (.ca2958 costOfAttachment)
  | .ca3006 => interpretationOf library unsecuredBillEnforcementCode unsecuredBillEnforcementPlan
      .unsecuredBillEnforcement .unsecuredBillEnforcement unsecuredBillEnforcement_every_paragraph (.ca3006 ⟨⟨2026,8,31⟩,⟨2026,8,2⟩,true,true,true,100000,some 100000,true,true,some ⟨2026,8,5⟩,365,true,false,25000,0,0,true⟩)
  | .ca3101 => interpretationOf library unsecuredBillEnforcementCode unsecuredBillEnforcementPlan
      .unsecuredBillEnforcement .unsecuredBillEnforcement unsecuredBillEnforcement_every_paragraph (.ca3101 vesselOrOtherTax)
  | .ca3107 => interpretationOf library unsecuredBillEnforcementCode unsecuredBillEnforcementPlan
      .unsecuredBillEnforcement .unsecuredBillEnforcement unsecuredBillEnforcement_every_paragraph (.ca3107 vesselOrOtherTax)
  | .ca3205 => interpretationOf library unsecuredBillEnforcementCode unsecuredBillEnforcementPlan
      .unsecuredBillEnforcement .unsecuredBillEnforcement unsecuredBillEnforcement_every_paragraph (.ca3205 vesselOrOtherTax)
  | .ca2152 => interpretationOf library cumulativeParcelRollsCode cumulativeParcelRollsPlan
      .cumulativeParcelRolls .cumulativeParcelRolls cumulativeParcelRolls_every_paragraph (.ca2152 ([⟨7600050,125000,[10000,950],true,false,true,false⟩],true))
  | .ca2188x2 => interpretationOf library cumulativeParcelRollsCode cumulativeParcelRollsPlan
      .cumulativeParcelRolls .cumulativeParcelRolls cumulativeParcelRolls_every_paragraph (.ca2188x2 ⟨⟨2025,1,1⟩,⟨2024,12,31⟩,true,true,false,false,false,true,180,true,true,true,true,true⟩)
  | .ca2188x4 => interpretationOf library cumulativeParcelRollsCode cumulativeParcelRollsPlan
      .cumulativeParcelRolls .cumulativeParcelRolls cumulativeParcelRolls_every_paragraph (.ca2188x4 ⟨⟨2025,1,1⟩,⟨2024,12,31⟩,true,true,false,false,false,true,180,true,true,true,true,true⟩)
  | .ca2188x5 => interpretationOf library cumulativeParcelRollsCode cumulativeParcelRollsPlan
      .cumulativeParcelRolls .cumulativeParcelRolls cumulativeParcelRolls_every_paragraph (.ca2188x5 ⟨true,true,true,true,6900000,400000,250000,true,some ⟨2025,5,10⟩,true,true,false,true⟩)
  | .ca2188x6 => interpretationOf library cumulativeParcelRollsCode cumulativeParcelRollsPlan
      .cumulativeParcelRolls .cumulativeParcelRolls cumulativeParcelRolls_every_paragraph (.ca2188x6 ⟨true,true,true,true,6900000,400000,250000,true,some ⟨2025,5,10⟩,true,true,false,true⟩)
  | .ca2188x7 => interpretationOf library cumulativeParcelRollsCode cumulativeParcelRollsPlan
      .cumulativeParcelRolls .cumulativeParcelRolls cumulativeParcelRolls_every_paragraph (.ca2188x7 (commonAssessment .cooperative))
  | .ca2188x8 => interpretationOf library cumulativeParcelRollsCode cumulativeParcelRollsPlan
      .cumulativeParcelRolls .cumulativeParcelRolls cumulativeParcelRolls_every_paragraph (.ca2188x8 (commonAssessment .feeTimeshare))
  | .ca2188x9 => interpretationOf library cumulativeParcelRollsCode cumulativeParcelRollsPlan
      .cumulativeParcelRolls .cumulativeParcelRolls cumulativeParcelRolls_every_paragraph (.ca2188x9 (commonAssessment .otherTimeshareProject))
  | .ca2188x10 => interpretationOf library cumulativeParcelRollsCode cumulativeParcelRollsPlan
      .cumulativeParcelRolls .cumulativeParcelRolls cumulativeParcelRolls_every_paragraph (.ca2188x10 (commonAssessment .parkTransfer62_1))
  | .ca2189 => interpretationOf library relatedLandLiensCode relatedLandLiensPlan
      .relatedLandLiens .relatedLandLiens relatedLandLiens_every_paragraph (.ca2189 {securedElsewhere with onRealty := true, oppositeRealtyNotation := true, bonaFideBuyerOn := some ⟨2025,2,1⟩})
  | .ca2189x3 => interpretationOf library relatedLandLiensCode relatedLandLiensPlan
      .relatedLandLiens .relatedLandLiens relatedLandLiens_every_paragraph (.ca2189x3 securedElsewhere)
  | .ca2189x7 => interpretationOf library relatedLandLiensCode relatedLandLiensPlan
      .relatedLandLiens .relatedLandLiens relatedLandLiens_every_paragraph (.ca2189x7 securedElsewhere)
  | .ca2189x5 => interpretationOf library relatedLandLiensCode relatedLandLiensPlan
      .relatedLandLiens .relatedLandLiens relatedLandLiens_every_paragraph (.ca2189x5 {securedElsewhere with hydrocarbonLeaseSameOwnerAndAppurtenant := true, assessorSufficientForAllAndSecures := true})
  | .ca2189x6 => interpretationOf library relatedLandLiensCode relatedLandLiensPlan
      .relatedLandLiens .relatedLandLiens relatedLandLiens_every_paragraph (.ca2189x6 {securedElsewhere with waterDistributionDifferentAssessee := true})
  | .ca2190 => interpretationOf library relatedLandLiensCode relatedLandLiensPlan
      .relatedLandLiens .relatedLandLiens relatedLandLiens_every_paragraph (.ca2190 {securedElsewhere with possessionExemptLand218 := true})
  | .ca2191x3 => interpretationOf library relatedLandLiensCode relatedLandLiensPlan
      .relatedLandLiens .relatedLandLiens relatedLandLiens_every_paragraph (.ca2191x3 extendedLocalLien)
  | .ca2191x4 => interpretationOf library relatedLandLiensCode relatedLandLiensPlan
      .relatedLandLiens .relatedLandLiens relatedLandLiens_every_paragraph (.ca2191x4 extendedLocalLien)
  | .ca2194 => interpretationOf library relatedLandLiensCode relatedLandLiensPlan
      .relatedLandLiens .relatedLandLiens relatedLandLiens_every_paragraph (.ca2194 extendedLocalLien)
  | .ca2196 => interpretationOf library relatedLandLiensCode relatedLandLiensPlan
      .relatedLandLiens .relatedLandLiens relatedLandLiens_every_paragraph (.ca2196 extendedLocalLien)
  | .ca2191x6 => interpretationOf library relatedLandLiensCode relatedLandLiensPlan
      .relatedLandLiens .relatedLandLiens relatedLandLiens_every_paragraph (.ca2191x6 {extendedLocalLien with paid := 171400, releaseRecordedEachCounty := true, event := .paid})
  | .ca2209 => interpretationOf library localFinanceBasisCode localFinanceBasisPlan
      .localFinanceBasis .localFinanceBasis localFinanceBasis_every_paragraph (.ca2209 ⟨.waterBoard,true,true,false,some (201,1000),false⟩)
  | .ca2227 => interpretationOf library localFinanceBasisCode localFinanceBasisPlan
      .localFinanceBasis .localFinanceBasis localFinanceBasis_every_paragraph (.ca2227 sampleAreaCount)
  | .ca2228x1 => interpretationOf library localFinanceBasisCode localFinanceBasisPlan
      .localFinanceBasis .localFinanceBasis localFinanceBasis_every_paragraph (.ca2228x1 sampleAreaCount)
  | .ca2228 => interpretationOf library localFinanceBasisCode localFinanceBasisPlan
      .localFinanceBasis .localFinanceBasis localFinanceBasis_every_paragraph (.ca2228 ⟨.counties,300,440,false,true,[(3,-5000),(2,7500)],2025,true,none,none,0⟩)
  | .ca2229 => interpretationOf library localFinanceBasisCode localFinanceBasisPlan
      .localFinanceBasis .localFinanceBasis localFinanceBasis_every_paragraph (.ca2229 compensationExample)
  | .ca2230 => interpretationOf library localFinanceBasisCode localFinanceBasisPlan
      .localFinanceBasis .localFinanceBasis localFinanceBasis_every_paragraph (.ca2230 compensationExample)
  | .ca2241 => interpretationOf library localFinanceBasisCode localFinanceBasisPlan
      .localFinanceBasis .localFinanceBasis localFinanceBasis_every_paragraph (.ca2241 compensationExample)
  | .ca2233 => interpretationOf library localFinanceBasisCode localFinanceBasisPlan
      .localFinanceBasis .localFinanceBasis localFinanceBasis_every_paragraph (.ca2233 {smallClaims with current := 12001})
  | .ca2237x2 => interpretationOf library localFinanceBasisCode localFinanceBasisPlan
      .localFinanceBasis .localFinanceBasis localFinanceBasis_every_paragraph (.ca2237x2 ⟨⟨2025,6,30⟩,true,true,10500,true,true,false⟩)
  | .ca2261x1 => interpretationOf library localCeilingsCode localCeilingsPlan
      .localCeilings .localCeilings localCeilings_every_paragraph (.ca2261x1 {harborExample with agency := .fireArea})
  | .ca2262 => interpretationOf library localCeilingsCode localCeilingsPlan
      .localCeilings .localCeilings localCeilings_every_paragraph (.ca2262 {harborExample with agency := .generalCity})
  | .ca2263x1 => interpretationOf library localCeilingsCode localCeilingsPlan
      .localCeilings .localCeilings localCeilings_every_paragraph (.ca2263x1 {harborExample with agency := .district, formed := ⟨1972,5,1⟩, couldNotEstablishUnder2263 := true})
  | .ca2263 => interpretationOf library localCeilingsCode localCeilingsPlan
      .localCeilings .localCeilings localCeilings_every_paragraph (.ca2263 harborExample)
  | .ca2263x4 => interpretationOf library localCeilingsCode localCeilingsPlan
      .localCeilings .localCeilings localCeilings_every_paragraph (.ca2263x4 harborExample)
  | .ca2264 => interpretationOf library localCeilingsCode localCeilingsPlan
      .localCeilings .localCeilings localCeilings_every_paragraph (.ca2264 harborExample)
  | .ca2266 => interpretationOf library localCeilingsCode localCeilingsPlan
      .localCeilings .localCeilings localCeilings_every_paragraph (.ca2266 adjustedDistrictExample)
  | .ca2266x5 => interpretationOf library localCeilingsCode localCeilingsPlan
      .localCeilings .localCeilings localCeilings_every_paragraph (.ca2266x5 adjustedDistrictExample)
  | .ca2266x1 => interpretationOf library localCeilingsCode localCeilingsPlan
      .localCeilings .localCeilings localCeilings_every_paragraph (.ca2266x1 {adjustedDistrictExample with nonCashDistrict := true})
  | .ca2271 => interpretationOf library localCeilingsCode localCeilingsPlan
      .localCeilings .localCeilings localCeilings_every_paragraph (.ca2271 ⟨.court,860000,60000,500000000,some ⟨1976,7,1⟩,805000,true,false,false,true,some ⟨1976,8,1⟩,true,false⟩)
  | .ca2271x1 => interpretationOf library localCeilingsCode localCeilingsPlan
      .localCeilings .localCeilings localCeilings_every_paragraph (.ca2271x1 ⟨.court,860000,60000,500000000,some ⟨1976,7,1⟩,805000,true,false,false,true,some ⟨1976,8,1⟩,true,false⟩)
  | .ca2273 => interpretationOf library localCeilingsCode localCeilingsPlan
      .localCeilings .localCeilings localCeilings_every_paragraph (.ca2273 roadContract)
  | .ca2273x1 => interpretationOf library localCeilingsCode localCeilingsPlan
      .localCeilings .localCeilings localCeilings_every_paragraph (.ca2273x1 roadContract)
  | .ca2274 => interpretationOf library localCeilingsCode localCeilingsPlan
      .localCeilings .localCeilings localCeilings_every_paragraph (.ca2274 ⟨TaxLaw.LevyAuthority.noApproval 4 true,true,true,300000,0,400000000⟩)
  | .ca2280 => interpretationOf library localCeilingsCode localCeilingsPlan
      .localCeilings .localCeilings localCeilings_every_paragraph (.ca2280 ⟨true,true,true,1976,35000,10000000,List.replicate 4 ⟨⟨10000000,0,0⟩,⟨10000000,0,0⟩,10000000,20000,5000,0⟩,10000000,38000⟩)
  | .ca2285 => interpretationOf library localMandateVotesCode localMandateVotesPlan
      .localMandateVotes .localMandateVotes localMandateVotes_every_paragraph (.ca2285 ⟨none,false,false,false,false,true,.partnerOrCotenant,true⟩)
  | .ca2286 => interpretationOf library localMandateVotesCode localMandateVotesPlan
      .localMandateVotes .localMandateVotes localMandateVotes_every_paragraph (.ca2286 ⟨true,true,false,false,false,280,300,false,true,true,500,980,280,true,true,false,none,⟨1975,1,1⟩⟩)
  | .ca2280x01 => interpretationOf library localMandateVotesCode localMandateVotesPlan
      .localMandateVotes .localMandateVotes localMandateVotes_every_paragraph (.ca2280x01 ⟨true,true,false,false,false,280,300,false,true,true,500,980,280,true,true,false,none,⟨1975,1,1⟩⟩)
  | .ca2287x5 => interpretationOf library localMandateVotesCode localMandateVotesPlan
      .localMandateVotes .localMandateVotes localMandateVotes_every_paragraph (.ca2287x5 (consentToLevy ⟨1974,5,31⟩))
  | .ca2288 => interpretationOf library localMandateVotesCode localMandateVotesPlan
      .localMandateVotes .localMandateVotes localMandateVotes_every_paragraph (.ca2288 ⟨true,⟨1975,1,1⟩,some true,true,⟨1975,4,1⟩,⟨1975,3,15⟩,⟨1975,3,2⟩,some 88450⟩)
  | .ca2307 => interpretationOf library localMandateVotesCode localMandateVotesPlan
      .localMandateVotes .localMandateVotes localMandateVotes_every_paragraph (.ca2307 ⟨true,true,false,1976,201,60,100000,2500,1977,198,300000,2000,some 2770,true,true⟩)
  | .ca2308 => interpretationOf library localMandateVotesCode localMandateVotesPlan
      .localMandateVotes .localMandateVotes localMandateVotes_every_paragraph (.ca2308 ⟨true,true,false,1976,201,60,100000,2500,1977,198,300000,2000,some 2770,true,true⟩)
  | .ca1603 => interpretationOf library countyDocketCode countyDocketPlan
      .countyDocket .countyDocket countyDocket_every_paragraph (.ca1603 regularExample)
  | .ca1603x5 => interpretationOf library countyDocketCode countyDocketPlan
      .countyDocket .countyDocket countyDocket_every_paragraph (.ca1603x5 (⟨1,1,104,2025⟩,[⟨1,1,104,2025⟩],false))
  | .ca1604 => interpretationOf library countyDocketCode countyDocketPlan
      .countyDocket .countyDocket countyDocket_every_paragraph (.ca1604 delayedBoard)
  | .ca1605 => interpretationOf library countyDocketCode countyDocketPlan
      .countyDocket .countyDocket countyDocket_every_paragraph (.ca1605 irregularExample)
  | .ca1605x5 => interpretationOf library countyDocketCode countyDocketPlan
      .countyDocket .countyDocket countyDocket_every_paragraph (.ca1605x5 ⟨.irregular irregularExample,true,true,true,482⟩)
  | .ca1606 => interpretationOf library countyDocketCode countyDocketPlan
      .countyDocket .countyDocket countyDocket_every_paragraph (.ca1606 assessorExample)
  | .ca1609x4 => interpretationOf library countyDocketCode countyDocketPlan
      .countyDocket .countyDocket countyDocket_every_paragraph (.ca1609x4 assessorExample)
  | .ca1601 => interpretationOf library countyDocketCode countyDocketPlan
      .countyDocket .countyDocket countyDocket_every_paragraph (.ca1601 renewedFindings)
  | .ca1610x8 => interpretationOf library countyDocketCode countyDocketPlan
      .countyDocket .countyDocket countyDocket_every_paragraph (.ca1610x8 renewedFindings)
  | .ca1611x5 => interpretationOf library countyDocketCode countyDocketPlan
      .countyDocket .countyDocket countyDocket_every_paragraph (.ca1611x5 renewedFindings)
  | .ca1614 => interpretationOf library countyDocketCode countyDocketPlan
      .countyDocket .countyDocket countyDocket_every_paragraph (.ca1614 renewedFindings)
  | .ca1616 => interpretationOf library countyDocketCode countyDocketPlan
      .countyDocket .countyDocket countyDocket_every_paragraph (.ca1616 renewedFindings)
  | .ca1630 => interpretationOf library countyDocketCode countyDocketPlan
      .countyDocket .countyDocket countyDocket_every_paragraph (.ca1630 renewedFindings)
  | .ca1752x4 => interpretationOf library countyDocketCode countyDocketPlan
      .countyDocket .countyDocket countyDocket_every_paragraph (.ca1752x4 renewedFindings)

def catalog : List Code := [
  .ca5141, .ca5142, .ca5145, .ca5145x5, .ca5146,
  .ca5147, .ca5148, .ca5151, .ca5161, .ca5303,
  .ca5367, .ca5720x6, .ca5722, .ca5765, .ca5790,
  .ca5096x3, .ca2503x2, .ca2509, .ca2510, .ca2505,
  .ca2511x1, .ca2512, .ca2513, .ca2514, .ca2515,
  .ca2601, .ca2609, .ca2611, .ca2611x2, .ca2611x6,
  .ca2612x5, .ca2615, .ca2615x6, .ca2910x5, .ca2913,
  .ca2611x5, .ca2611x7, .ca2616, .ca2623, .ca2626,
  .ca2627, .ca2910x1, .ca2922, .ca2922x5, .ca2951,
  .ca2953, .ca2954, .ca2958, .ca3006, .ca3101,
  .ca3107, .ca3205, .ca2152, .ca2188x2, .ca2188x4,
  .ca2188x5, .ca2188x6, .ca2188x7, .ca2188x8, .ca2188x9,
  .ca2188x10, .ca2189, .ca2189x3, .ca2189x7, .ca2189x5,
  .ca2189x6, .ca2190, .ca2191x3, .ca2191x4, .ca2194,
  .ca2196, .ca2191x6, .ca2209, .ca2227, .ca2228x1,
  .ca2228, .ca2229, .ca2230, .ca2241, .ca2233,
  .ca2237x2, .ca2261x1, .ca2262, .ca2263x1, .ca2263,
  .ca2263x4, .ca2264, .ca2266, .ca2266x5, .ca2266x1,
  .ca2271, .ca2271x1, .ca2273, .ca2273x1, .ca2274,
  .ca2280, .ca2285, .ca2286, .ca2280x01, .ca2287x5,
  .ca2288, .ca2307, .ca2308, .ca1603, .ca1603x5,
  .ca1604, .ca1605, .ca1605x5, .ca1606, .ca1609x4,
  .ca1601, .ca1610x8, .ca1611x5, .ca1614, .ca1616,
  .ca1630, .ca1752x4]
end TaxLaw.StateProcedureJudicialParcelRefundsLaw
