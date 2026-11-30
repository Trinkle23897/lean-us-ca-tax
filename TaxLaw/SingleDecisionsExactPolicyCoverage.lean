import TaxLaw.SingleDecisionsExactPolicyRules
namespace TaxLaw.SingleDecisionsExactPolicyLaw
open Lean
open TaxLaw.SingleDecisionsLaw
open CodeConstructionLaw (Interpretation interpretationOf coveredRows decidePlan)
set_option maxRecDepth 80000
set_option maxHeartbeats 9000000

def exactPolicyCode : LocalPolicy → Code
  | .scope6051 .. => .scope6051
  | .scope6201 .. => .scope6201
  | .scope6091 .. => .scope6091
  | .scope6241 .. => .scope6241
  | .scope60 .. => .scope60
  | .scope6092 .. => .scope6092
  | .scope6093 .. => .scope6093
  | .scope6242 .. => .scope6242
  | .scope6243 .. => .scope6243
  | .scope6401 .. => .scope6401
  | .scope17062_3 .. => .scope17062_3
  | .scope17062_5 .. => .scope17062_5
  | .scope17083 .. => .scope17083
  | .scope17131_5 .. => .scope17131_5
  | .scope17139_6 .. => .scope17139_6
  | .scope17149_2 .. => .scope17149_2
  | .scope17201_6 .. => .scope17201_6
  | .scope17215_1 .. => .scope17215_1
  | .scope17250_2 .. => .scope17250_2
  | .scope17275_2 .. => .scope17275_2
  | .scope17553 .. => .scope17553
  | .scope17732 .. => .scope17732
  | .scope17734_6 .. => .scope17734_6
  | .scope17760 .. => .scope17760
  | .scope17856 .. => .scope17856
  | .scope17857 .. => .scope17857
  | .scope18038 .. => .scope18038
  | .scope18045 .. => .scope18045
  | .scope23456_5 .. => .scope23456_5
  | .scope24343_7 .. => .scope24343_7
  | .scope24661_6 .. => .scope24661_6
  | .scope24873 .. => .scope24873
  | .scope24954_1 .. => .scope24954_1
  | .scope17020_13 .. => .scope17020_13
  | .scope17020_7 .. => .scope17020_7
  | .scope17020_8 .. => .scope17020_8
  | .scope17021_5 .. => .scope17021_5
  | .scope17062_1 .. => .scope17062_1
  | .scope17071 .. => .scope17071
  | .scope17074 .. => .scope17074
  | .scope17075 .. => .scope17075
  | .scope17081 .. => .scope17081
  | .scope17131 .. => .scope17131
  | .scope17671 .. => .scope17671
  | .scope17851 .. => .scope17851
  | .scope18031 .. => .scope18031
  | .scope18151 .. => .scope18151
  | .scope23046 .. => .scope23046
  | .scope23047 .. => .scope23047
  | .scope23049 .. => .scope23049
  | .scope23800 .. => .scope23800
  | .scope24329 .. => .scope24329
  | .scope24355 .. => .scope24355
  | .scope24369 .. => .scope24369
  | .scope24379 .. => .scope24379
  | .scope24424 .. => .scope24424
  | .scope24427 .. => .scope24427
  | .scope24429 .. => .scope24429
  | .scope24437 .. => .scope24437
  | .scope24443 .. => .scope24443
  | .scope24661 .. => .scope24661
  | .scope24681 .. => .scope24681
  | .scope24682 .. => .scope24682
  | .scope24689 .. => .scope24689
  | .scope24726 .. => .scope24726
  | .scope24941 .. => .scope24941
  | .scope24950 .. => .scope24950
  | .scope24951 .. => .scope24951
  | .scope24966_1 .. => .scope24966_1
  | .scope24966_2 .. => .scope24966_2
  | .scope24990 .. => .scope24990

theorem exactPolicy_every_paragraph (x : LocalPolicy) :
    coveredRows (localPolicyPlan x) (exactPolicyCode x).words ∧
    consequence ⟨exactPolicyCode x,some true,.exactPolicy x⟩ = .effect (.exactPolicy (decidePlan (localPolicyPlan x))) := by
  cases x <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

def contract : (c : Code) → Interpretation library c
  | .scope6051 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope6051 (⟨⟨2025, 5, 15⟩, true, true, true, 125, 125, .ordinary, false⟩))
  | .scope6201 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope6201 (⟨⟨2025, 5, 15⟩, true, true, true, 125, 125, .ordinary, false⟩))
  | .scope6091 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope6091 (⟨true, false, false, false, false⟩))
  | .scope6241 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope6241 (⟨false, true, true, false, false⟩))
  | .scope60 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope60 (⟨⟨2025, 5, 15⟩, true, true, true, .none, 125, 125, none⟩))
  | .scope6092 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope6092 (⟨true, true, true, true, true, true, true⟩))
  | .scope6093 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope6093 (⟨true, true, true, true, true, true, true⟩))
  | .scope6242 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope6242 (⟨true, true, true, true, true, true, true⟩))
  | .scope6243 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope6243 (⟨true, true, true, true, true, true, true⟩))
  | .scope6401 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope6401 (⟨true, true, false⟩))
  | .scope17062_3 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope17062_3 (⟨.individual,"56A",[],["Subtitle A","CHAPTER 1","Subchapter A","PART VI"],some 20250101,some false⟩))
  | .scope17062_5 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope17062_5 (⟨.individual,"55",["b","3"],["Subtitle A","CHAPTER 1","Subchapter A","PART VI"],some 20250101,some false⟩))
  | .scope17083 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope17083 (⟨.individual,"85",[],["Subtitle A","CHAPTER 1","Subchapter B","PART II"],some 20250101,some false⟩))
  | .scope17131_5 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope17131_5 (⟨.individual,"125",["d","2","D"],["Subtitle A","CHAPTER 1","Subchapter B","PART III"],some 20250101,some false⟩))
  | .scope17139_6 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope17139_6 (⟨.individual,"139A",[],["Subtitle A","CHAPTER 1","Subchapter B","PART III"],some 20250101,some false⟩))
  | .scope17149_2 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope17149_2 (⟨.individual,"132",["g","2"],["Subtitle A","CHAPTER 1","Subchapter B","PART III"],some 20250101,some false⟩))
  | .scope17201_6 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope17201_6 (⟨.individual,"199A",[],["Subtitle A","CHAPTER 1","Subchapter B","PART VI"],some 20250101,some false⟩))
  | .scope17215_1 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope17215_1 (⟨.individual,"220",["f","5"],["Subtitle A","CHAPTER 1","Subchapter B","PART VII"],some 20250101,some false⟩))
  | .scope17250_2 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope17250_2 (⟨.individual,"170",["p"],["Subtitle A","CHAPTER 1","Subchapter B","PART VI"],some 20250101,some false⟩))
  | .scope17275_2 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope17275_2 (⟨.individual,"170",["e","3","C"],["Subtitle A","CHAPTER 1","Subchapter B","PART VI"],some 20250101,some false⟩))
  | .scope17553 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope17553 (⟨.individual,"454",["c"],["Subtitle A","CHAPTER 1","Subchapter E","PART II","Subpart B"],some 20250101,some false⟩))
  | .scope17732 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope17732 (⟨.individual,"642",["b"],["Subtitle A","CHAPTER 1","Subchapter J","PART I","Subpart A"],some 20250101,some false⟩))
  | .scope17734_6 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope17734_6 (⟨.individual,"646",[],["Subtitle A","CHAPTER 1","Subchapter J","PART I","Subpart A"],some 20250101,some false⟩))
  | .scope17760 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope17760 (⟨.individual,"684",[],["Subtitle A","CHAPTER 1","Subchapter J","PART I","Subpart F"],some 20250101,some false⟩))
  | .scope17856 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope17856 (⟨.individual,"751",["d","3"],["Subtitle A","CHAPTER 1","Subchapter K","PART II","Subpart D"],some 20250101,some false⟩))
  | .scope17857 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope17857 (⟨.individual,"751",["e"],["Subtitle A","CHAPTER 1","Subchapter K","PART II","Subpart D"],some 20250101,some false⟩))
  | .scope18038 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope18038 (⟨.individual,"1040",[],["Subtitle A","CHAPTER 1","Subchapter O","PART III"],some 20250101,some false⟩))
  | .scope18045 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope18045 (⟨.individual,"1061",[],["Subtitle A","CHAPTER 1","Subchapter O","PART IV"],some 20250101,some false⟩))
  | .scope23456_5 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope23456_5 (⟨.corporation,"56A",[],["Subtitle A","CHAPTER 1","Subchapter A","PART VI"],some 20250101,some false⟩))
  | .scope24343_7 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope24343_7 (⟨.corporation,"162",["k","2","A","ii"],["Subtitle A","CHAPTER 1","Subchapter B","PART VI"],some 20250101,some false⟩))
  | .scope24661_6 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope24661_6 (⟨.corporation,"451",["k"],["Subtitle A","CHAPTER 1","Subchapter E","PART II","Subpart B"],some 20250101,some false⟩))
  | .scope24873 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope24873 (⟨.corporation,"860F",["a"],["Subtitle A","CHAPTER 1","Subchapter M","PART IV"],some 20250101,some false⟩))
  | .scope24954_1 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope24954_1 (⟨.corporation,"1042",["g"],["Subtitle A","CHAPTER 1","Subchapter O","PART III"],some 20250101,some false⟩))
  | .scope17020_13 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope17020_13 (⟨.individual,"7701",["k"],["Subtitle F","CHAPTER 79"],some 20250101,some false⟩))
  | .scope17020_7 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope17020_7 (⟨.individual,"7701",["a","46"],["Subtitle F","CHAPTER 79"],some 20250101,some false⟩))
  | .scope17020_8 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope17020_8 (⟨.individual,"7701",["e"],["Subtitle F","CHAPTER 79"],some 20250101,some false⟩))
  | .scope17021_5 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope17021_5 (⟨.individual,"7703",[],["Subtitle F","CHAPTER 79"],some 20250101,some false⟩))
  | .scope17062_1 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope17062_1 (⟨.individual,"55",[],["Subtitle A","CHAPTER 1","Subchapter A","PART VI"],some 20150101,some false⟩))
  | .scope17071 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope17071 (⟨.individual,"61",[],["Subtitle A","CHAPTER 1","Subchapter B","PART I"],some 20250101,some false⟩))
  | .scope17074 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope17074 (⟨.individual,"64",[],["Subtitle A","CHAPTER 1","Subchapter B","PART I"],some 20250101,some false⟩))
  | .scope17075 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope17075 (⟨.individual,"65",[],["Subtitle A","CHAPTER 1","Subchapter B","PART I"],some 20250101,some false⟩))
  | .scope17081 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope17081 (⟨.individual,"72",[],["Subtitle A","CHAPTER 1","Subchapter B","PART II"],some 20250101,some false⟩))
  | .scope17131 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope17131 (⟨.individual,"101",[],["Subtitle A","CHAPTER 1","Subchapter B","PART III"],some 20250101,some false⟩))
  | .scope17671 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope17671 (⟨.individual,"584",[],["Subtitle A","CHAPTER 1","Subchapter H","PART I"],some 20250101,some false⟩))
  | .scope17851 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope17851 (⟨.individual,"701",[],["Subtitle A","CHAPTER 1","Subchapter K","PART I"],some 20250101,some false⟩))
  | .scope18031 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope18031 (⟨.individual,"1001",[],["Subtitle A","CHAPTER 1","Subchapter O","PART I"],some 20250101,some false⟩))
  | .scope18151 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope18151 (⟨.individual,"1202",[],["Subtitle A","CHAPTER 1","Subchapter P","PART I"],some 20250101,some false⟩))
  | .scope23046 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope23046 (⟨.corporation,"7701",["a","46"],["Subtitle F","CHAPTER 79"],some 20250101,some false⟩))
  | .scope23047 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope23047 (⟨.corporation,"7701",["e"],["Subtitle F","CHAPTER 79"],some 20250101,some false⟩))
  | .scope23049 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope23049 (⟨.corporation,"7701",["h"],["Subtitle F","CHAPTER 79"],some 20250101,some false⟩))
  | .scope23800 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope23800 (⟨.corporation,"1361",[],["Subtitle A","CHAPTER 1","Subchapter S","PART I"],some 20250101,some false⟩))
  | .scope24329 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope24329 (⟨.corporation,"139",[],["Subtitle A","CHAPTER 1","Subchapter B","PART III"],some 20250101,some false⟩))
  | .scope24355 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope24355 (⟨.corporation,"167",["f"],["Subtitle A","CHAPTER 1","Subchapter B","PART VI"],some 20250101,some false⟩))
  | .scope24369 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope24369 (⟨.corporation,"175",[],["Subtitle A","CHAPTER 1","Subchapter B","PART VI"],some 20250101,some false⟩))
  | .scope24379 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope24379 (⟨.corporation,"83",[],["Subtitle A","CHAPTER 1","Subchapter B","PART II"],some 20250101,some false⟩))
  | .scope24424 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope24424 (⟨.corporation,"264",[],["Subtitle A","CHAPTER 1","Subchapter B","PART IX"],some 20250101,some false⟩))
  | .scope24427 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope24427 (⟨.corporation,"267",[],["Subtitle A","CHAPTER 1","Subchapter B","PART IX"],some 20250101,some false⟩))
  | .scope24429 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope24429 (⟨.corporation,"276",[],["Subtitle A","CHAPTER 1","Subchapter B","PART IX"],some 20250101,some false⟩))
  | .scope24437 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope24437 (⟨.corporation,"277",[],["Subtitle A","CHAPTER 1","Subchapter B","PART IX"],some 20250101,some false⟩))
  | .scope24443 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope24443 (⟨.corporation,"274",[],["Subtitle A","CHAPTER 1","Subchapter B","PART IX"],some 20250101,some false⟩))
  | .scope24661 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope24661 (⟨.corporation,"451",[],["Subtitle A","CHAPTER 1","Subchapter E","PART II","Subpart B"],some 20250101,some false⟩))
  | .scope24681 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope24681 (⟨.corporation,"461",[],["Subtitle A","CHAPTER 1","Subchapter E","PART II","Subpart C"],some 20250101,some false⟩))
  | .scope24682 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope24682 (⟨.corporation,"464",[],["Subtitle A","CHAPTER 1","Subchapter E","PART II","Subpart C"],some 20250101,some false⟩))
  | .scope24689 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope24689 (⟨.corporation,"468",[],["Subtitle A","CHAPTER 1","Subchapter E","PART II","Subpart C"],some 20250101,some false⟩))
  | .scope24726 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope24726 (⟨.corporation,"483",[],["Subtitle A","CHAPTER 1","Subchapter E","PART III"],some 20250101,some false⟩))
  | .scope24941 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope24941 (⟨.corporation,"1031",[],["Subtitle A","CHAPTER 1","Subchapter O","PART III"],some 20250101,some false⟩))
  | .scope24950 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope24950 (⟨.corporation,"1035",[],["Subtitle A","CHAPTER 1","Subchapter O","PART III"],some 20250101,some false⟩))
  | .scope24951 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope24951 (⟨.corporation,"1036",[],["Subtitle A","CHAPTER 1","Subchapter O","PART III"],some 20250101,some false⟩))
  | .scope24966_1 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope24966_1 (⟨.corporation,"1059A",[],["Subtitle A","CHAPTER 1","Subchapter O","PART IV"],some 20250101,some false⟩))
  | .scope24966_2 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope24966_2 (⟨.corporation,"1060",[],["Subtitle A","CHAPTER 1","Subchapter O","PART IV"],some 20250101,some false⟩))
  | .scope24990 => interpretationOf library exactPolicyCode localPolicyPlan
      .exactPolicy .exactPolicy exactPolicy_every_paragraph (.scope24990 (⟨.corporation,"1202",[],["Subtitle A","CHAPTER 1","Subchapter P","PART I"],some 20250101,some false⟩))

def catalog : List Code := [
  .scope6051, .scope6201, .scope6091, .scope6241, .scope60,
  .scope6092, .scope6093, .scope6242, .scope6243, .scope6401,
  .scope17062_3, .scope17062_5, .scope17083, .scope17131_5, .scope17139_6,
  .scope17149_2, .scope17201_6, .scope17215_1, .scope17250_2, .scope17275_2,
  .scope17553, .scope17732, .scope17734_6, .scope17760, .scope17856,
  .scope17857, .scope18038, .scope18045, .scope23456_5, .scope24343_7,
  .scope24661_6, .scope24873, .scope24954_1, .scope17020_13, .scope17020_7,
  .scope17020_8, .scope17021_5, .scope17062_1, .scope17071, .scope17074,
  .scope17075, .scope17081, .scope17131, .scope17671, .scope17851,
  .scope18031, .scope18151, .scope23046, .scope23047, .scope23049,
  .scope23800, .scope24329, .scope24355, .scope24369, .scope24379,
  .scope24424, .scope24427, .scope24429, .scope24437, .scope24443,
  .scope24661, .scope24681, .scope24682, .scope24689, .scope24726,
  .scope24941, .scope24950, .scope24951, .scope24966_1, .scope24966_2,
  .scope24990]
end TaxLaw.SingleDecisionsExactPolicyLaw
