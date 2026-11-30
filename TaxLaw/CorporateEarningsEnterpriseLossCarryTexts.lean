import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.CorporateEarningsEnterpriseLossCarryLaw
open Lean

inductive Code where
  | tax17276
  | tax24416
  | tax25108
  | tax17276z1
  | tax24416z1
  | tax17276z4
  | tax24416z4
  | tax17276z7
  | tax24416z7
  | tax17276z3
  | tax24416z3
  | tax24416z21
  | tax24416z23
  | tax24416z24
  | tax23003
  | tax23031
  | tax23038
  | tax23038z5
  | tax23040z1
  | tax23041
  | tax23042
  | tax23045
  | tax23045z6
  | tax23046z5
  | tax23051z5
  | tax23051z7
  | tax23058
  | tax23060
  | tax23301
  | tax23302
  | tax23304z1
  | tax23305z1
  | tax23305z5
  | tax23310
  | tax23311
  | tax23361
  | tax23400
  | tax17063
  | tax23453
  | tax23455
  | tax23456
  | tax23457
  | tax23459
  | tax23800z5
  | tax23801
  | tax23802
  | tax23802z5
  | tax23803
  | tax23806
  | tax23809
  | tax23811
  | tax23813
  | tax24601
  | tax17502
  | tax24602
  | tax24611
  | tax24631
  | tax24633z5
  | tax24634
  | tax24636
  | tax24651
  | tax24652
  | tax24652z5
  | tax24652z6
  | tax24654
  | tax24661z3
  | tax17552z3y20023422
  | tax17552z3y20023522
  | tax24685
  | tax24685z5
  | tax17563z5y20023424
  | tax17563z5y20023524
  | tax24710
  | tax17570
  | tax24721
  | tax24667
  | tax24672
  | tax24673z2
  | tax17564
  | tax24674
  | tax24676
  | tax24676z5
  | tax24677
  | tax24678
  | tax24690
  | tax24692
  | tax17561
  | tax24693
  | tax24871
  | tax24872
  | tax24872z4
  | tax24872z6
  | tax24872z7
  | tax24875
  | tax24876
  | tax17088z1
  | tax24901
  | tax24905
  | tax17078
  | tax24911
  | tax24914
  | tax24915
  | tax24916
  | tax24918
  | tax24962
  | tax24966
  | tax24990z4
  | tax24990z5
  | tax24990z6
  | tax18165
  | tax24993
  | tax18180
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .tax17276 => "17276"
  | .tax24416 => "24416"
  | .tax25108 => "25108"
  | .tax17276z1 => "17276.1"
  | .tax24416z1 => "24416.1"
  | .tax17276z4 => "17276.4"
  | .tax24416z4 => "24416.4"
  | .tax17276z7 => "17276.7"
  | .tax24416z7 => "24416.7"
  | .tax17276z3 => "17276.3"
  | .tax24416z3 => "24416.3"
  | .tax24416z21 => "24416.21"
  | .tax24416z23 => "24416.23"
  | .tax24416z24 => "24416.24"
  | .tax23003 => "23003"
  | .tax23031 => "23031"
  | .tax23038 => "23038"
  | .tax23038z5 => "23038.5"
  | .tax23040z1 => "23040.1"
  | .tax23041 => "23041"
  | .tax23042 => "23042"
  | .tax23045 => "23045"
  | .tax23045z6 => "23045.6"
  | .tax23046z5 => "23046.5"
  | .tax23051z5 => "23051.5"
  | .tax23051z7 => "23051.7"
  | .tax23058 => "23058"
  | .tax23060 => "23060"
  | .tax23301 => "23301"
  | .tax23302 => "23302"
  | .tax23304z1 => "23304.1"
  | .tax23305z1 => "23305.1"
  | .tax23305z5 => "23305.5"
  | .tax23310 => "23310"
  | .tax23311 => "23311"
  | .tax23361 => "23361"
  | .tax23400 => "23400"
  | .tax17063 => "17063"
  | .tax23453 => "23453"
  | .tax23455 => "23455"
  | .tax23456 => "23456"
  | .tax23457 => "23457"
  | .tax23459 => "23459"
  | .tax23800z5 => "23800.5"
  | .tax23801 => "23801"
  | .tax23802 => "23802"
  | .tax23802z5 => "23802.5"
  | .tax23803 => "23803"
  | .tax23806 => "23806"
  | .tax23809 => "23809"
  | .tax23811 => "23811"
  | .tax23813 => "23813"
  | .tax24601 => "24601"
  | .tax17502 => "17502"
  | .tax24602 => "24602"
  | .tax24611 => "24611"
  | .tax24631 => "24631"
  | .tax24633z5 => "24633.5"
  | .tax24634 => "24634"
  | .tax24636 => "24636"
  | .tax24651 => "24651"
  | .tax24652 => "24652"
  | .tax24652z5 => "24652.5"
  | .tax24652z6 => "24652.6"
  | .tax24654 => "24654"
  | .tax24661z3 => "24661.3"
  | .tax17552z3y20023422 => "17552.3@RTC17552.3.20023422"
  | .tax17552z3y20023522 => "17552.3@RTC17552.3.20023522"
  | .tax24685 => "24685"
  | .tax24685z5 => "24685.5"
  | .tax17563z5y20023424 => "17563.5@RTC17563.5.20023424"
  | .tax17563z5y20023524 => "17563.5@RTC17563.5.20023524"
  | .tax24710 => "24710"
  | .tax17570 => "17570"
  | .tax24721 => "24721"
  | .tax24667 => "24667"
  | .tax24672 => "24672"
  | .tax24673z2 => "24673.2"
  | .tax17564 => "17564"
  | .tax24674 => "24674"
  | .tax24676 => "24676"
  | .tax24676z5 => "24676.5"
  | .tax24677 => "24677"
  | .tax24678 => "24678"
  | .tax24690 => "24690"
  | .tax24692 => "24692"
  | .tax17561 => "17561"
  | .tax24693 => "24693"
  | .tax24871 => "24871"
  | .tax24872 => "24872"
  | .tax24872z4 => "24872.4"
  | .tax24872z6 => "24872.6"
  | .tax24872z7 => "24872.7"
  | .tax24875 => "24875"
  | .tax24876 => "24876"
  | .tax17088z1 => "17088.1"
  | .tax24901 => "24901"
  | .tax24905 => "24905"
  | .tax17078 => "17078"
  | .tax24911 => "24911"
  | .tax24914 => "24914"
  | .tax24915 => "24915"
  | .tax24916 => "24916"
  | .tax24918 => "24918"
  | .tax24962 => "24962"
  | .tax24966 => "24966"
  | .tax24990z4 => "24990.4"
  | .tax24990z5 => "24990.5"
  | .tax24990z6 => "24990.6"
  | .tax18165 => "18165"
  | .tax24993 => "24993"
  | .tax18180 => "18180"

def Code.words : Code → List String
  -- CA:17276@RTC17276.202623614
  | .tax17276 =>
    ["Except as provided in Sections 17276.2, 17276.5, and 17276.6, as those sections read on November 30, 2014, and Sections 17276.1, 17276.4, and 17276.7, the deduction provided by Section 172 of the Internal Revenue Code, relating to net operating loss deduction, shall be modified as follows:",
    "(a) (1) Net operating losses attributable to taxable years beginning before January 1, 1987, shall not be allowed.",
    "(2) A net operating loss shall not be carried forward to any taxable year beginning before January 1, 1987.",
    "(3) The amendments made by Section 13302(a)(1) of the Tax Cuts and Jobs Act, 2017 (Public Law 115-97) and Section 2303(a)(1) of the Coronavirus Aid, Relief, and Economic Security Act (Public Law 116-136) to Section 172(a) of the Internal Revenue Code, relating to the deduction allowed, shall not apply.",
    "(b) (1) Except as provided in paragraphs (3) and (4), the provisions of Section 172(b)(2) of the Internal Revenue Code, relating to amount of carrybacks and carryovers, shall be modified so that the applicable percentage of the entire amount of the net operating loss for any taxable year shall be eligible for carryover to any subsequent taxable year. For purposes of this subdivision, the applicable percentage shall be:",
    "(A) Fifty percent for any taxable year beginning before January 1, 2000.",
    "(B) Fifty-five percent for any taxable year beginning on or after January 1, 2000, and before January 1, 2002.",
    "(C) Sixty percent for any taxable year beginning on or after January 1, 2002, and before January 1, 2004.",
    "(D) One hundred percent for any taxable year beginning on or after January 1, 2004.",
    "(2) Section 172(b)(2)(C) of the Internal Revenue Code shall not apply.",
    "(3) In the case of a taxpayer who has a net operating loss in any taxable year beginning on or after January 1, 1994, and who operates a new business during that taxable year, each of the following shall apply to each loss incurred during the first three taxable years of operating the new business:",
    "(A) If the net operating loss is equal to or less than the net loss from the new business, 100 percent of the net operating loss shall be carried forward as provided in subdivision (d).",
    "(B) If the net operating loss is greater than the net loss from the new business, the net operating loss shall be carried over as follows:",
    "(i) With respect to an amount equal to the net loss from the new business, 100 percent of that amount shall be carried forward as provided in subdivision (d).",
    "(ii) With respect to the portion of the net operating loss that exceeds the net loss from the new business, the applicable percentage of that amount shall be carried forward as provided in subdivision (d).",
    "(C) For purposes of Section 172(b)(2) of the Internal Revenue Code, relating to amount of carrybacks and carryovers, the amount described in clause (ii) of subparagraph (B) shall be absorbed before the amount described in clause (i) of subparagraph (B).",
    "(4) In the case of a taxpayer who has a net operating loss in any taxable year beginning on or after January 1, 1994, and who operates an eligible small business during that taxable year, each of the following shall apply:",
    "(A) If the net operating loss is equal to or less than the net loss from the eligible small business, 100 percent of the net operating loss shall be carried forward to the taxable years specified in subdivision (d).",
    "(B) If the net operating loss is greater than the net loss from the eligible small business, the net operating loss shall be carried over as follows:",
    "(i) With respect to an amount equal to the net loss from the eligible small business, 100 percent of that amount shall be carried forward as provided in subdivision (d).",
    "(ii) With respect to that portion of the net operating loss that exceeds the net loss from the eligible small business, the applicable percentage of that amount shall be carried forward as provided in subdivision (d).",
    "(C) For purposes of Section 172(b)(2) of the Internal Revenue Code, relating to amount of carrybacks and carryovers, the amount described in clause (ii) of subparagraph (B) shall be absorbed before the amount described in clause (i) of subparagraph (B).",
    "(5) In the case of a taxpayer who has a net operating loss in a taxable year beginning on or after January 1, 1994, and who operates a business that qualifies as both a new business and an eligible small business under this section, that business shall be treated as a new business for the first three taxable years of the new business.",
    "(6) In the case of a taxpayer who has a net operating loss in a taxable year beginning on or after January 1, 1994, and who operates more than one business, and more than one of those businesses qualifies as either a new business or an eligible small business under this section, paragraph (2) shall be applied first, except that if there is any remaining portion of the net operating loss after application of clause (i) of subparagraph (B) of that paragraph, paragraph (3) shall be applied to the remaining portion of the net operating loss as though that remaining portion of the net operating loss constituted the entire net operating loss.",
    "(7) For purposes of this section, the term “net loss” means the amount of net loss after application of Sections 465 and 469 of the Internal Revenue Code.",
    "(c) Section 172(b)(1) of the Internal Revenue Code, relating to years to which the loss may be carried, is modified as follows:",
    "(1) Net operating loss carrybacks shall not be allowed for any net operating losses attributable to taxable years beginning after December 31, 2018, and before January 1, 2013.",
    "(2) A net operating loss attributable to taxable years beginning on or after January 1, 2013, and before January 1, 2019, shall be a net operating loss carryback to each of the two taxable years preceding the taxable year of the loss in lieu of the number of years provided therein.",
    "(A) For a net operating loss attributable to a taxable year beginning on or after January 1, 2013, and before January 1, 2014, the amount of carryback to any taxable year shall not exceed 50 percent of the net operating loss.",
    "(B) For a net operating loss attributable to a taxable year beginning on or after January 1, 2014, and before January 1, 2015, the amount of carryback to any taxable year shall not exceed 75 percent of the net operating loss.",
    "(C) For a net operating loss attributable to a taxable year beginning on or after January 1, 2015, and before January 1, 2019, the amount of carryback to any taxable year shall not exceed 100 percent of the net operating loss.",
    "(3) A net operating loss carryback shall not be carried back to any taxable year beginning before January 1, 2011.",
    "(d) (1) (A) For a net operating loss for any taxable year beginning on or after January 1, 1987, and before January 1, 2000, Section 172(b)(1)(A)(ii) of the Internal Revenue Code shall apply as it read on January 1, 2015, and is modified to substitute “five taxable years” in lieu of “20 taxable years” except as otherwise provided in paragraphs (2) and (3).",
    "(B) For a net operating loss for any taxable year beginning on or after January 1, 2000, and before January 1, 2008, Section 172(b)(1)(A)(ii)(I) of the Internal Revenue Code is modified to substitute “10 taxable years” in lieu of “20 taxable years.”",
    "(C) Section 172(b)(1)(A) of the Internal Revenue Code, relating to years to which loss may be carried, shall not apply.",
    "(D) Section 172(b)(1)(D) of the Internal Revenue Code, relating to special rule for losses arising in 2018, 2019, and 2020, shall not apply.",
    "(2) For any taxable year beginning before January 1, 2000, in the case of a “new business,” the “five taxable years” in paragraph (1) shall be modified to read as follows:",
    "(A) “Eight taxable years” for a net operating loss attributable to the first taxable year of that new business.",
    "(B) “Seven taxable years” for a net operating loss attributable to the second taxable year of that new business.",
    "(C) “Six taxable years” for a net operating loss attributable to the third taxable year of that new business.",
    "(3) For any carryover of a net operating loss for which a deduction is denied by Section 17276.3, the carryover period specified in this subdivision shall be extended as follows:",
    "(A) By one year for a net operating loss attributable to taxable years beginning in 1991.",
    "(B) By two years for a net operating loss attributable to taxable years beginning before January 1, 1991.",
    "(4) The net operating loss attributable to taxable years beginning on or after January 1, 1987, and before January 1, 1994, shall be a net operating loss carryover to each of the 10 taxable years following the year of the loss if it is incurred by a taxpayer that is under the jurisdiction of the court in a Title 11 or similar case at any time during the income year. The loss carryover provided in the preceding sentence does not apply to any loss incurred after the date the taxpayer is no longer under the jurisdiction of the court in a Title 11 or similar case.",
    "(e) For purposes of this section:",
    "(1) “Eligible small business” means any trade or business that has gross receipts, less returns and allowances, of less than one million dollars ($1,000,000) during the taxable year.",
    "(2) Except as provided in subdivision (f), “new business” means any trade or business activity that is first commenced in this state on or after January 1, 1994.",
    "(3) “Title 11 or similar case” shall have the same meaning as in Section 368(a)(3) of the Internal Revenue Code.",
    "(4) In the case of any trade or business activity conducted by a partnership or “S” corporation paragraphs (1) and (2) shall be applied to the partnership or “S” corporation.",
    "(f) For purposes of this section, in determining whether a trade or business activity qualifies as a new business under paragraph (2) of subdivision (e), the following rules apply:",
    "(1) In any case where a taxpayer purchases or otherwise acquires all or any portion of the assets of an existing trade or business (irrespective of the form of entity) that is doing business in this state (within the meaning of Section 23101), the trade or business thereafter conducted by the taxpayer (or any related person) shall not be treated as a new business if the aggregate fair market value of the acquired assets (including real, personal, tangible, and intangible property) used by the taxpayer (or any related person) in the conduct of its trade or business exceeds 20 percent of the aggregate fair market value of the total assets of the trade or business being conducted by the taxpayer (or any related person). For purposes of this paragraph only, the following rules apply:",
    "(A) The determination of the relative fair market values of the acquired assets and the total assets shall be made as of the last day of the first taxable year in which the taxpayer (or any related person) first uses any of the acquired trade or business assets in its business activity.",
    "(B) Acquired assets that constituted property described in Section 1221(a)(1) of the Internal Revenue Code in the hands of the transferor shall not be treated as assets acquired from an existing trade or business, unless those assets also constitute property described in Section 1221(a)(1) of the Internal Revenue Code in the hands of the acquiring taxpayer (or related person).",
    "(2) In a case in which a taxpayer (or any related person) is engaged in one or more trade or business activities in this state, or has been engaged in one or more trade or business activities in this state within the preceding 36 months (“prior trade or business activity”), and thereafter commences an additional trade or business activity in this state, the additional trade or business activity shall only be treated as a new business if the additional trade or business activity is classified under a different division of the Standard Industrial Classification (SIC) Manual published by the United States Office of Management and Budget, 1987 edition, than are any of the taxpayer’s (or any related person’s) current or prior trade or business activities.",
    "(3) In a case in which a taxpayer, including all related persons, is engaged in trade or business activities wholly outside of this state and the taxpayer first commences doing business in this state (within the meaning of Section 23101) after December 31, 1993 (other than by purchase or other acquisition described in paragraph (1)), the trade or business activity shall be treated as a new business under paragraph (2) of subdivision (e).",
    "(4) In a case in which the legal form under which a trade or business activity is being conducted is changed, the change in form shall be disregarded and the determination of whether the trade or business activity is a new business shall be made by treating the taxpayer as having purchased or otherwise acquired all or any portion of the assets of an existing trade or business under the rules of paragraph (1).",
    "(5) “Related person” shall mean any person that is related to the taxpayer under either Section 267 or 318 of the Internal Revenue Code.",
    "(6) “Acquire” shall include any gift, inheritance, transfer incident to divorce, or any other transfer, whether or not for consideration.",
    "(7) (A) For taxable years beginning on or after January 1, 1997, the term “new business” shall include any taxpayer that is engaged in biopharmaceutical activities or other biotechnology activities that are described in Codes 2833 to 2836, inclusive, of the Standard Industrial Classification (SIC) Manual published by the United States Office of Management and Budget, 1987 edition, and as further amended, and that has not received regulatory approval for any product from the Food and Drug Administration.",
    "(B) For purposes of this paragraph:",
    "(i) “Biopharmaceutical activities” means those activities that use organisms or materials derived from organisms, and their cellular, subcellular, or molecular components, in order to provide pharmaceutical products for human or animal therapeutics and diagnostics. Biopharmaceutical activities make use of living organisms to make commercial products, as opposed to pharmaceutical activities that make use of chemical compounds to produce commercial products.",
    "(ii) “Other biotechnology activities” means activities consisting of the application of recombinant DNA technology to produce commercial products, as well as activities regarding pharmaceutical delivery systems designed to provide a measure of control over the rate, duration, and site of pharmaceutical delivery.",
    "(g) Notwithstanding any provisions of this section to the contrary, a deduction shall be allowed to a “qualified taxpayer” as provided in Sections 17276.2, 17276.5, and 17276.6, as those sections read on November 30, 2014, and Sections 17276.1, 17276.4, and 17276.7.",
    "(h) The Franchise Tax Board may prescribe appropriate regulations to carry out the purposes of this section, including any regulations necessary to prevent the avoidance of the purposes of this section through splitups, shell corporations, partnerships, tiered ownership structures, or otherwise.",
    "(i) The Franchise Tax Board may reclassify any net operating loss carryover determined under either paragraph (2) or (3) of subdivision (b) as a net operating loss carryover under paragraph (1) of subdivision (b) upon a showing that the reclassification is necessary to prevent evasion of the purposes of this section.",
    "(j) Except as otherwise provided, the amendments made by Chapter 107 of the Statutes of 2000 apply to net operating losses for taxable years beginning on or after January 1, 2000."]
  -- CA:24416@RTC24416.202623636
  | .tax24416 =>
    ["Except as provided in Sections 24416.1, 24416.4, and 24416.7, or Sections 24416.2, 24416.5, and 24416.6, as those sections read on November 30, 2014, a net operating loss deduction shall be allowed in computing net income under Section 24341 and shall be determined in accordance with Section 172 of the Internal Revenue Code, except as otherwise provided.",
    "(a) (1) Net operating losses attributable to taxable years beginning before January 1, 1987, shall not be allowed.",
    "(2) A net operating loss shall not be carried forward to any taxable year beginning before January 1, 1987.",
    "(3) The amendments made by Section 13302(a)(1) of the Tax Cuts and Jobs Act, 2017 (Public Law 115-97) and Section 2303(a)(1) of the Coronavirus Aid, Relief, and Economic Security Act (Public Law 116-136) to Section 172(a) of the Internal Revenue Code, relating to the deduction allowed, shall not apply.",
    "(b) (1) Except as provided in paragraphs (3) and (4), the provisions of Section 172(b)(2) of the Internal Revenue Code, relating to amount of carrybacks and carryovers, shall be modified so that the applicable percentage of the entire amount of the net operating loss for any taxable year shall be eligible for carryover to any subsequent taxable year. For purposes of this subdivision, the applicable percentage shall be:",
    "(A) Fifty percent for any taxable year beginning before January 1, 2000.",
    "(B) Fifty-five percent for any taxable year beginning on or after January 1, 2000, and before January 1, 2002.",
    "(C) Sixty percent for any taxable year beginning on or after January 1, 2002, and before January 1, 2004.",
    "(D) One hundred percent for any taxable year beginning on or after January 1, 2004.",
    "(2) Section 172(b)(2)(C) of the Internal Revenue Code shall not apply.",
    "(3) In the case of a taxpayer who has a net operating loss in any taxable year beginning on or after January 1, 1994, and who operates a new business during that taxable year, each of the following shall apply to each loss incurred during the first three taxable years of operating the new business:",
    "(A) If the net operating loss is equal to or less than the net loss from the new business, 100 percent of the net operating loss shall be carried forward as provided in subdivision (e).",
    "(B) If the net operating loss is greater than the net loss from the new business, the net operating loss shall be carried over as follows:",
    "(i) With respect to an amount equal to the net loss from the new business, 100 percent of that amount shall be carried forward as provided in subdivision (e).",
    "(ii) With respect to the portion of the net operating loss that exceeds the net loss from the new business, the applicable percentage of that amount shall be carried forward as provided in subdivision (d).",
    "(C) For purposes of Section 172(b)(2) of the Internal Revenue Code, relating to amount of carrybacks and carryovers, the amount described in clause (ii) of subparagraph (B) shall be absorbed before the amount described in clause (i) of subparagraph (B).",
    "(4) In the case of a taxpayer who has a net operating loss in any taxable year beginning on or after January 1, 1994, and who operates an eligible small business during that taxable year, each of the following apply:",
    "(A) If the net operating loss is equal to or less than the net loss from the eligible small business, 100 percent of the net operating loss shall be carried forward to the taxable years specified in paragraph (1) of subdivision (e).",
    "(B) If the net operating loss is greater than the net loss from the eligible small business, the net operating loss shall be carried over as follows:",
    "(i) With respect to an amount equal to the net loss from the eligible small business, 100 percent of that amount shall be carried forward as provided in subdivision (e).",
    "(ii) With respect to that portion of the net operating loss that exceeds the net loss from the eligible small business, the applicable percentage of that amount shall be carried forward as provided in subdivision (e).",
    "(C) For purposes of Section 172(b)(2) of the Internal Revenue Code, relating to amount of carrybacks and carryovers, the amount described in clause (ii) of subparagraph (B) shall be absorbed before the amount described in clause (i) of subparagraph (B).",
    "(5) In the case of a taxpayer who has a net operating loss in a taxable year beginning on or after January 1, 1994, and who operates a business that qualifies as both a new business and an eligible small business under this section, that business shall be treated as a new business for the first three taxable years of the new business.",
    "(6) In the case of a taxpayer who has a net operating loss in a taxable year beginning on or after January 1, 1994, and who operates more than one business, and more than one of those businesses qualifies as either a new business or an eligible small business under this section, paragraph (2) shall be applied first, except that if there is any remaining portion of the net operating loss after application of clause (i) of subparagraph (B) of paragraph (2), paragraph (3) shall be applied to the remaining portion of the net operating loss as though that remaining portion of the net operating loss constituted the entire net operating loss.",
    "(7) For purposes of this section, “net loss” means the amount of net loss after application of Sections 465 and 469 of the Internal Revenue Code.",
    "(c) For any taxable year in which the taxpayer has in effect a water’s-edge election under Section 25110, the deduction of a net operating loss carryover shall be denied to the extent that the net operating loss carryover was determined by taking into account the income and factors of an affiliated corporation in a combined report whose income and apportionment factors would not have been taken into account if a water’s-edge election under Section 25110 had been in effect for the taxable year in which the loss was incurred.",
    "(d) Section 172(b)(1) of the Internal Revenue Code, relating to years to which the loss may be carried, is modified as follows:",
    "(1) Net operating loss carrybacks shall not be allowed for any net operating losses attributable to taxable years beginning after December 31, 2018, and before January 1, 2013.",
    "(2) A net operating loss attributable to taxable years beginning on or after January 1, 2013, and before January 1, 2019, shall be a net operating loss carryback to each of the two taxable years preceding the taxable year of the loss in lieu of the number of years provided therein.",
    "(A) For a net operating loss attributable to a taxable year beginning on or after January 1, 2013, and before January 1, 2014, the amount of carryback to any taxable year shall not exceed 50 percent of the net operating loss.",
    "(B) For a net operating loss attributable to a taxable year beginning on or after January 1, 2014, and before January 1, 2015, the amount of carryback to any taxable year shall not exceed 75 percent of the net operating loss.",
    "(C) For a net operating loss attributable to a taxable year beginning on or after January 1, 2015, and before January 1, 2019, the amount of carryback to any taxable year shall not exceed 100 percent of the net operating loss.",
    "(3) A net operating loss carryback shall not be carried back to any taxable year beginning before January 1, 2011.",
    "(e) (1) (A) For a net operating loss for any taxable year beginning on or after January 1, 1987, and before January 1, 2000, Section 172(b)(1)(A)(ii) of the Internal Revenue Code shall apply as it read on January 1, 2015, and is modified to substitute “five taxable years” in lieu of “20 years” except as otherwise provided in paragraphs (2), (3), and (4).",
    "(B) For a net operating loss for any income year beginning on or after January 1, 2000, and before January 1, 2008, Section 172(b)(1)(A)(ii)(I) of the Internal Revenue Code is modified to substitute “10 taxable years” in lieu of “20 taxable years.”",
    "(C) Section 172(b)(1)(A) of the Internal Revenue Code shall not apply.",
    "(D) Section 172(b)(1)(D) of the Internal Revenue Code shall not apply.",
    "(2) For any income year beginning before January 1, 2000, in the case of a “new business,” the “five taxable years” referred to in paragraph (1) shall be modified to read as follows:",
    "(A) “Eight taxable years” for a net operating loss attributable to the first taxable year of that new business.",
    "(B) “Seven taxable years” for a net operating loss attributable to the second taxable year of that new business.",
    "(C) “Six taxable years” for a net operating loss attributable to the third taxable year of that new business.",
    "(3) For any carryover of a net operating loss for which a deduction is denied by Section 24416.3, the carryover period specified in this subdivision shall be extended as follows:",
    "(A) By one year for a net operating loss attributable to taxable years beginning in 1991.",
    "(B) By two years for a net operating loss attributable to taxable years beginning prior to January 1, 1991.",
    "(4) The net operating loss attributable to taxable years beginning on or after January 1, 1987, and before January 1, 1994, shall be a net operating loss carryover to each of the 10 taxable years following the year of the loss if it is incurred by a corporation that was either of the following:",
    "(A) Under the jurisdiction of the court in a Title 11 or similar case at any time prior to January 1, 1994. The loss carryover provided in the preceding sentence shall not apply to any loss incurred in an income year after the taxable year during which the corporation is no longer under the jurisdiction of the court in a Title 11 or similar case.",
    "(B) In receipt of assets acquired in a transaction that qualifies as a tax-free reorganization under Section 368(a)(1)(G) of the Internal Revenue Code.",
    "(f) For purposes of this section:",
    "(1) “Eligible small business” means any trade or business that has gross receipts, less returns and allowances, of less than one million dollars ($1,000,000) during the income year.",
    "(2) Except as provided in subdivision (g), “new business” means any trade or business activity that is first commenced in this state on or after January 1, 1994.",
    "(3) “Title 11 or similar case” shall have the same meaning as in Section 368(a)(3) of the Internal Revenue Code.",
    "(4) In the case of any trade or business activity conducted by a partnership or an “S” corporation, paragraphs (1) and (2) shall be applied to the partnership or “S” corporation.",
    "(g) For purposes of this section, in determining whether a trade or business activity qualifies as a new business under paragraph (2) of subdivision (e), the following rules shall apply:",
    "(1) In any case where a taxpayer purchases or otherwise acquires all or any portion of the assets of an existing trade or business (irrespective of the form of entity) that is doing business in this state (within the meaning of Section 23101), the trade or business thereafter conducted by the taxpayer (or any related person) shall not be treated as a new business if the aggregate fair market value of the acquired assets (including real, personal, tangible, and intangible property) used by the taxpayer (or any related person) in the conduct of its trade or business exceeds 20 percent of the aggregate fair market value of the total assets of the trade or business being conducted by the taxpayer (or any related person). For purposes of this paragraph only, the following rules shall apply:",
    "(A) The determination of the relative fair market values of the acquired assets and the total assets shall be made as of the last day of the first taxable year in which the taxpayer (or any related person) first uses any of the acquired trade or business assets in its business activity.",
    "(B) Any acquired assets that constituted property described in Section 1221(a)(1) of the Internal Revenue Code in the hands of the transferor shall not be treated as assets acquired from an existing trade or business, unless those assets also constitute property described in Section 1221(a)(1) of the Internal Revenue Code in the hands of the acquiring taxpayer (or related person).",
    "(2) In any case where a taxpayer (or any related person) is engaged in one or more trade or business activities in this state, or has been engaged in one or more trade or business activities in this state within the preceding 36 months (“prior trade or business activity”), and thereafter commences an additional trade or business activity in this state, the additional trade or business activity shall only be treated as a new business if the additional trade or business activity is classified under a different division of the Standard Industrial Classification (SIC) Manual published by the United States Office of Management and Budget, 1987 edition, than are any of the taxpayer’s (or any related person’s) current or prior trade or business activities.",
    "(3) In a case in which a taxpayer, including all related persons, is engaged in trade or business activities wholly outside of this state and the taxpayer first commences doing business in this state (within the meaning of Section 23101) after December 31, 1993 (other than by purchase or other acquisition described in paragraph (1)), the trade or business activity shall be treated as a new business under paragraph (2) of subdivision (e).",
    "(4) In a case in which the legal form under which a trade or business activity is being conducted is changed, the change in form shall be disregarded and the determination of whether the trade or business activity is a new business shall be made by treating the taxpayer as having purchased or otherwise acquired all or any portion of the assets of an existing trade or business under the rules of paragraph (1).",
    "(5) “Related person” shall mean any person that is related to the taxpayer under either Section 267 or 318 of the Internal Revenue Code.",
    "(6) “Acquire” shall include any transfer, whether or not for consideration.",
    "(7) (A) For taxable years beginning on or after January 1, 1997, the term “new business” shall include any taxpayer that is engaged in biopharmaceutical activities or other biotechnology activities that are described in Codes 2833 to 2836, inclusive, of the Standard Industrial Classification (SIC) Manual published by the United States Office of Management and Budget, 1987 edition, and as further amended, and that has not received regulatory approval for any product from the Food and Drug Administration.",
    "(B) For purposes of this paragraph:",
    "(i) “Biopharmaceutical activities” means those activities that use organisms or materials derived from organisms, and their cellular, subcellular, or molecular components, in order to provide pharmaceutical products for human or animal therapeutics and diagnostics. Biopharmaceutical activities make use of living organisms to make commercial products, as opposed to pharmaceutical activities that make use of chemical compounds to produce commercial products.",
    "(ii) “Other biotechnology activities” means activities consisting of the application of recombinant DNA technology to produce commercial products, as well as activities regarding pharmaceutical delivery systems designed to provide a measure of control over the rate, duration, and site of pharmaceutical delivery.",
    "(h) For purposes of corporations whose net income is determined under Chapter 17 (commencing with Section 25101), Section 25108 applies to each of the following:",
    "(1) The amount of net operating loss incurred in any taxable year that may be carried forward to another taxable year.",
    "(2) The amount of any loss carry forward that may be deducted in any taxable year.",
    "(i) The Franchise Tax Board may prescribe appropriate regulations to carry out the purposes of this section, including any regulations necessary to prevent the avoidance of the purposes of this section through splitups, shell corporations, partnerships, tiered ownership structures, or otherwise.",
    "(j) The Franchise Tax Board may reclassify any net operating loss carryover determined under either paragraph (2) or (3) of subdivision (b) as a net operating loss carryover under paragraph (1) of subdivision (b) upon a showing that the reclassification is necessary to prevent evasion of the purposes of this section.",
    "(k) Except as otherwise provided, the amendments made by Chapter 107 of the Statutes of 2000 apply to net operating losses for taxable years beginning on or after January 1, 2000."]
  -- CA:25108@RTC25108.2000862216
  | .tax25108 =>
    ["(a) For corporations whose income is subject to the provisions of Section 25101 or 25101.15, the net operating loss determined in accordance with Section 172 of the Internal Revenue Code for a particular taxable year shall be the corporation’s “net loss for state purposes” as defined in subdivision (c).",
    "(b) The net operating loss deduction allowed by Sections 24416, 24416.1, and 24416.2, for a taxable year shall be deducted from “net income for state purposes” (as defined in subdivision (c)) for that taxable year.",
    "(c) “Net income (loss) for state purposes” means the sum of the net income or loss of that corporation apportionable to this state and the income or loss allocable to this state as nonbusiness income, as provided by Chapter 17 (commencing with Section 25101)."]
  -- CA:17276.1@RTC17276.1.202623615
  | .tax17276z1 =>
    ["(a) A qualified taxpayer, as defined in Sections 17276.2, 17276.5, and 17276.6, as those sections read on November 30, 2014, and Sections 17276.1, 17276.4, and 17276.7, may elect to take the deduction provided by Section 172 of the Internal Revenue Code, relating to the net operating loss deduction, as modified by Section 17276, with the following exceptions:",
    "(1) Subdivision (a) of Section 17276, relating to years in which allowable losses are sustained, shall not be applicable.",
    "(2) Subdivision (b) of Section 17276, relating to the 50-percent reduction of losses, shall not be applicable.",
    "(b) The election to compute the net operating loss under this section shall be made in a statement attached to the original return, timely filed for the year in which the net operating loss is incurred and shall be irrevocable. In addition to the exceptions specified in subdivision (a), the provisions of Sections 17276.2, 17276.5, and 17276.6, as those sections read on November 30, 2014, or Sections 17276.1, 17276.4, and 17276.7, as appropriate, shall be applicable.",
    "(c) Any carryover of a net operating loss sustained by a qualified taxpayer, as defined in subdivision (a) or (b) of Section 17276.2 as that section read immediately prior to January 1, 1997, shall, if previously elected, continue to be a deduction, as provided in subdivision (a), applied as if the provisions of subdivision (a) or (b) of Section 17276.2, as that section read prior to January 1, 1997, still applied."]
  -- CA:24416.1@RTC24416.1.202623637
  | .tax24416z1 =>
    ["(a) A qualified taxpayer, as defined in Section 24416.4 or 24416.7, or Section 24416.2, 24416.5, or 24416.6, as those sections read on November 30, 2014, may elect to take the deduction provided by Section 172 of the Internal Revenue Code, relating to the net operating loss deduction, as modified by Section 24416, in computing net income under Section 24341, with the following exceptions to Section 24416:",
    "(1) Subdivision (a) of Section 24416, relating to years in which allowable losses are sustained, shall not be applicable.",
    "(2) Subdivision (b) of Section 24416, relating to the 50-percent reduction of losses, shall not be applicable.",
    "(3) The provisions of subparagraphs (B) and (C) of Section 172(b)(1) of the Internal Revenue Code, relating to years to which loss may be carried, shall not apply. To the extent applicable to California law, net operating losses attributable to entities with losses described by Section 172(b)(1)(J) shall be applied in accordance with Section 172(b)(1)(A) and (B) of the Internal Revenue Code.",
    "(b) Corporations whose income is subject to the provisions of Section 25101 or 25101.15 shall make the computations required by Section 25108.",
    "(c) The election to compute the net operating loss under this section shall be made in a statement attached to the original return, timely filed for the year in which the net operating loss is incurred and shall be irrevocable. In addition to the exceptions specified in subdivision (a), Section 24416.4 or 24416.7, as appropriate, or Section 24416.2, 24416.5, or 24416.6, as those sections read on November 30, 2014, as appropriate, shall be applicable.",
    "(d) Any carryover of a net operating loss sustained by a qualified taxpayer, as defined in subdivision (a) or (b) of Section 24416.2 as that section read immediately prior to January 1, 1997, shall, if previously elected, continue to be a deduction, as provided in subdivision (a), applied as if the provisions of subdivision (a) or (b) of Section 24416.2, as that section read prior to January 1, 1997, still applied."]
  -- CA:17276.4@RTC17276.4.202623617
  | .tax17276z4 =>
    ["(a) The term “qualified taxpayer” as used in Section 17276.1 includes a person or entity engaged in the conduct of a trade or business within the Los Angeles Revitalization Zone designated pursuant to Section 7102 of the Government Code. For purposes of this subdivision, all of the following shall apply:",
    "(1) A net operating loss shall not be a net operating loss carryback for any taxable year, and a net operating loss for any taxable year beginning on or after the date the area in which the taxpayer conducts a trade or business is designated the Los Angeles Revitalization Zone shall be a net operating loss carryover to each following taxable year that ends before the Los Angeles Revitalization Zone expiration date or to each of the 15 taxable years following the taxable year of loss, if longer.",
    "(2) “Net operating loss” means the loss determined under Section 172 of the Internal Revenue Code, relating to net operating loss deduction, as modified by Section 17276.1, attributable to the taxpayer’s business activities within the Los Angeles Revitalization Zone (as defined in Section 7102 of the Government Code) prior to the Los Angeles Revitalization Zone expiration date. The attributable loss shall be determined in accordance with Chapter 17 (commencing with Section 25101) of Part 11, modified as follows:",
    "(A) Loss shall be apportioned to the Los Angeles Revitalization Zone by multiplying total loss from the business by a fraction, the numerator of which is the property factor plus the payroll factor, and the denominator of which is 2.",
    "(B) “The Los Angeles Revitalization Zone” shall be substituted for “this state.”",
    "(3) A net operating loss carryover shall be a deduction only with respect to the taxpayer’s business income attributable to the Los Angeles Revitalization Zone (as defined in Section 7102 of the Government Code) determined in accordance with subdivision (c).",
    "(4) If a loss carryover is allowable pursuant to this section for any taxable year after the Los Angeles Revitalization Zone designation has expired, the Los Angeles Revitalization Zone shall be deemed to remain in existence for purposes of computing the limitation set forth in paragraph (2) and allowing a net operating loss deduction.",
    "(5) Attributable income shall be that portion of the taxpayer’s California source business income which is apportioned to the Los Angeles Revitalization Zone. For that purpose, the taxpayer’s business income attributable to sources in this state first shall be determined in accordance with Chapter 17 (commencing with Section 25101) of Part 11. That business income shall be further apportioned to the Los Angeles Revitalization Zone in accordance with Article 2 (commencing with Section 25120) of Chapter 17 of Part 11, modified as follows:",
    "(A) Business income shall be apportioned to the Los Angeles Revitalization Zone by multiplying total California business income of the taxpayer by a fraction, the numerator of which is the property factor plus the payroll factor, and the denominator of which is 2.",
    "(B) The property factor is a fraction, the numerator of which is the average value of the taxpayer’s real and tangible personal property owned or rented and used in the Los Angeles Revitalization Zone during the taxable year and the denominator of which is the average value of all the taxpayer’s real and tangible personal property owned or rented and used in this state during the taxable year.",
    "(C) The payroll factor is a fraction, the numerator of which is the total amount paid by the taxpayer in the Los Angeles Revitalization Zone during the taxable year for compensation, and the denominator of which is the total compensation paid by the taxpayer in this state during the taxable year.",
    "(6) “Los Angeles Revitalization Zone expiration date” means the date the Los Angeles Revitalization Zone designation expires, is repealed, or becomes inoperative pursuant to Section 7102, 7103, or 7104 of the Government Code.",
    "(b) This section shall be inoperative on the first day of the taxable year beginning on or after the determination date, and each taxable year thereafter, with respect to the taxpayer’s business activities within a geographic area that is excluded from the map pursuant to Section 7102 of the Government Code, or an excluded area determined pursuant to Section 7104 of the Government Code. The determination date is the earlier of the first effective date of a determination under subdivision (c) of Section 7102 of the Government Code occurring after December 1, 1994, or the first effective date of an exclusion of an area from the amended Los Angeles Revitalization Zone under Section 7104 of the Government Code. However, if the taxpayer has any unused loss amount as of the date this section becomes inoperative, that unused loss amount may continue to be carried forward as provided in this section.",
    "(c) A taxpayer who qualifies as a “qualified taxpayer” under one or more sections shall, for the taxable year of the net operating loss and any taxable year to which that net operating loss may be carried, designate on the original return filed for each year the section that applies to that taxpayer with respect to that net operating loss. If the taxpayer is eligible to qualify under more than one section, the designation is to be made after taking into account subdivision (d).",
    "(d) If a taxpayer is eligible to qualify under this section and either Section 17276.2, 17276.5, or 17276.6, as those sections read on November 30, 2014, as a “qualified taxpayer,” with respect to a net operating loss in a taxable year, the taxpayer shall designate which section is to apply to the taxpayer.",
    "(e) Notwithstanding Section 17276, the amount of the loss determined under this section or Section 17276.2, 17276.5, or 17276.6, as those sections read on November 30, 2014, shall be the only net operating loss allowed to be carried over from that taxable year and the designation under subdivision (c) shall be included in the election under Section 17276.1.",
    "(f) This section shall cease to be operative on December 1, 1998. However, any unused net operating loss may continue to be carried over to following years as provided in this section."]
  -- CA:24416.4@RTC24416.4.202623639
  | .tax24416z4 =>
    ["(a) The term “qualified taxpayer” as used in Section 24416.1 includes a corporation engaged in the conduct of a trade or business within the Los Angeles Revitalization Zone designated pursuant to Section 7102 of the Government Code. For purposes of this subdivision, all of the following shall apply:",
    "(1) A net operating loss shall not be a net operating loss carryback for any taxable year and, except as provided in subparagraph (B), a net operating loss for any taxable year beginning on or after the date the area in which the taxpayer conducts a trade or business is designated the Los Angeles Revitalization Zone shall be a net operating loss carryover to each following taxable year that ends before the Los Angeles Revitalization Zone expiration date or to each of the 15 taxable years following the taxable year of loss, if longer.",
    "(2) In the case of a financial institution to which Section 585, 586, or 593 of the Internal Revenue Code applies, a net operating loss for any taxable year beginning on or after January 1, 1984, shall be a net operating loss carryover to each of the five years following the taxable year of the loss. Subdivision (b) of Section 24416.1 shall not apply.",
    "(3) “Net operating loss” means the loss determined under Section 172 of the Internal Revenue Code, relating to net operating loss deduction, as modified by Section 24416.1, attributable to the taxpayer’s business activities within the Los Angeles Revitalization Zone (as defined in Section 7102 of the Government Code) prior to the Los Angeles Revitalization Zone expiration date. The attributable loss shall be determined in accordance with Chapter 17 (commencing with Section 25101) of Part 11, modified as follows:",
    "(A) The loss shall be apportioned to the Los Angeles Revitalization Zone by multiplying the loss from the business by a fraction, the numerator of which is the property factor plus the payroll factor, and the denominator of which is 2.",
    "(B) “The Los Angeles Revitalization Zone” shall be substituted for “this state.”",
    "(4) A net operating loss carryover shall be a deduction only with respect to the taxpayer’s business income attributable to the Los Angeles Revitalization Zone (as defined in Section 7102 of the Government Code) determined in accordance with subdivision (c).",
    "(5) If a loss carryover is allowable pursuant to this section for any taxable year after the Los Angeles Revitalization Zone designation has expired, the Los Angeles Revitalization Zone shall be deemed to remain in existence for purposes of computing the limitation set forth in paragraph (2) and allowing a net operating loss deduction.",
    "(6) Attributable income shall be that portion of the taxpayer’s California source business income which is apportioned to the Los Angeles Revitalization Zone. For that purpose, the taxpayer’s business income attributable to sources in this state first shall be determined in accordance with Chapter 17 (commencing with Section 25101). That business income shall be further apportioned to the Los Angeles Revitalization Zone in accordance with Article 2 (commencing with Section 25120) of Chapter 17, modified as follows:",
    "(A) Business income shall be apportioned to the Los Angeles Revitalization Zone by multiplying total California business income of the taxpayer by a fraction, the numerator of which is the property factor plus the payroll factor, and the denominator of which is 2.",
    "(B) The property factor is a fraction, the numerator of which is the average value of the taxpayer’s real and tangible personal property owned or rented and used in the Los Angeles Revitalization Zone during the taxable year and the denominator of which is the average value of all the taxpayer’s real and tangible personal property owned or rented and used in this state during the taxable year.",
    "(C) The payroll factor is a fraction, the numerator of which is the total amount paid by the taxpayer in the Los Angeles Revitalization Zone during the taxable year for compensation, and the denominator of which is the total compensation paid by the taxpayer in this state during the taxable year.",
    "(7) “Los Angeles Revitalization Zone expiration date” means the date the Los Angeles Revitalization Zone designation expires, is repealed, or becomes inoperative pursuant to Section 7102, 7103, or 7104 of the Government Code.",
    "(b) This section shall be inoperative on the first day of the taxable year beginning on or after the determination date, and each taxable year thereafter, with respect to the taxpayer’s business activities within a geographic area that is excluded from the map pursuant to Section 7102 of the Government Code, or an excluded area determined pursuant to Section 7104 of the Government Code. The determination date is the earlier of the first effective date of a determination under subdivision (c) of Section 7102 of the Government Code occurring after December 1, 1994, or the first effective date of an exclusion of an area from the amended Los Angeles Revitalization Zone under Section 7104 of the Government Code. However, if the taxpayer has any unused loss amount as of the date this section becomes inoperative, that unused loss amount may continue to be carried forward as provided in this section.",
    "(c) A taxpayer who qualifies as a “qualified taxpayer” under one or more sections shall, for the taxable year of the net operating loss and any taxable year to which that net operating loss may be carried, designate on the original return filed for each year the section that applies to that taxpayer with respect to that net operating loss. If the taxpayer is eligible to qualify under more than one section, the designation is to be made after taking into account subdivision (d).",
    "(d) If a taxpayer is eligible to qualify under this section and either Section 24416.2, 24416.5, or 24416.6, as those sections read on November 30, 2014, as a “qualified taxpayer,” with respect to a net operating loss in a taxable year, the taxpayer shall designate which section is to apply to the taxpayer.",
    "(e) Notwithstanding Section 24416, the amount of the loss determined under this section or Section 24416.2, 24416.5, or 24416.6, as those sections read on November 30, 2014, shall be the only net operating loss allowed to be carried over from that taxable year and the designation under subdivision (c) shall be included in the election under Section 24416.1.",
    "(f) This section shall cease to be operative on December 1, 1998. However, any unused net operating loss may continue to be carried over to following years as provided in this section."]
  -- CA:17276.7@RTC17276.7.202623618
  | .tax17276z7 =>
    ["(a) The term “qualified taxpayer” as used in Section 17276.1 includes a person or entity that conducts a farming business that is directly affected by Pierce’s disease and its vectors. For purposes of this subdivision, all of the following shall apply:",
    "(1) A net operating loss shall not be a net operating loss carryback to any taxable year, and a net operating loss for any taxable year beginning on or after the date that the area in which the taxpayer conducts a farming business is affected by Pierce’s disease and its vectors shall be a net operating loss carryover to each of the nine taxable years following the taxable year of loss, until used.",
    "(2) For purposes of this subdivision:",
    "(A) “Net operating loss” means the loss determined under Section 172 of the Internal Revenue Code, relating to net operating loss deduction, as modified by Section 17276.1, attributable to the taxpayer’s farming business activities affected by Pierce’s disease and its vectors. That attributable loss shall be determined in accordance with Chapter 17 (commencing with Section 25101) of Part 11, modified for purposes of this subdivision, as follows:",
    "(i) A loss shall be apportioned to the area affected by Pierce’s disease and its vectors by multiplying the total loss from the farming business by a fraction, the numerator of which is the property factor plus the payroll factor, and the denominator of which is two.",
    "(ii) “The area affected by Pierce’s disease and its vectors” shall be substituted for “this state.”",
    "(B) A net operating loss carryover computed under this section shall be allowed as a deduction only with respect to the taxpayer’s farming business income attributable to the area affected by Pierce’s disease and its vectors.",
    "(C) Attributable income is that portion of the taxpayer’s California source farming business income that is apportioned to the area affected by Pierce’s disease and its vectors. For that purpose, that taxpayer’s farming business income attributable to sources in this state first shall be determined in accordance with Chapter 17 (commencing with Section 25101) of Part 11. That farming business income shall be further apportioned to the area affected by Pierce’s disease and its vectors in accordance with Article 2 (commencing with Section 25120) of Chapter 17 of Part 11, modified for purposes of this subdivision as follows:",
    "(i) Farming business income shall be apportioned to the area affected by Pierce’s disease and its vectors by multiplying the total California farming business income of the taxpayer by a fraction, the numerator of which is the property factor plus the payroll factor, and the denominator of which is two. For purposes of this paragraph:",
    "(I) The property factor is a fraction, the numerator of which is the average value of the taxpayer’s real and tangible personal property owned or rented and used in the area affected by Pierce’s disease and its vectors during the taxable year, and the denominator of which is the average value of all the taxpayer’s real and tangible personal property owned or rented and used in this state during the taxable year.",
    "(II) The payroll factor is a fraction, the numerator of which is the total amount paid by the taxpayer in the area affected by Pierce’s disease and its vectors during the taxable year for compensation, and the denominator of which is the total compensation paid by the taxpayer in this state during the taxable year.",
    "(ii) If a loss carryover is allowable pursuant to this section for any taxable year after Pierce’s disease and its vectors have occurred, the area affected by Pierce’s disease and its vectors shall be deemed to remain in existence for purposes of computing the limitation set forth in subparagraph (B) and allowing a net operating loss deduction.",
    "(b) A taxpayer who qualifies as a “qualified taxpayer” under one or more sections shall, for the taxable year of the net operating loss and any taxable year to which that net operating loss may be carried, designate on the original return filed for each year the section that applies to that taxpayer with respect to that net operating loss. If the taxpayer is eligible to qualify under more than one section, the designation is to be made after taking into account subdivision (c).",
    "(c) If a taxpayer is eligible to compute its net operating loss under this section and any of Section 17276.2, 17276.5, or 17276.6, as those sections read on November 30, 2014, or Section 17276.4, as a “qualified taxpayer,” with respect to a net operating loss in a taxable year, the taxpayer shall designate which section is to apply to the taxpayer.",
    "(d) Notwithstanding Section 17276, the amount of the loss determined under this section or Section 17276.2, 17276.5, or 17276.6, as those sections read on November 30, 2014, or Section 17276.4, shall be the only net operating loss allowed to be carried over from that taxable year and the designation under subdivision (b) shall be included in the election under Section 17276.1.",
    "(e) (1) A qualified taxpayer may utilize the net operating loss carryover allowed by this section only if the Department of Food and Agriculture confirms that the taxpayer’s farming business was affected by Pierce’s disease and its vectors during the year for which the qualified taxpayer seeks a deduction under this section.",
    "(2) To make the determination required by this subdivision, the Department of Food and Agriculture shall utilize the definitions in Title 3 of the California Code of Regulations, relating to Pierce’s disease and its vectors.",
    "(3) The Franchise Tax Board shall develop a management agreement with the cooperation of the Department of Food and Agriculture to establish procedures by which the Franchise Tax Board secures the information. This subdivision shall not be construed to require the Department of Food and Agriculture to confirm more than the fact that the taxpayer’s farming business was affected by Pierce’s disease and its vectors during the year for which the qualified taxpayer seeks a deduction.",
    "(f) This section applies to net operating losses attributable to taxable years beginning on or after January 1, 2001, and before January 1, 2003."]
  -- CA:24416.7@RTC24416.7.202623640
  | .tax24416z7 =>
    ["(a) The term “qualified taxpayer” as used in Section 24416.1 includes a corporation that conducts a farming business that is directly affected by Pierce’s disease and its vectors. For purposes of this subdivision, all of the following shall apply:",
    "(1) A net operating loss shall not be a net operating loss carryback to any taxable year, and a net operating loss for any taxable year beginning on or after the date that the area in which the taxpayer conducts a farming business is affected by Pierce’s disease and its vectors shall be a net operating loss carryover to each of the nine taxable years following the taxable year of loss, until used.",
    "(2) For purposes of this subdivision:",
    "(A) “Net operating loss” means the loss determined under Section 172 of the Internal Revenue Code, relating to net operating loss deduction, as modified by Section 24416.1, attributable to the taxpayer’s farming business activities affected by Pierce’s disease and its vectors. That attributable loss shall be determined in accordance with Chapter 17 (commencing with Section 25101) of Part 11, modified for purposes of this subdivision, as follows:",
    "(i) A loss shall be apportioned to the area affected by Pierce’s disease and its vectors by multiplying the total loss from the farming business by a fraction, the numerator of which is the property factor plus the payroll factor, and the denominator of which is two.",
    "(ii) “The area affected by Pierce’s disease and its vectors” shall be substituted for “this state.”",
    "(B) A net operating loss carryover computed under this section shall be allowed as a deduction only with respect to the taxpayer’s farming business income attributable to the area affected by Pierce’s disease and its vectors.",
    "(C) Attributable income is that portion of the taxpayer’s California source farming business income that is apportioned to the area affected by Pierce’s disease and its vectors. For that purpose, that taxpayer’s farming business income attributable to sources in this state first shall be determined in accordance with Chapter 17 (commencing with Section 25101) of Part 11. That farming business income shall be further apportioned to the area affected by Pierce’s disease and its vectors in accordance with Article 2 (commencing with Section 25120) of Chapter 17 of Part 11, modified for purposes of this subdivision as follows:",
    "(i) Farming business income shall be apportioned to the area affected by Pierce’s disease and its vectors by multiplying the total California farming business income of the taxpayer by a fraction, the numerator of which is the property factor plus the payroll factor, and the denominator of which is two. For purposes of this paragraph:",
    "(I) The property factor is a fraction, the numerator of which is the average value of the taxpayer’s real and tangible personal property owned or rented and used in the area affected by Pierce’s disease and its vectors during the taxable year, and the denominator of which is the average value of all the taxpayer’s real and tangible personal property owned or rented and used in this state during the taxable year.",
    "(II) The payroll factor is a fraction, the numerator of which is the total amount paid by the taxpayer in the area affected by Pierce’s disease and its vectors during the taxable year for compensation, and the denominator of which is the total compensation paid by the taxpayer in this state during the taxable year.",
    "(ii) If a loss carryover is allowable pursuant to this section for any taxable year after Pierce’s disease and its vectors occurred, the area affected by Pierce’s disease and its vectors shall be deemed to remain in existence for purposes of computing the limitation set forth in subparagraph (B) and allowing a net operating loss deduction.",
    "(b) A taxpayer who qualifies as a “qualified taxpayer” under one or more sections shall, for the taxable year of the net operating loss and any taxable year to which that net operating loss may be carried, designate on the original return filed for each year the section that applies to that taxpayer with respect to that net operating loss. If the taxpayer is eligible to qualify under more than one section, the designation is to be made after taking into account subdivision (c).",
    "(c) If a taxpayer is eligible to compute its net operating loss under this section and either Section 24416.4, or Section 24416.2, 24416.5, or 24416.6, as those sections read on November 30, 2014, as a “qualified taxpayer,” with respect to a net operating loss in a taxable year, the taxpayer shall designate which section is to apply to the taxpayer.",
    "(d) Notwithstanding Section 24416, the amount of the loss determined under this section, Section 24416.4, or Section 24416.2, 24416.5, or 24416.6, as those sections read on November 30, 2014, shall be the only net operating loss allowed to be carried over from that taxable year and the designation under subdivision (b) shall be included in the election under Section 24416.1.",
    "(e) (1) A qualified taxpayer may utilize the net operating loss carryover allowed by this section only if the Department of Food and Agriculture determines that Pierce’s disease and its vectors caused the net operating loss for which the qualified taxpayer seeks a deduction under this section.",
    "(2) To make the determination required by this subdivision, the Department of Food and Agriculture shall utilize the definitions in Title 3 of the California Code of Regulations, relating to Pierce’s disease and its vectors.",
    "(3) The Department of Food and Agriculture may prescribe regulations necessary to implement this subdivision.",
    "(f) This section applies to net operating losses attributable to taxable years beginning on or after January 1, 2001, and before January 1, 2003."]
  -- CA:17276.3@RTC17276.3.202623616
  | .tax17276z3 =>
    ["(a) Notwithstanding Sections 17276.2, 17276.5, and 17276.6, as those sections read on November 30, 2014, and Sections 17276, 17276.1, 17276.4, and 17276.7, as well as Section 172 of the Internal Revenue Code, relating to net operating loss deduction, no net operating loss deduction shall be allowed for any taxable year beginning on or after January 1, 2002, and before January 1, 2004.",
    "(b) For any carryover of a net operating loss for which a deduction is denied by subdivision (a), the carryover period under Section 172 of the Internal Revenue Code, relating to net operating loss deduction, shall be extended as follows:",
    "(1) By one year, for losses incurred in taxable years beginning on or after January 1, 2002, and before January 1, 2003.",
    "(2) By two years, for losses incurred in taxable years beginning before January 1, 2002."]
  -- CA:24416.3@RTC24416.3.202623638
  | .tax24416z3 =>
    ["(a) Notwithstanding Sections 24416, 24416.1, 24416.4, and 24416.7, or Sections 24416.2, 24416.5, and 24416.6, as those sections read on November 30, 2014, and Section 172 of the Internal Revenue Code, relating to net operating loss deduction, no net operating loss deduction shall be allowed for any taxable year beginning on or after January 1, 2002, and before January 1, 2004.",
    "(b) For any carryover of a net operating loss for which a deduction is denied by subdivision (a), the carryover period under Section 172 of the Internal Revenue Code, relating to net operating loss deduction, shall be extended as follows:",
    "(1) By one year, for losses incurred in taxable years beginning on or after January 1, 2002, and before January 1, 2003.",
    "(2) By two years, for losses incurred in taxable years beginning before January 1, 2002."]
  -- CA:24416.21@RTC24416.21.202623641
  | .tax24416z21 =>
    ["(a) Notwithstanding Sections 24416, 24416.1, 24416.4, and 24416.7, Sections 24416.2, 24416.5, and 24416.6, as those sections read on November 30, 2014, and Section 172 of the Internal Revenue Code, relating to net operating loss deduction, no net operating loss deduction shall be allowed for any taxable year beginning on or after January 1, 2008, and before January 1, 2012.",
    "(b) For any net operating loss or carryover of a net operating loss for which a deduction is denied by subdivision (a), the carryover period under Section 172 of the Internal Revenue Code, relating to net operating loss deduction, shall be extended as follows:",
    "(1) By one year, for losses incurred in taxable years beginning on or after January 1, 2010, and before January 1, 2011.",
    "(2) By two years, for losses incurred in taxable years beginning on or after January 1, 2009, and before January 1, 2010.",
    "(3) By three years, for losses incurred in taxable years beginning on or after January 1, 2008, and before January 1, 2009.",
    "(4) By four years, for losses incurred in taxable years beginning before January 1, 2008.",
    "(c) Notwithstanding subdivision (a), a net operating loss deduction shall be allowed for carryback of a net operating loss attributable to a taxable year beginning on or after January 1, 2013, and before January 1, 2019.",
    "(d) The disallowance of any net operating loss deduction for any taxable year beginning on or after January 1, 2008, and before January 1, 2010, pursuant to subdivision (a) shall not apply to a taxpayer with income subject to tax under this part of less than five hundred thousand dollars ($500,000) for the taxable year.",
    "(e) (1) The disallowance of any net operating loss deduction for any taxable year beginning on or after January 1, 2010, and before January 1, 2012, pursuant to subdivision (a) shall not apply to a taxpayer with preapportioned income of less than three hundred thousand dollars ($300,000) for the taxable year.",
    "(2) For purposes of this subdivision, “preapportioned income” means net income after state adjustments, before the application of the apportionment and allocation provisions of this part.",
    "(3) For taxpayers that are required to be included in a combined report under Section 25101 or authorized to be included in a combined report under Section 25101.15, the amount prescribed in paragraph (1) shall apply to the aggregate amount of preapportioned income for all members included in a combined report.",
    "(f) Notwithstanding subdivision (a), this section shall not apply to a taxpayer that ceased to do business or has a final taxable year ending prior to August 28, 2008, that sold or transferred substantially all of its assets resulting in a gain on sale during a taxable year ending prior to August 28, 2008, for which the gain could be offset with existing net operating loss deductions and the sale or transfer occurred pursuant to a plan of reorganization under Chapter 11 of Title 11 of the United States Code. An amended tax return claiming net operating loss deductions allowed pursuant to this subdivision shall be treated as a timely filed original return.",
    "(g) The Legislature finds and declares that the addition of subdivision (f) to this section by the act adding this subdivision fulfills a statewide public purpose by providing necessary tax relief for a taxpayer that ceased to do business or has a final taxable year ending prior to August 28, 2008, that sold or transferred substantially all of its assets resulting in a gain or sale during a taxable year prior to August 28, 2008, for which the gain could be offset with existing net operating loss deductions and the sale or transfer occurred pursuant to a plan of reorganization under Chapter 11 of Title 11 of the United States Code, in order to ensure that these taxpayers are not permanently denied the net operating loss deduction."]
  -- CA:24416.23@RTC24416.23.2022321
  | .tax24416z23 =>
    ["(a) Notwithstanding Sections 24416, 24416.1, 24416.4, 24416.7, and 24416.22, former Sections 24416.2, 24416.5, 24416.6, and 24416.20, and Section 172 of the Internal Revenue Code, a net operating loss deduction shall not be allowed for any taxable year beginning on or after January 1, 2020, and before January 1, 2022.",
    "(b) For any net operating loss or carryover of a net operating loss for which a deduction is denied by subdivision (a), the carryover period under Section 172 of the Internal Revenue Code shall be extended as follows:",
    "(1) By one year, for losses incurred in taxable years beginning on or after January 1, 2021, and before January 1, 2022.",
    "(2) By two years, for losses incurred in taxable years beginning on or after January 1, 2020, and before January 1, 2021.",
    "(3) By three years, for losses incurred in taxable years beginning before January 1, 2020.",
    "(c) The disallowance of any net operating loss deduction for any taxable year beginning on or after January 1, 2020, and before January 1, 2022, pursuant to subdivision (a) shall not apply to a taxpayer with income subject to tax under this part of less than one million dollars ($1,000,000) for the taxable year.",
    "(d) The amendments made to this section by the act adding this subdivision shall be operative for taxable years beginning on or after January 1, 2022."]
  -- CA:24416.24@RTC24416.24.20244213
  | .tax24416z24 =>
    ["(a) Notwithstanding Sections 24416, 24416.1, 24416.4, 24416.7, and 24416.22, former Sections 24416.2, 24416.5, 24416.6, and 24416.20, and Section 172 of the Internal Revenue Code, a net operating loss deduction shall not be allowed for any taxable year beginning on or after January 1, 2024, and before January 1, 2027.",
    "(b) For any net operating loss or carryover of a net operating loss for which a deduction is denied by subdivision (a), the carryover period under Section 172 of the Internal Revenue Code shall be extended as follows:",
    "(1) By one year, for losses incurred in taxable years beginning on or after January 1, 2025, and before January 1, 2026.",
    "(2) By two years, for losses incurred in taxable years beginning on or after January 1, 2024, and before January 1, 2025.",
    "(3) By three years, for losses incurred in taxable years beginning before January 1, 2024.",
    "(c) The disallowance of any net operating loss deduction for any taxable year beginning on or after January 1, 2024, and before January 1, 2027, pursuant to subdivision (a) shall not apply to a taxpayer with income subject to tax under this part of less than one million dollars ($1,000,000) for the taxable year.",
    "(d) (1) For taxable years beginning on or after January 1, 2025, and before January 1, 2026, this section shall not apply if, by May 14, 2025, the Director of Finance determines that General Fund money over the multiyear forecast is sufficient without the revenue impact of the net operating loss suspension and credit limitation, and pursuant to legislation in the annual Budget Act to not apply this section of law.",
    "(2) For taxable years beginning on or after January 1, 2026, and before January 1, 2027, this section shall not apply if, by May 14, 2026, the Director of Finance determines that General Fund money over the multiyear forecast is sufficient without the revenue impact of the net operating loss suspension and credit limitation, and pursuant to legislation in the annual Budget Act to not apply this section of law."]
  -- CA:23003@RTC23003.1949557
  | .tax23003 =>
    ["A reference made in this part by number without further identification:",
    "(a) To a division, is a reference to that division of this code.",
    "(b) To a part, is a reference to that part in this division.",
    "(c) To a chapter, is a reference to that chapter in which it is made.",
    "(d) To an article, is a reference to that article in the chapter in which it is made."]
  -- CA:23031@RTC23031.1984193116
  | .tax23031 =>
    ["“Franchise Tax Board” means the Franchise Tax Board described in Part 10 (commencing with Section 15700) of Division 3 of Title 2 of the Government Code.",
    "“Board” means the State Board of Equalization."]
  -- CA:23038@RTC23038.20143252
  | .tax23038 =>
    ["(a) “Corporation” includes every corporation except corporations expressly exempt from the tax by this part or the Constitution of this state.",
    "(b) (1) For the purposes of the tax imposed under Chapter 3 (commencing with Section 23501), “corporation” also includes associations (including nonprofit associations that perform services, borrow money or own property), other than banking associations, and Massachusetts or business trusts. For the purposes of this part, a Massachusetts or business trust includes every business organization consisting essentially of an arrangement whereby property is conveyed to one, or more than one, trustee for purposes other than the mere conservation of assets, collecting and disbursing of fixed or periodic income, or the securing of an obligation. This paragraph shall apply for income or taxable years beginning before January 1, 1997.",
    "(2) (A) For the purposes of the tax imposed under Chapter 3 (commencing with Section 23501), “corporation” also includes associations (other than banking associations but including nonprofit associations that perform services, borrow money or own property), business trusts, and other business entities classified as associations.",
    "(B) (i) For purposes of the preceding subparagraph, the classification of a business entity (including a business trust) as an association taxable as a corporation (under Chapter 3 (commencing with Section 23501)) shall be determined under regulations of the Franchise Tax Board, that shall be consistent with federal regulations as in effect May 1, 2014, that classify a business entity as a partnership or an association taxable as a corporation or disregard the separate existence of certain business entities for tax purposes.",
    "(ii) The classification of an eligible business entity as a partnership or an association taxable as a corporation for purposes of this part, Part 10 (commencing with Section 17001), and Part 10.2 (commencing with Section 18401) shall be the same as the classification of the entity for federal tax purposes.",
    "(iii) If the separate existence of an eligible business entity is disregarded for federal tax purposes, the separate existence of that business entity shall be disregarded for purposes of this part, Part 10 (commencing with Section 17001), and Part 10.2 (commencing with Section 18401), other than Section 17941 (relating to the tax of a limited liability company), Section 17942 (relating to the fee of a limited liability company), Section 18633.5 (relating to the return of a limited liability company), and Sections 17039 and 23036 (relating to tax credits).",
    "(C) Notwithstanding clauses (ii) and (iii) of subparagraph (B), an eligible business entity that, for any income year beginning within the 60-month period preceding January 1, 1997, was properly classified as an association taxable as a corporation for California tax purposes shall continue to be an association taxable as a corporation until it elects, under regulations issued pursuant to subparagraph (B), to be classified or disregarded the same as the entity is classified or disregarded for federal tax purposes. The preceding sentence shall not apply to any entity that, during the 60-month period preceding January 1, 1997, was not doing business in this state, did not derive income from sources within this state, and had no owner who was a resident of this state.",
    "(D) This paragraph shall apply for income or taxable years beginning on and after January 1, 1997.",
    "(c) In addition to the above, for purposes of the tax imposed under Chapter 2 (commencing with Section 23101) for the purpose of exercising its franchise within this state, “corporation” also includes any limited liability company that is classified as an association for California tax purposes.",
    "(d) “Corporation” includes any “corporation” operated by any receiver, liquidator, referee, trustee or other officers or agents appointed by any court, or an assignee for the benefit of creditors.",
    "“Corporation” includes any professional corporation incorporated pursuant to Part 4 (commencing with Section 13400) of Division 3 of Title 1 of the Corporations Code.",
    "(e) Notwithstanding the above, “corporation” also includes a trust organized and operated exclusively for purposes contained in Section 23701d.",
    "(f) No provision of the act adding this subdivision shall be construed to alter existing law with respect to the civil liability of a limited liability company or its members."]
  -- CA:23038.5@RTC23038.5.20023534
  | .tax23038z5 =>
    ["(a) Section 7704 of the Internal Revenue Code, relating to certain publicly traded partnerships treated as corporations, shall apply, except as otherwise provided.",
    "(b) (1) Section 7704(a) of the Internal Revenue Code shall not apply to an electing 1987 partnership.",
    "(2) For purposes of this subdivision, the term “electing 1987 partnership” means any publicly traded partnership if all of the following apply:",
    "(A) The partnership is an existing partnership (as defined in Section 10211(c)(2) of the Revenue Reconciliation Act of 1987).",
    "(B) Section 7704(a) of the Internal Revenue Code has not applied (and without regard to Section 7704(c)(1) of the Internal Revenue Code would not have applied) to that partnership for all prior taxable years beginning after December 31, 1987, and before January 1, 1998.",
    "(C) (i) The partnership has made the election under Section 7704(g)(2)(C) of the Internal Revenue Code for federal tax purposes.",
    "(ii) The election for federal tax purposes described in clause (i) shall be treated as a binding election and a separate election for state tax purposes shall not be allowed under paragraph (3) of subdivision (e) of Section 23051.5.",
    "(iii) The election for federal tax purposes described in clause (i) shall be treated as a binding consent to the application of the tax imposed under paragraph (3) and a separate election for state tax purposes shall not be allowed under paragraph (3) of subdivision (e) of Section 23051.5.",
    "(D) A partnership that, but for this subparagraph, would be treated as an electing 1987 partnership shall cease to be so treated (and the election under subparagraph (C) shall cease to be in effect) as of the first day after December 31, 1997, that the partnership is no longer treated as an electing 1987 partnership for federal tax purposes (and the election under Section 7704(g)(2)(C) of the Internal Revenue Code ceases to be in effect for federal tax purposes).",
    "(3) (A) There is hereby imposed for each taxable year beginning on or after January 1, 1998, on the gross income of each electing 1987 partnership a tax equal to 1 percent of that partnership’s gross income from all sources reportable to this state, taking into account Section 25101 and any election under Section 25110, attributable to the active conduct of trades and businesses by the partnership.",
    "(B) The tax shall be due and payable on the date the return of the partnership is required to be filed under Section 18633 and shall be paid by the partnership. The tax shall be paid, collected, and refunded in the same manner as other taxes imposed by this part on corporations, and shall be subject to interest and applicable penalties. Section 19147 shall be applied to the partnership with respect to the tax imposed by this paragraph in the same manner as if references in that section to the taxable income were references to gross income referred to in subparagraph (A).",
    "(C) For purposes of this paragraph, if a partnership is a partner in another partnership, the gross income referred to in subparagraph (A) shall include the partnership’s distributive share of the gross income of the other partnership from all sources reportable to this state, taking into account Section 25101 and any election under Section 25110, attributable to the active conduct of trades and businesses of that other partnership. A similar rule shall apply in the case of lower-tiered partnerships.",
    "(D) The tax imposed by this paragraph shall be treated as imposed by this part other than for purposes of determining the amount of any credit allowable under this part.",
    "(4) The provisions of this subdivision shall apply to the taxable year for which the election described in clause (i) of subparagraph (C) of paragraph (2) is made for federal purposes and all subsequent taxable years unless revoked by the partnership for federal purposes. Any revocation made for federal purposes shall be treated as a binding revocation under this part, but, once so revoked, may not be reinstated and a separate revocation for state purposes shall not be allowed under paragraph (3) of subdivision (e) of Section 23051.5.",
    "(c) The amendment made to this section by the act adding this subdivision shall apply to taxable years beginning on or after January 1, 1998."]
  -- CA:23040.1@RTC23040.1.200154323
  | .tax23040z1 =>
    ["(a) Notwithstanding Sections 23040 and 25101, income derived from or attributable to sources within this state shall not include:",
    "(1) The distributive share of interest, dividends, and gains from the sale or exchange of qualifying investment securities derived by a corporation that is a partner in a partnership that qualifies as an investment partnership under Section 17955, whether or not the partnership has a usual place of business in this state, if the income from the partnership is the corporation’s only income derived from or attributable to sources within this state.",
    "(2) Income, gain, or loss from stocks or securities received by an alien corporation whose sole activities in this state involve trading in those stocks or securities for the corporation’s own account within the meaning of Section 864(b)(2)(A)(ii) of the Internal Revenue Code, whether the trading is done by the corporation or its employees or through a resident broker, commission agent, custodian, or other agent, and whether or not any employee or agent has discretionary authority to make decisions in effecting the transactions. This paragraph does not apply to a dealer in stocks or securities.",
    "(b) (1) Paragraph (1) of subdivision (a) shall not apply to a corporation that participates in the management of the investment activities of the investment partnership or that is engaged in a unitary business with another corporation or partnership that participates in the management of the investment activities of the partnership or has income derived from or attributable to sources within this state other than income described in paragraph (1) of subdivision (a).",
    "(2) Paragraph (2) of subdivision (a) does not apply to an alien corporation that itself has, or that is engaged in a unitary business with another corporation that has, income derived from or attributable to sources within this state other than income described in paragraph (2) of subdivision (a).",
    "(c) An alien corporation (other than a dealer in stocks or securities) trading in stocks or securities for its own account, as described in paragraph (2) of subdivision (a), is not doing business in this state for purposes of Chapter 2 of this part.",
    "(d) For purposes of this section:",
    "(1) “Alien corporation” means a corporation organized under the laws of a country, or any political subdivision thereof, other than the United States.",
    "(2) “Dealer in stocks or securities” means a dealer in stocks or securities for purposes of Section 864(b)(2)(A)(ii) of the Internal Revenue Code.",
    "(3) “Investment partnership” means a partnership that meets both of the following requirements:",
    "(A) No less than 90 percent of the partnership’s cost of its total assets consist of qualifying investment securities, deposits at banks or other financial institutions, and office space and equipment reasonably necessary to carry on its activities as an investment partnership.",
    "(B) No less than 90 percent of its gross income consists of interest, dividends, and gains from the sale or exchange of qualifying investment securities.",
    "(4) (A) “Qualifying investment securities” include all of the following:",
    "(i) Common stock, including preferred or debt securities convertible into common stock, and preferred stock.",
    "(ii) Bonds, debentures, and other debt securities.",
    "(iii) Foreign and domestic currency deposits or equivalents and securities convertible into foreign securities.",
    "(iv) Mortgage- or asset-backed securities secured by federal, state, or local governmental agencies.",
    "(v) Repurchase agreements and loan participations.",
    "(vi) Foreign currency exchange contracts and forward and futures contracts on foreign currencies.",
    "(vii) Stock and bond index securities and futures contracts, and other similar financial securities and futures contracts on those securities.",
    "(viii) Options for the purchase or sale of any of the securities, currencies, contracts, or financial instruments described in clauses (i) to (vii), inclusive.",
    "(ix) Regulated futures contracts.",
    "(B) “Qualifying investment securities” does not include an interest in a partnership unless that partnership is itself an investment partnership.",
    "(5) “Stocks or securities” has the same meaning as applies to that phrase as used in Section 864(b)(2)(A)(ii) of the Internal Revenue Code.",
    "(e) The amendments made to this section by the act adding this subdivision shall apply to taxable years beginning on or after January 1, 1999."]
  -- CA:23041@RTC23041.20036336
  | .tax23041 =>
    ["“Taxable year” means:",
    "(a) For the purposes of the tax imposed under Chapter 2 (commencing with Section 23101), the calendar year, or the fiscal year for which the tax is payable.",
    "(b) For the purposes of the tax imposed under Chapter 1.5 (commencing with Section 23081), Chapter 3 (commencing with Section 23501), or Chapter 4 (commencing with Section 23701), the calendar year or the fiscal year upon the basis of which the net income is computed.",
    "(c) For purposes of the tax imposed under Chapter 2.5 (commencing with Section 23400), (1) in the case of a taxpayer subject to the tax imposed under Chapter 2 (commencing with Section 23101), the calendar year or the fiscal year for which the tax is payable and (2) in the case of a taxpayer subject to the tax imposed under Chapter 3 (commencing with Section 23501) or Chapter 4 (commencing with Section 23701), the calendar or fiscal year upon the basis of which the net income is computed.",
    "(d) For the purpose of the taxes imposed under this part, a period of 12 months or less.",
    "(e) When referring to a calendar or fiscal year beginning before January 1, 2000, upon the basis of which the net income is computed, the term “taxable year” shall mean “income year,” as defined in subdivision (a) of Section 23042."]
  -- CA:23042@RTC23042.200086242
  | .tax23042 =>
    ["(a) For taxable years beginning prior to January 1, 2000, and the first taxable year beginning on or after January 1, 2000, “income year” means:",
    "(1) For the purposes of the tax imposed under Chapter 2 (commencing with Section 23101), the calendar year or the fiscal year upon the basis of which the net income is computed. “Income year” means, for the purposes of the tax imposed under Chapter 2 (commencing with Section 23101), in the case of a return made for a fractional part of a year, the period for which such return is made.",
    "(2) For the purposes of the tax imposed under Chapter 1.5 (commencing with Section 23081), Chapter 3 (commencing with Section 23501), or Chapter 4 (commencing with Section 23701), wherever “income year” is used throughout this part, it means “taxable year” as that term is defined in Section 23041 for the purposes of the tax imposed under Chapter 1.5 (commencing with Section 23081), Chapter 3 (commencing with Section 23501), or Chapter 4 (commencing with Section 23701).",
    "(3) For purposes of the tax imposed under Chapter 2.5 (commencing with Section 23400), the same as defined in subdivision (a) with respect to a taxpayer subject to the tax imposed under Chapter 2 (commencing with Section 23101) and the same as defined in subdivision (b) with respect to a taxpayer subject to the tax imposed under Chapter 3 (commencing with Section 23501) or Chapter 4 (commencing with Section 23701).",
    "(b) For taxable years (other than the first taxable year) beginning on or after January 1, 2000, the term “income year” shall have the same meaning as the term “taxable year” (as defined by Section 23041)."]
  -- CA:23045@RTC23045.20101455
  | .tax23045 =>
    ["For purposes of this part:",
    "(a) Section 7702 of the Internal Revenue Code, relating to life insurance contract defined, shall apply, except as otherwise provided.",
    "(b) Section 7702A of the Internal Revenue Code, relating to modified endowment contract defined, shall apply, except as otherwise provided.",
    "(c) (1) Section 7702B of the Internal Revenue Code, relating to treatment of qualified long-term care insurance, shall apply, except as otherwise provided.",
    "(2) The amendments made by Section 844 of the Pension Protection Act of 2006 (Public Law 109-280) to Section 7702B of the Internal Revenue Code shall not apply."]
  -- CA:23045.6@RTC23045.6.2020386
  | .tax23045z6 =>
    ["(a) For the purposes of this part, except as otherwise provided, the determination of whether an individual is an employee shall be governed by of Article 1.5 (commencing with Section 2775) of Chapter 2 of Division 3 of the Labor Code.",
    "(b) Section 7701(a)(20) of the Internal Revenue Code, relating to the definition of “employee,” shall apply, except as otherwise provided."]
  -- CA:23046.5@RTC23046.5.20101456
  | .tax23046z5 =>
    ["(a) Section 7701(n) of the Internal Revenue Code, relating to convention or association of churches, shall apply, except as otherwise provided.",
    "(b) The phrase “this part” shall be substituted for “this title” in Section 7701(n) of the Internal Revenue Code."]
  -- CA:23051.5@RTC23051.5.202623633
  | .tax23051z5 =>
    ["(a) (1) Unless otherwise specifically provided, the terms “Internal Revenue Code,” “Internal Revenue Code of 1954,” or “Internal Revenue Code of 1986,” for purposes of this part, mean Title 26 of the United States Code, including all amendments thereto, as enacted on the specified date for the applicable taxable year as defined in paragraph (1) of subdivision (a) of Section 17024.5.",
    "(2) (A) Unless otherwise specifically provided, for federal laws enacted on or after January 1, 1987, and on or before the specified date for the taxable year, uncodified provisions that relate to provisions of the Internal Revenue Code that are incorporated for purposes of this part, shall be applicable to the same taxable years as the incorporated provisions.",
    "(B) In the case where Section 901 of the Economic Growth and Tax Relief Act of 2001 (Public Law 107-16) applies to any provision of the Internal Revenue Code that is incorporated for purposes of this part, Section 901 of the Economic Growth and Tax Relief Act of 2001 (Public Law 107-16) shall apply for purposes of this part in the same manner and to the same taxable years as it applies for federal income tax purposes.",
    "(3) Subtitle G (Tax Technical Corrections) and Part I of Subtitle H (Repeal of Expired or Obsolete Provisions) of the Revenue Reconciliation Act of 1990 (Public Law 101-508) modified numerous provisions of the Internal Revenue Code and provisions of prior federal acts, some of which are incorporated by reference into this part. Unless otherwise provided, the provisions described in the preceding sentence, to the extent that they modify provisions that are incorporated into this part, are declaratory of existing law and shall be applied in the same manner and for the same periods as specified in the Revenue Reconciliation Act of 1990.",
    "(b) Unless otherwise specifically provided, when applying the Internal Revenue Code for purposes of this part, a reference to any of the following is not applicable for purposes of this part:",
    "(1) Domestic International Sales Corporations (DISC), as defined in Section 992(a) of the Internal Revenue Code.",
    "(2) Foreign Sales Corporations (FSC), as defined in Section 922(a) of the Internal Revenue Code.",
    "(3) A personal holding company, as defined in Section 542 of the Internal Revenue Code.",
    "(4) A foreign personal holding company, as defined in Section 552 of the Internal Revenue Code.",
    "(5) A foreign trust as defined in Section 679 of the Internal Revenue Code.",
    "(6) Foreign income taxes and foreign income tax credits.",
    "(7) Federal tax credits and carryovers of federal tax credits.",
    "(c) (1) The provisions contained in Sections 41 to 44, inclusive, and Section 172 of the Tax Reform Act of 1984 (Public Law 98-369), relating to treatment of debt instruments, is not applicable for taxable years beginning before January 1, 1987.",
    "(2) The provisions contained in Public Law 99-121, relating to the treatment of debt instruments, is not applicable for taxable years beginning before January 1, 1987.",
    "(3) For taxable years beginning on and after January 1, 1987, the provisions referred to by paragraphs (1) and (2) shall be applicable for purposes of this part in the same manner and with respect to the same obligations as the federal provisions, except as otherwise provided in this part.",
    "(d) When applying the Internal Revenue Code for purposes of this part, regulations promulgated in final form or issued as temporary regulations by “the secretary” shall be applicable as regulations issued under this part to the extent that they do not conflict with this part or with regulations issued by the Franchise Tax Board.",
    "(e) Whenever this part allows a taxpayer to make an election, the following rules shall apply:",
    "(1) A proper election filed with the Internal Revenue Service in accordance with the Internal Revenue Code or regulations issued by “the secretary” shall be deemed to be a proper election for purposes of this part, unless otherwise expressly provided in this part or in regulations issued by the Franchise Tax Board.",
    "(2) A copy of that election shall be furnished to the Franchise Tax Board upon request.",
    "(3) (A) Except as provided in subparagraph (B), in order to obtain treatment other than that elected for federal purposes, a separate election shall be filed with the Franchise Tax Board at the time and in the manner that may be required by the Franchise Tax Board.",
    "(B) (i) If a taxpayer makes a proper election for federal income tax purposes prior to the time that taxpayer becomes subject to the tax imposed under this part or Part 10 (commencing with Section 17001), that taxpayer is deemed to have made the same election for purposes of the tax imposed by this part, Part 10 (commencing with Section 17001), and Part 10.2 (commencing with Section 18401), as applicable, and that taxpayer may not make a separate election for California tax purposes unless that separate election is expressly authorized by this part, Part 10 (commencing with Section 17001), or Part 10.2 (commencing with Section 18401), or by regulations issued by the Franchise Tax Board.",
    "(ii) If a taxpayer has not made a proper election for federal income tax purposes prior to the time that taxpayer becomes subject to tax under this part or Part 10 (commencing with Section 17001), that taxpayer may not make a separate California election for purposes of this part, Part 10 (commencing with Section 17001), or Part 10.2 (commencing with Section 18401), unless that separate election is expressly authorized by this part, Part 10 (commencing with Section 17001), Part 10.2 (commencing with Section 18401), or by regulations issued by the Franchise Tax Board.",
    "(iii) This subparagraph applies only to the extent that the provisions of the Internal Revenue Code or regulations issued by “the secretary” authorizing an election for federal income tax purposes apply for purposes of this part, Part 10 (commencing with Section 17001), or Part 10.2 (commencing with Section 18401).",
    "(f) Whenever this part allows or requires a taxpayer to file an application or seek consent, the rules set forth in subdivision (e) shall apply to that application or consent.",
    "(g) When applying the Internal Revenue Code for purposes of determining the statute of limitations under this part, any reference to a period of three years shall be modified to read four years for purposes of this part.",
    "(h) When applying, for purposes of this part, any section of the Internal Revenue Code or any applicable regulation thereunder, all of the following shall apply:",
    "(1) For purposes of Chapter 2 (commencing with Section 23101), Chapter 2.5 (commencing with Section 23400), and Chapter 3 (commencing with Section 23501), the term “taxable income” shall mean “net income.”",
    "(2) For purposes of Article 2 (commencing with Section 23731) of Chapter 4, the term “taxable income” shall mean “unrelated business taxable income,” as defined by Section 23732.",
    "(3) Any reference to “subtitle,” “Chapter 1,” or “chapter” shall mean this part.",
    "(4) The provisions of Section 7806 of the Internal Revenue Code, relating to construction of title, shall apply.",
    "(5) Any provision of the Internal Revenue Code that becomes operative on or after the specified date for that taxable year shall become operative on the same date for purposes of this part.",
    "(6) Any provision of the Internal Revenue Code that becomes inoperative on or after the specified date for that taxable year shall become inoperative on the same date for purposes of this part.",
    "(7) Due account shall be made for differences in federal and state terminology, effective dates, substitution of “Franchise Tax Board” for “secretary” when appropriate, and other obvious differences.",
    "(8) Any provision of the Internal Revenue Code that refers to a “corporation” shall, when applicable for purposes of this part, include a “bank,” as defined by Section 23039.",
    "(9) Except as otherwise provided, any reference to Section 501 of the Internal Revenue Code shall be interpreted to also refer to Section 23701.",
    "(i) Any reference to a specific provision of the Internal Revenue Code shall include modifications of that provision, if any, in this part."]
  -- CA:23051.7@RTC23051.7.200154324
  | .tax23051z7 =>
    ["(a) The enactment of the act adding this section to the code shall not deprive any taxpayer of any carryover of a credit, excess contribution, or loss to which that taxpayer was entitled under this part, including all amendments enacted prior to January 1, 1987.",
    "(b) The carryover of the credit, excess contribution, or loss shall be allowed to be carried forward under the act adding this section to the code for the same period of time as the taxpayer would have been entitled to carry that item forward under prior law.",
    "(c) For purposes of applying the provisions of the act adding this section to the code, the basis or recomputed basis of any asset acquired prior to January 1, 1987, shall be determined under the law at the time the asset was acquired and any adjustments to basis shall be computed as follows:",
    "(1) Any adjustments to basis for income years beginning prior to January 1, 1987, shall be computed under applicable provisions of this part, including all amendments enacted prior to January 1, 1987; and",
    "(2) Any adjustments to basis for taxable years beginning on or after January 1, 1987, shall be computed under the applicable provisions of the act adding this section to the code.",
    "(d) For income years beginning on or after January 1, 1987, and before January 1, 1988, references in this part to “alternative minimum tax” shall be deemed to be references to the “tax on preference income.”"]
  -- CA:23058@RTC23058.200086244
  | .tax23058 =>
    ["Unless otherwise specifically provided therein, the provisions of any act:",
    "(a) That affect the imposition or computation of tax, penalties, or the allowance of credits against the tax, shall be applied to taxable years beginning on or after January 1 of the year in which the act takes effect.",
    "(b) That otherwise affect the provisions of this part shall be applied on and after the date the act takes effect."]
  -- CA:23060@RTC23060.2006538625
  | .tax23060 =>
    ["Provisions in other codes or General Law Statutes that are related to this part include all of the following:",
    "(a) Chapter 20.6 (commencing with Section 9891) of Division 3 of the Business and Professions Code, relating to tax preparers.",
    "(b) Sections 1502, 2204 to 2206, inclusive, 6210, 6810, 8210, and 8810 of the Corporations Code, relating to the corporation officer statement penalty.",
    "(c) Section 2104 of the Corporations Code, that prevents the application of any provision of this part against any foreign lending institution whose activities in this state are limited to those described in subdivision (d) of Section 191 of the Corporations Code.",
    "(d) Sections 15700 to 15702.1, inclusive, of the Government Code, relating to the Franchise Tax Board.",
    "(e) Part 10 (commencing with Section 17001), relating to the Personal Income Tax Law.",
    "(f) Part 10.2 (commencing with Section 18401), relating to the Administration of Franchise and Income Taxes.",
    "(g) Part 10.7 (commencing with Section 21001), relating to the Taxpayers’ Bill of Rights.",
    "(h) Part 18 (commencing with Section 38001), relating to the Multistate Tax Compact."]
  -- CA:23301@RTC23301.202480121
  | .tax23301 =>
    ["Except for the purposes of filing an application for exempt status or amending the articles of incorporation or organization as necessary either to perfect that application or to set forth a new name, the powers, rights, and privileges of a domestic taxpayer may be suspended, and the exercise of the powers, rights, and privileges of a foreign taxpayer in this state may be forfeited, if any of the following conditions occur:",
    "(a) If any tax, penalty, or interest, or any portion thereof, that is due and payable under Chapter 4 (commencing with Section 19001) of Part 10.2, or under this part, either at the time the return is required to be filed or on or before the 15th day of the 9th month following the close of the taxable year, is not paid on or before 6 p.m. on the last day of the 12th month after the close of the taxable year.",
    "(b) If any tax, penalty, or interest, or any portion thereof, due and payable under Chapter 4 (commencing with Section 19001) of Part 10.2, or under this part, upon notice and demand from the Franchise Tax Board, is not paid on or before 6 p.m. on the last day of the 11th month following the due date of the tax.",
    "(c) If any liability, or any portion thereof, which is due and payable under Article 7 (commencing with Section 19131) of Chapter 4 of Part 10.2, is not paid on or before 6 p.m. on the last day of the 11th month following the date that the tax liability is due and payable."]
  -- CA:23302@RTC23302.20232095
  | .tax23302 =>
    ["(a) Forfeiture or suspension of a taxpayer’s powers, rights, and privileges pursuant to Section 23301, 23301.5, or 23775 shall occur and become effective only as expressly provided in this section in conjunction with Section 21020, which requires notice prior to the suspension of a taxpayer’s powers, rights, and privileges.",
    "(b) The notice requirements of Section 21020 shall also apply to any forfeiture of a taxpayer’s powers, rights, and privileges pursuant to Section 23301, 23301.5, or 23775 and to any voidability pursuant to subdivision (d) of Section 23304.1.",
    "(c) The Franchise Tax Board shall transmit the names of taxpayers to the Secretary of State as to which the suspension or forfeiture provisions of Section 23301, 23301.5, or 23775 are or become applicable, and the suspension or forfeiture therein provided for shall thereupon become effective. The certificate of the Secretary of State shall be prima facie evidence of the suspension or forfeiture.",
    "(d) If a taxpayer’s powers, rights, and privileges are forfeited or suspended pursuant to Section 23301, 23301.5, or 23775, without limiting any other consequences of such forfeiture or suspension, the taxpayer shall not be entitled to sell, transfer, or exchange real property in California during the period of forfeiture or suspension."]
  -- CA:23304.1@RTC23304.1.20143253
  | .tax23304z1 =>
    ["(a) Every contract made in this state by a taxpayer during the time that the taxpayer’s powers, rights, and privileges are suspended or forfeited pursuant to Section 23301, 23301.5, or 23775 shall, subject to Section 23304.5, be voidable at the request of any party to the contract other than the taxpayer.",
    "(b) If a foreign taxpayer that neither is qualified to do business nor has an account number from the Franchise Tax Board, fails to file a tax return required under this part, any contract made in this state by that taxpayer during the applicable period specified in subdivision (c) shall, subject to Section 23304.5, be voidable at the request of any party to the contract other than the taxpayer.",
    "(c) (1) For purposes of subdivision (b), the applicable period shall be the period beginning on January 1, 1991, or the first day of the taxable year for which the taxpayer has failed to file a return, whichever is later, and ending on the earlier of the date the taxpayer qualified to do business in this state or the date the taxpayer obtained an account number from the Franchise Tax Board.",
    "(2) With regard to a limited liability company, the applicable period shall be the period beginning on January 1, 2014, or the first day of the taxable year for which the taxpayer has failed to file a return, whichever is later, and ending on the earlier of the date the taxpayer qualified to do business in this state or on the date the taxpayer obtained an account number from the Franchise Tax Board.",
    "(d) If a taxpayer fails to file a tax return required under this part, to pay any tax or other amount owing to the Franchise Tax Board under this part or to file any statement or return required under Section 23772 or 23774, within 60 days after the Franchise Tax Board mails a written demand therefor, any contract made in this state by the taxpayer during the period beginning at the end of the 60-day demand period and ending on the date relief is granted under Section 23305.1, or the date the taxpayer qualifies to do business in this state, whichever is earlier, shall be voidable at the request of any party to the contract other than the taxpayer. This subdivision shall apply only to a taxpayer if the taxpayer has an account number from the Franchise Tax Board, but has not qualified to do business under the Corporations Code. In the case of a taxpayer that has not complied with the 60-day demand, the taxpayer’s name, Franchise Tax Board account number, date of the demand, date of the first day after the end of the 60-day demand period, and the fact that the taxpayer did not within that period pay the tax or other amount or file the statement or return, as the case may be, shall be a matter of public record."]
  -- CA:23305.1@RTC23305.1.20232097
  | .tax23305z1 =>
    ["(a) A taxpayer may make application to the Franchise Tax Board for relief from the voidability provisions of Section 23304.1. To be relieved from voidability, the taxpayer shall do all of the following:",
    "(1) Provide the Franchise Tax Board with an application for relief from contract voidability in a form and manner prescribed by the Franchise Tax Board.",
    "(2) Include on the application the period for which relief is requested in accordance with subdivision (b).",
    "(3) File any tax returns required to be filed under this part with the Franchise Tax Board, including returns for the period for which relief is requested.",
    "(4) Pay any tax, additions to tax, penalties, interest, and any other amounts owing to the Franchise Tax Board, including any liability attributable to the period for which relief is requested.",
    "(5) Pay any penalty imposed under subdivision (b) for the period for which relief is requested.",
    "(6) In the case of a taxpayer that applies for and enters into an approved voluntary disclosure agreement in accordance with Article 8 (commencing with Section 19191) of Chapter 4 of Part 10.2, for purposes of this section, the taxpayer shall be considered to have met the requirements of paragraphs (3), (4), and (5) if the taxpayer fulfills to the satisfaction of the Franchise Tax Board all the specifications of the voluntary disclosure agreement within the meaning of paragraph (2) of subdivision (d) of Section 19191 and if the Franchise Tax Board has not found that any of the circumstances described in Section 19194 has rendered the voluntary disclosure agreement null and void.",
    "(b) (1) Except as provided in paragraph (2), both of the following shall apply:",
    "(A) The period for which relief is requested shall begin on the date that one of the taxpayer’s taxable years begins and ends on the date that relief is granted.",
    "(B) The Franchise Tax Board shall assess a daily penalty equal to one hundred dollars ($100) for each day of the period for which relief from voidability is granted, but not to exceed a total penalty equal to the amount of the tax for the period for which relief is requested.",
    "(2) If an application for relief from voidability is filed for a period in which an application for revivor has been filed and the certificate of revivor has been issued, all of the following shall apply:",
    "(A) The period for which relief is requested shall begin on the date the taxpayer’s powers, rights, and privileges had been suspended or forfeited and ends on the date relief is granted.",
    "(B) The Franchise Tax Board shall assess a daily penalty equal to one hundred dollars ($100) for each day of the period for which relief from voidability is granted, but not to exceed a total penalty equal to that amount of the tax that would be imposed under Sections 17941 and 17942 or Section 23151 and, except as provided in subparagraph (C), that penalty shall be equal to no less than the amount of the minimum tax provided under Section 17941 or 23153 for the period for which relief is requested.",
    "(C) In the case of an exempt organization or trust subject to Article 2 (commencing with Section 23731) of Chapter 4 (the tax on unrelated business taxable income), the daily penalty provided in subparagraph (B) shall not exceed a total penalty equal to the amount of tax imposed upon its unrelated business taxable income for the period for which relief is requested.",
    "(3) Any penalty imposed under this subdivision shall, subject to Section 23305.2, be due and payable on demand by the Franchise Tax Board.",
    "(c) (1) Upon satisfaction of the conditions specified in subdivision (a), including through the application of Section 23305.2, the following shall apply:",
    "(A) All contracts entered into during the period for which relief is granted that have not been rescinded by a final court order pursuant to Section 23304.5 may be enforced in the same manner and to the same extent, with regard to both the parties to the contract and any third parties, as if the contract had never been voidable.",
    "(B) Any sale, transfer, or exchange of real property in California during the period for which relief is granted and which the taxpayer at that time was not entitled to sell, transfer, or exchange by reason of subdivision (d) of Section 23302 and which has not been rescinded by a final court order pursuant to Section 23304.5, shall be as valid as if the taxpayer had not been subject to subdivision (d) of Section 23302 at the time of the sale, transfer, or exchange.",
    "(2) Upon being granted relief from voidability, the Franchise Tax Board shall certify that relief to the taxpayer in a form and manner as prescribed by the Franchise Tax Board. The certificate shall be issued or mailed to the taxpayer, or as directed by the taxpayer, and shall indicate the period for which relief is granted.",
    "(d) The fact that a certificate of relief from voidability was issued pursuant to this section and the information contained on that certificate shall be subject to public disclosure. The certificate shall be prima facie evidence of the relief from voidability for contracts entered into during the period of relief stated on the certificate and the certificate may be recorded in the office of the county recorder of any county of this state.",
    "(e) Subject to limitations set forth in Section 17 of Chapter 926 of the Statutes of 1990, a taxpayer that received a certificate of revivor between January 1, 1990, and January 1, 1991, may apply for relief from voidability under this section."]
  -- CA:23305.5@RTC23305.5.20143254
  | .tax23305z5 =>
    ["For purposes of this article:",
    "(a) “Taxpayer” means either:",
    "(1) A corporation subject to tax under this chapter.",
    "(2) A business entity organized under a statute or law, under a state or a federally recognized Indian tribe, under another jurisdiction, if the statute or law describes or refers to the entity as a limited liability company or if regulations of the Franchise Tax Board identify a business entity organized under the laws of a foreign country as a limited liability company.",
    "(b) With regard to a limited liability company:",
    "(1) “Articles of incorporation” shall include a limited liability company’s articles of organization.",
    "(2) “Tax” shall include the tax and fee imposed by Sections 17941 and 17942, or former Sections 23091 and 23092, respectively."]
  -- CA:23310@RTC23310.20186793
  | .tax23310 =>
    ["(a) The Franchise Tax Board may abate, upon written request by a qualified entity, unpaid qualified taxes, interest, and penalties for the taxable years in which the qualified entity certifies, under penalty of perjury, that it was not doing business, within the meaning of subdivision (a) of Section 23101, has ceased doing business, and does not have any remaining assets in the business.",
    "(b) For purposes of this section:",
    "(1) “Qualified entity” means a domestic corporation subject to Division 1 (commencing with Section 100) of Title 1 of the Corporations Code or a domestic limited liability company subject to Title 2.6 (commencing with Section 17701.01) of the Corporations Code that satisfies either of the following conditions:",
    "(A) Was never doing business, within the meaning of subdivision (a) of Section 23101, in this state at any time after the time of its incorporation in this state.",
    "(B) Was previously doing business, within the meaning of subdivision (a) of Section 23101, and has filed all returns required under Section 18601, 18633, or 18633.5 for the tax years prior to cessation of doing business.",
    "(2) “Qualified taxes, interest, and penalties” means tax imposed under Section 17941 or 23153, and associated interest and penalties, and any penalties imposed under Section 19141. “Qualified taxes, interest, and penalties” does not include tax imposed under Section 17942, 23501, or 23731, or associated interest or penalties, and does not include additional tax, penalties, or interest resulting from a final or pending state or federal audit.",
    "(c) In no instance shall the taxes abated pursuant to subdivision (a) exceed the minimum or annual tax imposed under Section 17941 or 23153.",
    "(d) A qualified entity shall establish that it has ceased all business operations and has no remaining assets at the time of filing the request for abatement pursuant to this section.",
    "(e) The abatement of unpaid qualified tax, interest, and penalties pursuant to this section is conditioned on the dissolution of a corporation or the cancellation of a limited liability company of the qualified entity with the Secretary of State prior to the abatement.",
    "(f) (1) The Franchise Tax Board may prescribe any regulations that may be necessary or appropriate to implement the purposes of this section.",
    "(2) Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code shall not apply to any standard, criterion, procedure, determination, rule, notice, or guideline established or issued by the Franchise Tax Board pursuant to this section."]
  -- CA:23311@RTC23311.20186794
  | .tax23311 =>
    ["(a) If a qualified entity, as defined by Section 23310, has been dissolved or canceled as described by Section 23310, but continues to do business within the meaning of subdivision (a) of Section 23101, or has any remaining assets which were not disclosed by the qualified entity at the time of request for abatement under Section 23310, the total tax, interest, and penalties that were abated pursuant to Section 23310 shall be immediately due and payable. In addition, a penalty in an amount equal to 50 percent of the total tax abated pursuant to Section 23310, plus accrued interest payable pursuant to Section 19101 on that amount for the period or periods beginning on the last date prescribed by law for the payment of that tax, determined without regard to extensions, and ending on the date the tax was abated, shall be imposed.",
    "(b) The penalty imposed by this section is in addition to any other penalty imposed under Part 10 (commencing with Section 17001), Part 10.2 (commencing with Section 18401) and Part 11 (commencing with Section 23001).",
    "(c) Article 3 (commencing with Section 19031) of Chapter 4 of Part 10.2, relating to deficiency assessments, shall not apply with respect to the assessment or collection of any penalty imposed by subdivision (a) or to previously abated tax, interest, and penalties that are due and payable pursuant to this section."]
  -- CA:23361@RTC23361.200086262
  | .tax23361 =>
    ["“Affiliated group” means one or more chains of corporations connected through stock ownership with a common parent corporation if during the period when the income was accrued or realized and on the 16th day of the first month after the close of the taxable year—",
    "(a) At least 80 percent of the stock of each of the corporations, except the common parent corporation, is owned directly by one or more of the other corporations; and",
    "(b) The common parent corporation owns directly at least 80 percent of the stock of at least one of the other corporations; and",
    "(c) Each of the corporations except the common parent corporation is either (1) a corporation whose principal business is that of a common carrier by railroad or (2) a corporation the assets of which consist principally of stock in such corporations and which does not itself operate a business other than that of a common carrier by railroad. For the purpose of determining whether the principal business of a corporation is that of a common carrier by railroad, if a common carrier by railroad has leased its railroad properties and such properties are operated as such by another common carrier by railroad, the business of receiving rents for such railroad properties shall be considered as the business of a common carrier by railroad.",
    "The provisions of this section shall not preclude the application of Chapter 17 (commencing with Section 25101) of this part.",
    "Except in paragraph (c), “stock” does not include nonvoting stock which is limited and preferred as to dividends."]
  -- CA:23400@RTC23400.202523176
  | .tax23400 =>
    ["(a) For the purpose of this chapter, Part VI of Subchapter A of Chapter 1 of Subtitle A of the Internal Revenue Code, relating to alternative minimum tax, shall apply as it read on January 1, 2015, except as otherwise provided.",
    "(b) A corporation electing under Chapter 4.5 (commencing with Section 23800) to be treated as an “S corporation” shall not be subject to the tax imposed by this chapter."]
  -- CA:17063@RTC17063.202523110
  | .tax17063 =>
    ["(a) There shall be allowed as a credit against the net tax (as defined by Section 17039) for any taxable year an amount equal to the minimum tax credit for that taxable year.",
    "(b) For purposes of subdivision (a), the minimum tax credit shall be determined in accordance with Section 53 of the Internal Revenue Code, except as otherwise provided in this part.",
    "(c) For purposes of this chapter, the amount determined under Section 53(c)(1) of the Internal Revenue Code shall be the regular tax as defined by paragraph (2) of subdivision (b) of Section 17062, reduced by the sum of the credits allowable under this part, other than:",
    "(1) The credits described in paragraph (7) of subdivision (a) of Section 17039.",
    "(2) A credit that reduces the tax below the tentative minimum tax, as defined by Section 17062.",
    "(d) Section 53(e) of the Internal Revenue Code, relating to the application to applicable corporations, does not apply."]
  -- CA:23453@RTC23453.202523177
  | .tax23453 =>
    ["(a) There shall be allowed as a credit against the regular tax (as defined by subdivision (c) of Section 23455), for any taxable year, an amount equal to the minimum tax credit for that taxable year.",
    "(b) For purposes of subdivision (a), the minimum tax credit shall be determined in accordance with Section 53 of the Internal Revenue Code, except as otherwise provided in this part.",
    "(c) For purposes of this chapter, the amount determined under Section 53(c)(1) of the Internal Revenue Code shall be the regular tax as defined by subdivision (c) of Section 23455, reduced by the sum of the credits allowable under this part other than any credit which reduces the tax below the tentative minimum tax, as defined by Section 23455.",
    "(d) Section 53(e) of the Internal Revenue Code, relating to the application to applicable corporations, shall not apply."]
  -- CA:23455@RTC23455.202523178
  | .tax23455 =>
    ["For purposes of this part, Section 55 of the Internal Revenue Code is modified as follows:",
    "(a) Section 55(b)(1) of the Internal Revenue Code, relating to the amount of tentative minimum tax, is modified by requiring the tentative minimum tax for the taxable year to be imposed as follows:",
    "(1) With respect to corporations subject to tax under Chapter 2 (commencing with Section 23101), other than banks or financial corporations, according to or measured by net income, for the privilege of doing business within this state, at a rate of 7 percent upon the basis of so much of the alternative minimum taxable income for the taxable year as exceeds the exemption amount.",
    "(2) With respect to corporations subject to tax under Chapter 3 (commencing with Section 23501), on net income from sources within this state, at a rate of 7 percent upon the basis of so much of the alternative minimum taxable income for the taxable year as exceeds the exemption amount.",
    "(3) With respect to organizations or trusts subject to tax under Article 2 (commencing with Section 23731) of Chapter 4, on the unrelated business income from sources within this state, at a rate of 7 percent upon the basis of so much of the alternative taxable income for the taxable year as exceeds the exemption amount.",
    "(4) With respect to banks subject to tax under Section 23181, according to or measured by net income, for the privilege of doing business within this state, in an amount equal to the sum of the following:",
    "(A) At a rate of 7 percent upon the basis of so much of the alternative minimum taxable income as exceeds the exemption amount.",
    "(B) At the rate determined under Section 23186, less the rate prescribed by Section 23151, upon the basis of net income for the taxable year.",
    "(5) With respect to financial corporations subject to tax under Section 23183, according to or measured by net income, for the privilege of doing business within this state, in an amount equal to the sum of the following:",
    "(A) At a rate of 7 percent upon the basis of so much of the alternative minimum taxable income as exceeds the exemption amount.",
    "(B) At the rate determined under Section 23186, less the rate prescribed by Section 23151, upon the basis of net income for the taxable year.",
    "(b) Section 55(b)(2) of the Internal Revenue Code, relating to the definition of alternative minimum taxable income, is modified as follows:",
    "(1) For corporations whose net income is determined under Chapter 17 (commencing with Section 25101), alternative minimum taxable income shall be allocated and apportioned in the same manner as net income is allocated and apportioned for purposes of the regular tax.",
    "(2) With respect to taxpayers subject to Article 4 (commencing with Section 23221) of Chapter 2, Article 4 (commencing with Section 23221) to Article 9 (commencing with Section 23361), inclusive, shall apply to the tax imposed by this section except that Section 23221 shall not apply.",
    "(3) For purposes of computing the alternative minimum tax for taxable years in which a taxpayer commenced doing business, dissolves, withdraws, or ceases doing business, Sections 18601, 23151, 23151.1, 23151.2, 23181, 23183, 23183.1, 23183.2, 23201 to 23204, inclusive, 23222 to 23224.5, inclusive, 23282, 23332.5, and 23504 shall be applied with due regard for the rate and alternative minimum taxable income prescribed by this chapter.",
    "(c) Section 55(c) of the Internal Revenue Code, relating to the definition of regular tax, is modified to read:",
    "(1) For purposes of this chapter, “regular tax” means the amount of tax imposed under Chapter 2 (commencing with Section 23101) or Chapter 3 (commencing with Section 23501) or Article 2 (commencing with Section 23731) of Chapter 4, but does not include any amount imposed under paragraph (1) of subdivision (e) of Section 24667 or paragraph (2) of subdivision (f) of Section 24667.",
    "(2) The tax specified in paragraph (1) shall be the amount determined prior to reduction by any credits against the tax.",
    "(3) The amendments made to Section 55(c)(1) of the Internal Revenue Code by Section 12001(b)(4) of the Tax Cuts and Jobs Act, 2017 (Public Law 115-97), shall apply.",
    "(d) The rate of 7 percent prescribed in subdivision (a) shall be 6.65 percent for any taxable year beginning on or after January 1, 1997. The change in rate provided in this subdivision shall be made without proration otherwise required by Section 24251."]
  -- CA:23456@RTC23456.202523179
  | .tax23456 =>
    ["For purposes of this part, Section 56 of the Internal Revenue Code is modified as follows:",
    "(a) (1) Section 56(a)(2) of the Internal Revenue Code, relating to mining exploration and development costs, shall apply only to expenses incurred during taxable years beginning on or after January 1, 1988.",
    "(2) Section 56(a)(5) of the Internal Revenue Code, relating to pollution control facilities, shall apply only to amounts allowable as a deduction under Section 24372.3.",
    "(b) For purposes of applying Section 56(d) of the Internal Revenue Code, all references to “December 31, 1986,” are modified to read “December 31, 1987,” and all references to “January 1, 1987,” are modified to read “January 1, 1988.”",
    "(c) Section 56(d)(1) of the Internal Revenue Code is modified to include the provisions of Section 25108.",
    "(d) Section 56(g) of the Internal Revenue Code, relating to adjustments based on adjusted current earnings, is modified to provide that for corporations whose income is determined under Chapter 17 (commencing with Section 25101), adjusted current earnings shall be allocated and apportioned in the same manner as net income is allocated and apportioned for purposes of the regular tax. In addition, each of the following shall apply:",
    "(1) Sections 56(g)(1)(A) and 56(g)(3) of the Internal Revenue Code are modified to provide that the term “adjusted current earnings” means the sum of the adjusted current earnings of that corporation apportionable to this state and the adjusted current earnings allocable to this state.",
    "(2) Section 56(g)(1)(B) of the Internal Revenue Code is modified to provide that the term “alternative minimum taxable income” means the sum of the alternative minimum taxable income of that corporation apportionable to this state and the alternative minimum taxable income allocable to this state.",
    "(e) Section 56(g)(4)(A) of the Internal Revenue Code is modified to provide the following:",
    "(1) In the case of any property placed in service on or after January 1, 1981, and prior to January 1, 1987, other than residential rental property for which an election was made under former Section 24349.5, the amount allowable as depreciation or amortization with respect to that property shall be the same amount that would have been allowable for the taxable year had the taxpayer depreciated the property under the straight line method for each taxable year of the useful life (determined without regard to Section 24354.2) for which the taxpayer has held the property.",
    "(2) In the case of any property placed in service on or after January 1, 1987, and prior to January 1, 1990, other than residential rental property for which an election was made under former Section 24349.5, the amount allowable as depreciation or amortization with respect to that property shall be determined by each of the following:",
    "(A) Taking into account the adjusted basis of that property (as determined for purposes of computing alternative minimum taxable income) as of the close of the last taxable year beginning before January 1, 1990.",
    "(B) Using the straight line method over the remainder of the recovery period applicable to that property under the alternative system of Section 168(g) of the Internal Revenue Code.",
    "(3) The amendments made to paragraph (2) by the act adding this paragraph shall apply to taxable years beginning on or after January 1, 1990.",
    "(4) The last sentence of Section 56(g)(4)(A)(i) of the Internal Revenue Code, shall not apply to taxable years beginning before January 1, 1998.",
    "(f) (1) Section 56(g)(4)(C) of the Internal Revenue Code, relating to disallowance of items not deductible in computing earnings and profits, shall be modified as follows:",
    "(A) (i) A deduction shall be allowed for amounts allowable as a deduction for purposes of the regular tax under Sections 24402, 24410, 24411, and 25106.",
    "(ii) For each taxable year beginning on or after January 1, 1990, a deduction shall be allowed for amounts allowable as a deduction to a credit union for purposes of the regular tax under Section 24405.",
    "(B) Section 56(g)(4)(C)(ii) of the Internal Revenue Code, relating to special rule for certain dividends, shall not be applicable.",
    "(C) Section 56(g)(4)(C)(iii) of the Internal Revenue Code, relating to treatment of taxes on dividends from 936 corporations, shall not be applicable.",
    "(D) Section 56(g)(4)(C)(iv) of the Internal Revenue Code, relating to special rule for certain dividends received by certain cooperatives, shall not be applicable.",
    "(2) Section 56(g)(4)(D)(ii) of the Internal Revenue Code is modified to specify that Sections 24364 and 24407 shall not apply to expenditures paid or incurred in taxable years beginning on or after January 1, 1990.",
    "(3) With respect to corporations that are not subject to the tax imposed under Chapter 2 (commencing with Section 23101), the amount of interest income included in the adjusted current earnings shall not exceed the amount of interest income included for purposes of the regular tax.",
    "(4) Appropriate adjustments shall be made to limit deductions from adjusted current earnings for interest expense in accordance with the provisions of Sections 24344 and 24425."]
  -- CA:23457@RTC23457.20024888.5
  | .tax23457 =>
    ["For purposes of this part, Section 57 of the Internal Revenue Code is modified as follows:",
    "(a) Section 57(a)(5) of the Internal Revenue Code, relating to tax-exempt interest, shall not be applicable.",
    "(b) Section 57(a)(6) of the Internal Revenue Code, relating to accelerated depreciation or amortization on certain property placed in service before January 1, 1987, is modified to read: With respect to each property as described in Section 1250(c) of the Internal Revenue Code as that provision read on April 1, 1970, the amount by which the deduction allowable for the taxable year for exhaustion, wear, tear, obsolescence, or amortization exceeds the depreciation deduction that would have been allowable for the taxable year, had the taxpayer depreciated the property under the straight line method for each taxable year of its useful life (determined without regard to Section 24354.2 or 24381) for which the taxpayer has held the property."]
  -- CA:23459@RTC23459.199111750
  | .tax23459 =>
    ["For purposes of this part, the provisions of Section 59 of the Internal Revenue Code are modified as follows:",
    "(a) Section 59(a) of the Internal Revenue Code, relating to the alternative minimum tax foreign tax credit, shall not be applicable.",
    "(b) Section 59(b) of the Internal Revenue Code, relating to income eligible for the credit under Section 936 of the Internal Revenue Code, shall not be applicable.",
    "(c) Subparagraphs (A), (B), and (C) of Section 59(e)(2) of the Internal Revenue Code, relating to qualified expenditures, are modified to refer to:",
    "(1) Section 24364, in lieu of the deduction under Section 173 of the Internal Revenue Code.",
    "(2) Section 24423, in lieu of the deduction under Section 263(c) of the Internal Revenue Code."]
  -- CA:23800.5@RTC23800.5.20032685
  | .tax23800z5 =>
    ["(a) Section 1361(b)(3) of the Internal Revenue Code, relating to treatment of certain wholly owned subsidiaries, is modified as follows:",
    "(1) For purposes of Part 10 (commencing with Section 17001), Part 10.2 (commencing with Section 18401), and this part:",
    "(A) Section 1361(b)(3)(A)(i) of the Internal Revenue Code shall apply, except as provided in subparagraph (B).",
    "(B) There is hereby imposed a tax annually in an amount equal to the applicable amount specified in paragraph (1) of subdivision (d) of Section 23153 on a qualified Subchapter S subsidiary that is incorporated under the laws of this state, qualified to transact intrastate business in this state pursuant to Chapter 21 (commencing with Section 2100) of Division 1 of Title 1 of the Corporations Code, or doing business in this state.",
    "(C) Every qualified Subchapter S subsidiary described in subparagraph (B) shall be subject to the tax imposed under subparagraph (B) from the earlier of the date of incorporation, qualification, or commencement of business in this state, until the effective date of dissolution or withdrawal as provided in Section 23331, or, if later, the date the corporation ceases to do business in this state.",
    "(2) For purposes of Part 10 (commencing with Section 17001), Part 10.2 (commencing with Section 18401), and this part:",
    "(A) Section 1361(b)(3)(A)(ii) of the Internal Revenue Code does not apply and, in lieu thereof, subparagraph (B) shall apply and all references to Section 1361(b)(3)(A)(ii) of the Internal Revenue Code shall be treated as a reference to subparagraph (B).",
    "(B) All activities, assets, liabilities, including liability for the tax imposed under this subdivision, and items of income, deduction, and credit of a qualified Subchapter S subsidiary shall be treated as activities (including activities for purposes of Section 23101), assets, liabilities, and those items, as the case may be, of the “S corporation.”",
    "(3) Section 1361(b)(3)(B) of the Internal Revenue Code is modified to include the following requirements in addition to the requirements contained therein:",
    "(A) The “S corporation” has in effect a valid election to treat the corporation as a qualified Subchapter S subsidiary for federal income tax purposes.",
    "(B) An election made by the “S corporation” under Section 1361(b)(3)(B)(ii) of the Internal Revenue Code to treat the corporation as a qualified Subchapter S subsidiary for federal income tax purposes shall be treated for purposes of this part as an election made by the “S corporation” under this subdivision and a separate election under paragraph (3) of subdivision (e) of Section 23051.5 may not be allowed.",
    "(C) No election under this subdivision shall be allowed unless the “S corporation” has made the election under Section 1361(b)(3)(B)(ii) of the Internal Revenue Code to treat the corporation as a qualified Subchapter S subsidiary for federal income tax purposes.",
    "(b) Section 1361(c)(6) of the Internal Revenue Code, relating to certain exempt organizations permitted as shareholders, is modified by substituting a reference to Section 17631 or Section 23701d in lieu of the reference to Section 501(c)(3) of the Internal Revenue Code and by substituting a reference to Section 17631 or Section 23701 in lieu of the reference to Section 501(a) of the Internal Revenue Code.",
    "(c) Section 1361(e)(1)(B)(ii) of the Internal Revenue Code, relating to certain trusts not eligible, is modified by substituting “under Part 10 (commencing with Section 17001) or this part” in lieu of “under this subtitle.”",
    "(d) Section 1361(e)(3) of the Internal Revenue Code, relating to election, is modified to include the following provisions:",
    "(1) An election made by the trustee under Section 1361(e) of the Internal Revenue Code to be an electing small business trust for federal income tax purposes shall be treated for purposes of this part as an election made by the trustee under this subdivision and a separate election under paragraph (3) of subdivision (e) of Section 23051.5 may not be allowed. Any election made shall apply to the taxable year of the trust for which that election is made and to all subsequent taxable years of that trust, unless revoked with the consent of the Franchise Tax Board.",
    "(2) No election under this subdivision shall be allowed unless the trustee has made the election under Section 1361(e) of the Internal Revenue Code to be an electing small business trust for federal income tax purposes."]
  -- CA:23801@RTC23801.20032686
  | .tax23801 =>
    ["(a) A corporation that has in effect for federal income tax purposes a valid election under Section 1362(a) of the Internal Revenue Code shall be an “S” corporation for purposes of Part 10 (commencing with Section 17001), Part 10.2 (commencing with Section 18401), and this part.",
    "(b) A corporation that is an “S corporation” for federal income tax purposes, shall be an “S corporation” for purposes of Part 10 (commencing with Section 17001), Part 10.2 (commencing with Section 18401), and this part, and its shareholders shall be shareholders of an “S corporation” without regard to whether the corporation is qualified to do business or is incorporated in this state.",
    "(c) Except as provided in subdivision (d), a corporation that is an “S corporation” for purposes of this part may not be included in a combined report pursuant to Chapter 17 (commencing with Section 25101).",
    "(d) (1) In cases where the Franchise Tax Board determines that the reported income or loss of a group of commonly owned or controlled corporations (within the meaning of Section 25105), that includes one or more corporations treated as an “S corporation” under Chapter 4.5 (commencing with Section 23800), does not clearly reflect income (or loss) of a member of that group or represents an evasion of tax by one or more members of that group, and the Franchise Tax Board determines that the comparable uncontrolled price method prescribed by regulations pursuant to Section 482 of the Internal Revenue Code cannot practically be applied, the Franchise Tax Board may, in lieu of other methods prescribed by regulations pursuant to Section 482 of the Internal Revenue Code, apply methods of unitary combination, pursuant to Article 1 (commencing with Section 25101) of Chapter 17, to properly reflect the income or loss of the members of the group.",
    "(2) The application of the provisions of this subdivision shall not affect the treatment of any corporation as an “S corporation.”",
    "(e) (1) A termination of a federal election pursuant to Section 1362(d) of the Internal Revenue Code, that is not an inadvertent termination pursuant to Section 1362(f) of the Internal Revenue Code, shall simultaneously terminate the “S corporation” election for purposes of Part 10 (commencing with Section 17001), Part 10.2 (commencing with Section 18401), and this part.",
    "(2) A federal termination by revocation shall be effective for purposes of this part and shall be reported to the Franchise Tax Board in the form and manner prescribed by the Franchise Tax Board no later than the last date allowed for filing federal termination for that year under Section 1362(d) of the Internal Revenue Code.",
    "(f) The tax for a “C corporation” for a short year shall be determined in accordance with Chapter 13 (commencing with Section 24631), in lieu of Section 1362(e)(5) of the Internal Revenue Code.",
    "(g) Section 1362(d)(3) of the Internal Revenue Code, relating to circumstances where passive investment income exceeds 25 percent of gross receipts for three consecutive taxable years and the corporation has accumulated earnings and profits, does not apply unless the “S” election is terminated for federal income tax purposes.",
    "(h) (1) The provisions of Section 1362(b)(5) of the Internal Revenue Code, relating to authority to treat late elections, etc., as timely, shall apply only for taxable years beginning on or after January 1, 1997, with respect to elections under Section 1362(a) of the Internal Revenue Code for taxable years beginning on or after January 1, 1997.",
    "(2) Notwithstanding the provisions of paragraph (1), if for any taxable year beginning on or after January 1, 2003, a corporation fails to qualify as an “S corporation” for federal income tax purposes solely because the federal Form 2553 (Election by a Small Business Corporation) was not filed timely, the corporation shall be treated for purposes of this part as an “S corporation” for the taxable year the “S corporation” election should have been made, and for each subsequent year until terminated, if the corporation and its shareholders have filed with the Internal Revenue Service a federal Form 2553 requesting automatic relief with respect to the late “S corporation” election, in full compliance with the federal Revenue Procedure 1997-48, I.R.B. 1997-43, and have received notification of the acceptance of the untimely filed “S corporation” election from the Internal Revenue Service. A copy of the notification shall be provided to the Franchise Tax Board upon request.",
    "(i) The provisions of Section 1362(f) of the Internal Revenue Code, relating to inadvertent invalid elections or terminations, shall apply only for taxable years beginning on or after January 1, 1997, with respect to elections under Section 1362(a) of the Internal Revenue Code for taxable years beginning on or after January 1, 1997."]
  -- CA:23802@RTC23802.201892199
  | .tax23802 =>
    ["(a) Section 1363(a) of the Internal Revenue Code, relating to the taxability of an “S” corporation does not apply.",
    "(b) Corporations that are “S” corporations under this chapter shall continue to be subject to the taxes imposed under Chapter 2 (commencing with Section 23101) and Chapter 3 (commencing with Section 23501), except as follows:",
    "(1) The tax imposed under Section 23151 or 23501 shall be imposed at a rate of 11/2 percent rather than the rate specified in those sections.",
    "(2) In the case of an “S” corporation that is also a financial corporation, the rate of tax specified in paragraph (1) shall be increased by the excess of the rate imposed under Section 23183 over the rate imposed under Section 23151.",
    "(c) An “S” corporation is subject to the minimum franchise tax imposed under Section 23153.",
    "(d) (1) For purposes of subdivision (b), an “S” corporation shall be allowed a deduction under Section 24416 or 24416.1 (relating to net operating loss deductions), but only with respect to losses incurred during periods in which the corporation is an “S” corporation for purposes of this part.",
    "(2) Section 1371(b) of the Internal Revenue Code, relating to denial of carryovers between “C” years and “S” years, applies for purposes of the tax imposed under subdivision (b), except as provided in paragraph (1).",
    "(3) The provisions of this subdivision do not affect the amount of any item of income or loss computed in accordance with the provisions of Section 1366 of the Internal Revenue Code, relating to pass-thru of items to shareholders.",
    "(4) For purposes of subdivision (b) of Section 17276, relating to limitations on loss carryovers, losses passed through to shareholders of an “S” corporation, to the extent otherwise allowable without application of that subdivision, shall be fully included in the net operating loss of that shareholder and then that subdivision shall be applied to the entire net operating loss.",
    "(e) For purposes of computing the taxes specified in subdivision (b), an “S” corporation shall be allowed a deduction from income for built-in gains and passive investment income for which a tax has been imposed under this part in accordance with the provisions of Section 1374 of the Internal Revenue Code, relating to tax imposed on certain built-in gains, or Section 1375 of the Internal Revenue Code, relating to tax imposed on passive investment income.",
    "(f) For purposes of computing taxes imposed under this part, as provided in subdivision (b):",
    "(1) An “S” corporation shall compute its deductions for amortization and depreciation in accordance with the provisions of Part 10 (commencing with Section 17001) of Division 2.",
    "(2) Section 465 of the Internal Revenue Code, relating to limitation of deductions to the amount at risk, shall be applied in the same manner as in the case of an individual.",
    "(3) (A) Section 469 of the Internal Revenue Code, relating to limitations on passive activity losses and credits, shall be applied in the same manner as in the case of an individual. For purposes of the tax imposed under Section 23151 or 23501, as modified by this section, material participation shall be determined in accordance with Section 469(h) of the Internal Revenue Code, relating to certain closely held “C” corporations and personal service corporations.",
    "(B) For purposes of this paragraph, the “adjusted gross income” of the “S” corporation shall be equal to its “net income,” as determined under Section 24341 with the modifications required by this subdivision, except that a deduction shall not be allowed for contributions allowed by Section 24357.",
    "(4) The deduction for bad debts under paragraph (2) of subdivision (a) of Section 24348 shall not be allowed to an “S” corporation.",
    "(g) (1) The provisions of Section 1363(d) of the Internal Revenue Code, relating to recapture of LIFO benefits, shall be modified for purposes of this part to refer to Section 19101 in lieu of Section 6601 of the Internal Revenue Code.",
    "(2) For purposes of Section 19023, relating to the definition of “estimated tax,” and Section 19142, relating to an addition to tax for underpayment of estimated tax, the tax imposed pursuant to this subdivision is not a tax imposed by this part."]
  -- CA:23802.5@RTC23802.5.20032688
  | .tax23802z5 =>
    ["(a) Section 1366(a)(1) of the Internal Revenue Code, relating to determination of shareholder’s tax liability, is modified to apply to the final taxable year of a trust or estate that terminates before the end of the corporation’s taxable year.",
    "(b) Section 1366(d)(1)(A) of the Internal Revenue Code, relating to losses and deductions that cannot exceed shareholder’s basis in stock and debt, is modified to additionally provide that the adjusted basis of a shareholder’s stock in the “S corporation” is to be decreased by distributions by the corporation that were not includable in the income of the shareholder by reason of Section 1368 of the Internal Revenue Code.",
    "(c) Section 1366(d)(3) of the Internal Revenue Code, relating to carryover of disallowed losses and deductions to post-termination transition period, is modified to provide that to the extent that any increase in adjusted basis described in Section 1366(d)(3)(B) of the Internal Revenue Code would have increased the shareholder’s amount at risk under Section 465 if the increase had occurred on the day preceding the commencement of the post-termination transition period, rules similar to the rules described in Section 1366(d)(3)(A) to (C), inclusive, of the Internal Revenue Code shall apply to any losses disallowed by reason of Section 465(a) of the Internal Revenue Code."]
  -- CA:23803@RTC23803.20032689
  | .tax23803 =>
    ["(a) With respect to credits that are otherwise allowed to reduce the taxes imposed under this part:",
    "(1) The amount of any credit to be claimed shall be limited to one-third of the amount otherwise allowable.",
    "(2) (A) Any unused portion of the credit allowable under paragraph (1) (one-third of the total credit) shall be allowed to be carried forward and may not be subject to additional reductions under paragraph (1) in later years.",
    "(B) No carryforward shall be allowed for the portion of the credit denied under paragraph (1) (two-thirds of the total credit).",
    "(C) Credits carried forward from taxable years beginning prior to the first taxable year in which the corporation is treated as an “S corporation” under this part, shall be reduced in accordance with paragraph (1) for that first taxable year and may not be subject to additional reductions under paragraph (1) in later years.",
    "(D) The provisions of paragraphs (2) and (3) of subdivision (f) of Section 23802 shall be applied prior to the reduction required by paragraph (1).",
    "(E) No portion of any credit to which this subdivision applies shall be passed through to the shareholders of the “S corporation.”",
    "(F) The provisions of this subdivision do not affect the amount of any credit computed under Part 10 (commencing with Section 17001) for pass through to shareholders in accordance with the provisions of Section 1366 of the Internal Revenue Code.",
    "(b) Section 1366(f) of the Internal Revenue Code, relating to special rules, shall be modified as follows:",
    "(1) The amount of tax used to compute the loss allowed by Section 1366(f)(2) shall be the amount of tax imposed on built-in gains under this part.",
    "(2) The amount of tax used to compute the reduction allowed by Section 1366(f)(3) shall be the amount of tax imposed on excess net passive income under this part."]
  -- CA:23806@RTC23806.202523186
  | .tax23806 =>
    ["(a) Section 1371(a) of the Internal Revenue Code, relating to application of Subchapter C rules, is modified to provide that, notwithstanding subdivisions (a) and (e) of Sections 17024.5 and 23051.5, any election by an “S corporation” or its shareholders under Section 338 of the Internal Revenue Code, relating to certain stock purchases treated as asset acquisitions, for federal purposes shall be treated as an election for purposes of this part and a separate election under paragraph (3) of subdivision (e) of Section 17024.5 or 23051.5 shall not be allowed.",
    "(b) No election under Section 338 of the Internal Revenue Code, relating to certain stock purchases treated as asset acquisitions, shall be allowed for state purposes unless the “S corporation” or its shareholders made a valid election for federal purposes under Section 338 of the Internal Revenue Code.",
    "(c) Section 1371(d) of the Internal Revenue Code shall not apply.",
    "(d) (1) Subdivisions (a) and (b) shall apply to any transaction occurring on or after January 1, 1998, in a taxable year beginning on or after January 1, 1997.",
    "(2) Subdivision (c) shall apply to taxable years beginning on or after January 1, 1997.",
    "(e) Section 1371(f) of the Internal Revenue Code, relating to cash distributions following post-termination transition period, shall not apply."]
  -- CA:23809@RTC23809.202523187
  | .tax23809 =>
    ["There is hereby imposed a tax on built-in gains attributable to California sources, determined in accordance with the provisions of Section 1374 of the Internal Revenue Code, relating to tax imposed on certain built-in gains, as modified by this section.",
    "(a) (1) The rate of tax specified in Section 1374(b)(1) of the Internal Revenue Code shall be equal to the rate of tax imposed under Section 23151 in lieu of the rate of tax specified in Section 11(b) of the Internal Revenue Code.",
    "(2) In the case of an “S” corporation that is also a financial corporation, the rate of tax specified in paragraph (1) shall be increased by the excess of the rate imposed under Section 23183 over the rate imposed under Section 23151.",
    "(b) The provisions of Section 1374(b)(3) of the Internal Revenue Code, relating to credits, are modified to provide that the tax imposed under subdivision (a) may not be reduced by any credits allowed under this part.",
    "(c) The provisions of Section 1374(b)(4) of the Internal Revenue Code, relating to coordination with Section 1201(a), do not apply to taxable years beginning before January 1, 2018, and ending before January 1, 2025.",
    "(d) (1) For corporations described in paragraph (2), the provisions of Sections 1374(c)(1) and 1374(d)(7) of the Internal Revenue Code apply, based upon the effective date of the election to be treated as an “S” corporation for federal tax purposes, regardless of the date on which the corporation became an “S” corporation for state tax purposes.",
    "(2) This subdivision applies to a corporation that, for its last taxable year beginning before January 1, 2002, was an “S” corporation for federal tax purposes and a “C” corporation for purposes of Part 10 (commencing with Section 17001), Part 10.2 (commencing with Section 18401), and this part, and, as a result of the enactment of Chapter 35 of the Statutes of 2002, is an “S” corporation for the corporation’s taxable years beginning on or after January 1, 2002.",
    "(e) Section 1374(d)(7)(A) of the Internal Revenue Code, relating to recognition period, is modified by substituting “10-year” in lieu of “5-year.”",
    "(f) The amendments to this section made by Section 1 of Chapter 782 of the Statutes of 2004 shall apply to taxable years beginning on or after January 1, 2002."]
  -- CA:23811@RTC23811.200326813
  | .tax23811 =>
    ["Except as otherwise provided in this section, there is hereby imposed a tax on passive investment income attributable to California sources, determined in accordance with the provisions of Section 1375 of the Internal Revenue Code, relating to tax imposed on passive investment income, as modified by this section.",
    "(a) The tax imposed under this section may not be imposed on an “S corporation” that has no excess net passive income for federal income tax purposes determined in accordance with Section 1375 of the Internal Revenue Code.",
    "(b) (1) The rate of tax shall be equal to the rate of tax imposed under Section 23151 in lieu of Section 11(b) of the Internal Revenue Code.",
    "(2) In the case of an “S corporation” that is also a financial corporation, the rate of tax specified in paragraph (1) shall be increased by the excess of the rate imposed under Section 23183 over the rate imposed under Section 23151.",
    "(c) Section 1375(c)(1) of the Internal Revenue Code, relating to credits, is modified to provide that the tax imposed under subdivision (a) may not be reduced by any credits allowed under this part.",
    "(d) The term “subchapter C earnings and profits” or “accumulated earnings and profits” as used in Section 1375 of the Internal Revenue Code shall mean the “subchapter C earnings and profits” of the corporation attributable to California sources determined under this part, modified as provided in subdivision (e).",
    "(e) (1) In the case of a corporation that is an “S corporation” for purposes of this part for its first taxable year for which it has in effect a valid federal S election, there shall be allowed as a deduction in determining that corporation’s “subchapter C earnings and profits” at the close of any taxable year the amount of any consent dividend (as provided in paragraph (2)) paid after the close of that taxable year.",
    "(2) In the event there is a determination that a corporation described in paragraph (1) has “subchapter C earnings and profits” at the close of any taxable year, that corporation shall be entitled to distribute a consent dividend to its shareholders. The amount of the consent dividend may not exceed the difference between the corporation’s “subchapter C earnings and profits” determined under subdivision (d) at the close of the taxable year with respect to which the determination is made and the corporation’s “subchapter C earnings and profits” for federal income tax purposes at the same date. A consent dividend must be paid within 90 days of the date of the determination that the corporation has “subchapter C earnings and profits.” For this purpose, the date of a determination means the effective date of a closing agreement pursuant to Section 19441, the date an assessment of tax imposed by this section becomes final, or the date of execution by the corporation of an agreement with the Franchise Tax Board relating to liability for the tax imposed by this section. For purposes of Part 10 (commencing with Section 17001), Part 10.2 (commencing with Section 18401), and this part, a corporation must make the election provided in Section 1368(e)(3) of the Internal Revenue Code.",
    "(3) If a corporation distributes a consent dividend, it shall claim the deduction provided in paragraph (1) by filing a claim therefor with the Franchise Tax Board within 120 days of the date of the determination specified in paragraph (2).",
    "(4) The collection of tax imposed by this section from a corporation described in paragraph (2) shall be stayed for 120 days after the date of the determination specified in paragraph (2). If a claim is filed pursuant to paragraph (3), collection of that tax shall be further stayed until the date the claim is acted upon by the Franchise Tax Board.",
    "(5) If a claim is filed pursuant to paragraph (3), the running of the statute of limitations on the making of assessments and actions for collection of the tax imposed by this section shall be suspended for a period of two years after the date of the determination specified in paragraph (2)."]
  -- CA:23813@RTC23813.199761176
  | .tax23813 =>
    ["Section 1377(b)(2) of the Internal Revenue Code, relating to determination defined, is modified to include, in addition to the items specified therein, the following:",
    "(a) A decision by the State Board of Equalization that has become final.",
    "(b) A closing agreement made under Article 6 (commencing with Section 19441) of Chapter 6 of Part 10.2.",
    "(c) A final disposition by the Franchise Tax Board of a claim for refund."]
  -- CA:24601@RTC24601.2025231109
  | .tax24601 =>
    ["(a) Subchapter D of Chapter 1 of Subtitle A of the Internal Revenue Code, relating to deferred compensation, etc., shall apply, except as otherwise provided.",
    "(b) Notwithstanding the date specified in paragraph (1) of subdivision (a) of Section 23051.5, Part I of Subchapter D of Chapter 1 of Subtitle A of the Internal Revenue Code, relating to pension, profitsharing, stock bonus plans, etc., and Part III of Subchapter D of Chapter 1 of Subtitle A of the Internal Revenue Code, relating to rules relating to minimum funding standards and benefit limitations, shall apply, except as otherwise provided, without regard to taxable year to the same extent as applicable for federal income tax purposes."]
  -- CA:17502@RTC17502.19976047
  | .tax17502 =>
    ["(a) In addition to the application of Part II (commencing with Section 421) of Subchapter D of Chapter 1 of Subtitle A of the Internal Revenue Code, relating to certain stock options, paragraphs (1), (2), and (3) of Section 421(a) of the Internal Revenue Code shall also apply to any California qualified stock option that is granted to an individual whose earned income from the corporation granting the California qualified stock option for the taxable year in which that option is exercised does not exceed forty thousand dollars ($40,000). In the event that the option does not meet the necessary qualifications, the option shall be treated as a nonqualified stock option.",
    "(b) For purposes of this section, “California qualified stock option” means a stock option that is issued and exercised pursuant to this section and that is designated by the corporation issuing the option as a California qualified stock option at the time the option is granted.",
    "(c) (1) This section shall apply only to those stock options that are issued on or after January 1, 1997, and before January 1, 2002, by a corporation to its employee and are exercised by the employee, while employed by the corporation that issued those stock options (or within three months thereof, or within one year thereof if permanently and totally disabled as defined in Section 22(e)(3) of the Internal Revenue Code), during the taxable year with respect to any class of shares, or combination thereof, issued by the corporation, to the extent that the number of shares transferable by the exercise of the options does not exceed a total of 1,000 and have a combined fair market value of less than one hundred thousand dollars ($100,000). The combined fair market value of any stock shall be determined as of the time the option with respect to that stock is granted.",
    "(2) Paragraph (1) shall be applied by taking options into account in the order in which they were granted.",
    "(d) In the case of a California qualified stock option, no amount shall be included in the gross income of the employee until the time of the disposition of the option (or the stock acquired upon exercise of the option).",
    "No deduction shall be allowed under Section 162 of the Internal Revenue Code to the employer on the grant or exercise of a California qualified stock option.",
    "(e) Subdivision (d) shall not apply to any stock option for which an election has been made under Section 83(b) of the Internal Revenue Code, relating to election to include in gross income in year of transfer."]
  -- CA:24602@RTC24602.2000862172
  | .tax24602 =>
    ["(a) In addition to the application of Part II (commencing with Section 421) of Subchapter D of Chapter 1 of Subtitle A of the Internal Revenue Code, relating to certain stock options, paragraphs (1), (2), and (3) of Section 421(a) of the Internal Revenue Code shall also apply to any California qualified stock option that is granted to an individual whose earned income from the corporation granting the California qualified stock option for the taxable year in which that option is exercised does not exceed forty thousand dollars ($40,000). In the event that the option does not meet the necessary qualifications, the option shall be treated as a nonqualified stock option.",
    "(b) For purposes of this section, “California qualified stock option” means a stock option that is issued and exercised pursuant to this section and that is designated by the corporation issuing the option as a California qualified stock option at the time the option is granted.",
    "(c) (1) This section shall apply only to those stock options that are issued on or after January 1, 1997, and before January 1, 2002, by a corporation to its employee and are exercised by the employee, while employed by the corporation that issued those stock options (or within three months thereof, or within one year thereof if permanently and totally disabled as defined in Section 22(e)(3) of the Internal Revenue Code), during the taxable year with respect to any class of shares, or combination thereof, issued by the corporation, to the extent that the number of shares transferable by the exercise of the options does not exceed a total of 1,000 and have a combined fair market value of less than one hundred thousand dollars ($100,000). The combined fair market value of any stock shall be determined as of the time the option with respect to that stock is granted.",
    "(2) Paragraph (1) shall be applied by taking options into account in the order in which they were granted.",
    "(d) In the case of a California qualified stock option, no amount shall be included in the gross income of the employee until the time of the disposition of the option (or the stock acquired upon exercise of the option). No deduction shall be allowed under Section 162 of the Internal Revenue Code to the employer on the grant or exercise of a California qualified stock option.",
    "(e) Subdivision (d) shall not apply to any stock option for which an election has been made under Section 83(b) of the Internal Revenue Code, relating to election to include in gross income in year of transfer."]
  -- CA:24611@RTC24611.2000862173
  | .tax24611 =>
    ["(a) Section 404(k) of the Internal Revenue Code, relating to dividends paid deduction, shall apply to taxable years beginning on or after January 1, 1995.",
    "(b) For taxable years beginning on or after January 1, 1998, Section 404(a)(9) of the Internal Revenue Code, relating to certain contributions to employee ownership plans, is modified to provide that Section 404(a)(9) of the Internal Revenue Code shall not apply to an “S corporation.”",
    "(c) For taxable years beginning on or after January l, 1998, Section 404(k)(1) of the Internal Revenue Code, relating to deduction for dividends on certain employer securities, is modified to provide that the phrase “a corporation” shall read “a C corporation.”"]
  -- CA:24631@RTC24631.2000862174
  | .tax24631 =>
    ["(a) (1) For taxable years beginning prior to January 1, 2000, income shall be computed on the basis of the taxpayer’s income year.",
    "(2) For taxable years beginning on or after January 1, 2000 (other than the first taxable year beginning on or after that date), income shall be computed on the basis of the taxpayer’s taxable year.",
    "(3) As provided in paragraph (1) of subdivision (f) of Section 23151, paragraph (1) of subdivision (f) of Section 23181, and paragraph (1) of subdivision (c) of Section 23183, for the first taxable year beginning on or after January 1, 2000, income shall be computed on the basis of both the preceding income year and the current taxable year.",
    "(b) For purposes of this part, the term “income year” or “taxable year” (as applicable) means—",
    "(1) The taxpayer’s annual accounting period, if it is a calendar year or a fiscal year;",
    "(2) The calendar year, if subsection (g) applies; or",
    "(3) The period for which the return is made, if a return is made for a period of less than 12 months.",
    "(c) For purposes of this part, the term “annual accounting period” means the annual period on the basis of which the taxpayer regularly computes its income in keeping its books.",
    "(d) For purposes of this part, the term “calendar year” means a period of 12 months ending on December 31st.",
    "(e) For purposes of this part, the term “fiscal year” means a period of 12 months ending on the last day of any month other than December. In the case of any taxpayer who has made the election provided by subsection (f), the term means the annual period (varying from 52 to 53 weeks) so elected.",
    "(f) (1) A taxpayer who, in keeping its books, regularly computes its income on the basis of an annual period which varies from 52 to 53 weeks and ends always on the same day of the week and ends always—",
    "(A) On whatever date such same day of the week last occurs in a calendar month, or",
    "(B) On whatever date such same day of the week falls which is nearest to the last day of a calendar month,",
    "may (in accordance with the regulations prescribed under paragraph (3)) elect to compute its income for purposes of this part on the basis of such annual period. This paragraph shall apply to taxable years ending after December 31, 1954.",
    "(2) (A) In any case in which the effective date or the applicability of any provision of this part is expressed in terms of taxable years beginning or ending with reference to a specified date which is the first or last day of a month, a taxable year described in paragraph (1) shall be treated—",
    "(i) As beginning with the first day of the calendar month beginning nearest to the first day of such taxable year, or",
    "(ii) As ending with the last day of the calendar month ending nearest to the last day of such taxable year, as the case may be.",
    "(B) In the case of a change from or to a taxable year described in paragraph (1)—",
    "(i) If such change results in a short period (within the meaning of Section 24634) of 359 days or more, or less than seven days, Section 24636 shall not apply;",
    "(ii) If such change results in a short period of less than seven days, such short period shall, for purposes of this part, be added to and deemed a part of the following taxable year; and",
    "(iii) If such change results in a short period to which Section 24634 applies, the income for such short period shall be placed on an annual basis for purposes of such subsection by multiplying such income by 365 and dividing the result by the number of days in a short period, and the tax shall be the same part of the tax computed on the annual basis as the number of days in the short period is of 365 days.",
    "(3) The Franchise Tax Board shall prescribe such regulations as it deems necessary for the application of this subsection.",
    "(g) Except as provided in Section 24634 (relating to returns for periods of less than 12 months), the taxpayer’s taxable year shall be the calendar year if—",
    "(1) The taxpayer keeps no books;",
    "(2) The taxpayer does not have an annual accounting period; or",
    "(3) The taxpayer has an annual accounting period, but such period does not qualify as a fiscal year."]
  -- CA:24633.5@RTC24633.5.2000862177
  | .tax24633z5 =>
    ["(a) In the case of any “S corporation” or personal service corporation required to change its accounting period by the federal Tax Reform Act of 1986 (Public Law 99-514) as modified by Section 10206 of Public Law 100-203 and Section 1008(e) of Public Law 100-647, that change shall be treated as initiated by the “S corporation” or personal service corporation with the consent of the Franchise Tax Board.",
    "(b) With respect to any beneficiary, partner, or shareholder which is required to include the items from more than one taxable year of the trust, partnership, or corporation in any one taxable year, any income in excess of expenses for the short taxable year resulting from the change described in subdivision (a) or subdivision (a) of Section 17551.5 shall be taken into account ratably in each of the first four taxable years beginning after December 31, 1986, unless the beneficiary, partner, or shareholder elects to include all that income in the beneficiary’s, partner’s, or shareholder’s taxable year with or within which the trust’s, partnership’s, or corporation’s short taxable year ends.",
    "(c) The spreading of income over four years, as allowed by subdivision (b), shall not apply unless the taxpayer receives similar treatment for federal income tax purposes.",
    "(d) For taxable years beginning on or after January 1, 1987, each of the following shall apply:",
    "(1) The adjusted basis of any partner’s interest in a partnership or shareholder’s stock in an “S corporation” shall be determined as if all of the income to be taken into account ratably in the four taxable years referred to in subdivision (b) were included in gross income for the first of those taxable years.",
    "(2) If any interest in a partnership or stock in an “S corporation” is disposed of before the last taxable year in the spread period, all amounts which would be included in the gross income of the partner or shareholder for subsequent taxable years in the spread period under subdivision (b) and attributable to the interest or stock disposed of shall be included in gross income for the taxable year in which the disposition occurs. For purposes of the preceding sentence, the term “spread period” means the period consisting of the four taxable years referred to in subdivision (b)."]
  -- CA:24634@RTC24634.2000862178
  | .tax24634 =>
    ["(a) A return for a period of less than 12 months (referred to in this article as “short period”) shall be made under any of the following circumstances:",
    "(1) When the taxpayer, with the approval of the Franchise Tax Board, changes its annual accounting period. In such a case, the return shall be made for the short period beginning on the day after the close of the former taxable year and ending at the close of the day before the day designated as the first day of the new taxable year.",
    "(2) When the taxpayer is in existence during only part of what would otherwise be its taxable year, except if the taxpayer’s existence terminates as a result of a reorganization described in Section 368(a)(1)(F) of the Internal Revenue Code.",
    "(3) When the Franchise Tax Board terminates the taxpayer’s taxable year under Sections 19081 and 19082 (relating to tax in jeopardy).",
    "(4) When the taxpayer is required to make a federal return for a period of less than 12 months.",
    "(b) This section shall apply whether or not a federal return is required to be filed for a period of less than 12 months.",
    "(c) If a return is required to be filed under this section for a period of less than 12 months, that period shall be deemed to be a taxable year."]
  -- CA:24636@RTC24636.2000862179
  | .tax24636 =>
    ["(a) If a separate return is made by a taxpayer subject to the tax imposed by Chapter 2, under Section 24634 on account of a change in the accounting period the net income, computed on the basis of the period for which the separate return is made, referred to in this section as “the short period,” shall be placed on an annual basis by multiplying the amount thereof by 12, and dividing by the number of months in the short period. The Franchise Tax Board shall compute the amount of a tax on the income placed on such annual basis, and shall allow the offset provided for in Article 3 of Chapter 2, from such tax. The tax due under this section, which shall not be subject of offset, shall be such part of the tax, less the offset allowed, computed on such annual basis as the number of months in the short period is of 12 months.",
    "(b) If a taxpayer subject to the tax imposed by Chapter 2 establishes the amount of its net income for the period of 12 months beginning with the first day of the short period, computed as if such 12-month period were a taxable year, under the law applicable to such year, then the tax for the short period shall be reduced to an amount which is such part of the tax computed on the net income for such 12-month period as the net income computed on the basis of the short period is of the net income for the 12-month period. The taxpayer (other than a taxpayer to which the next sentence applies) shall compute the tax and file its return without the application of this section. If the taxpayer has disposed of substantially all its assets prior to the end of such 12-month period, then in lieu of the net income for such 12-month period there shall be used for the purposes of this section the net income for the 12-month period ending with the last day of the short period. The tax computed under this section shall in no case be less than the tax computed on the net income for the short period without placing such net income on an annual basis. The benefits of this section shall not be allowed unless the taxpayer, at such time as regulations prescribed hereunder require (but not after the time prescribed for the filing of the return for the first taxable year which ends on or after 12 months after the beginning of the short period), makes application therefor in accordance with such regulations. Such application, in case the return was filed without regard to this section, shall be considered a claim for credit or refund with respect to the amount by which the tax is reduced under this section. The Franchise Tax Board shall prescribe such regulations as it may deem necessary for the application of this section.",
    "(c) In the case of a taxpayer required to file a short period return pursuant to Section 24634, the alternative minimum tax shall be determined in accordance with Section 443(d) of the Internal Revenue Code."]
  -- CA:24651@RTC24651.19871139159
  | .tax24651 =>
    ["(a) Income shall be computed under the method of accounting on the basis of which the taxpayer regularly computes its income in keeping its books.",
    "(b) If no method of accounting has been regularly used by the taxpayer, or if the method used does not clearly reflect income, the computation of income shall be made under such method as, in the opinion of the Franchise Tax Board, does clearly reflect income.",
    "(c) Subject to subdivisions (a) and (b) and Section 24654, a taxpayer may compute income under any of the following methods of accounting—",
    "(1) The cash receipts and disbursements method;",
    "(2) An accrual method;",
    "(3) Any other method permitted by this part; or",
    "(4) Any combination of the foregoing methods permitted under regulations prescribed by the Franchise Tax Board.",
    "(d) A taxpayer engaged in more than one trade or business may in computing income, use a different method of accounting for each trade or business.",
    "(e) Except as otherwise expressly provided in this part, a taxpayer who changes the method of accounting on the basis of which it regularly computes its income in keeping its books shall, before computing its income under the new method, secure the consent of the Franchise Tax Board.",
    "(f) If the taxpayer does not file with the Franchise Tax Board a request to change the method of accounting, the absence of the consent of the Franchise Tax Board to a change in the method of accounting shall not be taken into account for either of the following:",
    "(1) To prevent the imposition of any penalty, or the addition of any amount to tax, under this part.",
    "(2) To diminish the amount of that penalty or addition to tax."]
  -- CA:24652@RTC24652.20193929
  | .tax24652 =>
    ["(a) Section 447 of the Internal Revenue Code, relating to method of accounting for corporations engaged in farming, shall apply, except as otherwise provided.",
    "(b) (1) For taxable years beginning on or after January 1, 2019, the amendments made by Section 13102(a) of the Tax Cuts and Jobs Act (Public Law 115-97) to Section 447 of the Internal Revenue Code, relating to method of accounting for corporations engaged in farming, shall apply, except as otherwise provided.",
    "(2) (A) Any change in method of accounting made pursuant to this subdivision shall be treated for purposes of applying Section 24721, as initiated by the taxpayer and made with the consent of the Franchise Tax Board.",
    "(B) Section 13102(e)(1) of the Tax Cuts and Jobs Act (Public Law 115-97) does not apply to this subdivision.",
    "(C) Notwithstanding subparagraph (B), a taxpayer may elect to apply the provisions of this subdivision to taxable years beginning on or after January 1, 2018, and before January 1, 2019."]
  -- CA:24652.5@RTC24652.5.199832289
  | .tax24652z5 =>
    ["(a) (1) Section 447(i)(3) of the Internal Revenue Code, relating to reduction in account if farming business contracts, shall not apply.",
    "(2) Section 447(i)(4) of the Internal Revenue Code, relating to income inclusions, shall not apply.",
    "(3) (A) No suspense account may be established under Section 447(i) of the Internal Revenue Code, relating to suspense account for family corporations, by any corporation required by Section 447 of the Internal Revenue Code, relating to method of accounting for corporations engaged in farming, to change its method of accounting for any income year ending after June 8, 1997.",
    "(B) (i) Each suspense account under Section 447(i) of the Internal Revenue Code shall be reduced (but not below zero) for each income year beginning after June 8, 1997, by an amount equal to the lesser of:",
    "(I) The applicable portion of the account.",
    "(II) Fifty percent of the net income of the corporation for the income year, or, if the corporation has no net income for that year, the amount of any net operating loss (as defined in Section 172 of the Internal Revenue Code and as modified for purposes of this part) for that income year.",
    "For purposes of the preceding sentence, the amount of net income and net operating loss shall be determined without regard to this paragraph.",
    "(ii) The amount of the applicable portion for any income year shall be reduced (but not below zero) by the amount of any reduction required for the income year under any other provision of Section 447(i) of the Internal Revenue Code.",
    "(iii) Any reduction in a suspense account under this paragraph shall be included in gross income for the income year of the reduction.",
    "(C) For purposes of subparagraph (B), the term “applicable portion” means, for any income year, the amount which would ratably reduce the amount in the account (after taking into account prior reductions) to zero over the period consisting of that income year and the remaining income years in those first 20 income years.",
    "(D) Any amount in the account as of the close of that 20th year referred to in subparagraph (C) shall be treated as the applicable portion for each succeeding year thereafter to the extent not reduced under this paragraph for any prior income year after the 20th year.",
    "(b) This section shall apply to income years ending on or after December 31, 1997.",
    "(c) This section shall not apply to income years beginning on or after January 1, 1998."]
  -- CA:24652.6@RTC24652.6.20193930
  | .tax24652z6 =>
    ["(a) For taxable years beginning on or after January 1, 2019, amendments made by Section 13102(e)(2) of the Tax Cuts and Jobs Act (Public Law 115-97), relating to preservation of suspense account rules with respect to any existing suspense accounts, shall apply to any suspense account existing as of the effective date of the act adding this subdivision that was not otherwise precluded by Section 24652.5.",
    "(b) (1) Any change in method of accounting made pursuant to this section shall be treated for purposes of applying Section 24721, as initiated by the taxpayer and made with the consent of the Franchise Tax Board.",
    "(2) Section 13102(e)(1) of the Tax Cuts and Jobs Act (Public Law 115-97) does not apply to this section.",
    "(3) Notwithstanding paragraph (2), a taxpayer may elect to apply the provisions of this section to suspense accounts established before the effective date of the act adding this section."]
  -- CA:24654@RTC24654.20193931
  | .tax24654 =>
    ["(a) Section 448 of the Internal Revenue Code, relating to limitation on use of cash method of accounting, shall apply, except as otherwise provided.",
    "(b) For purposes of applying Section 448 of the Internal Revenue Code, Sections 801(d)(2), 801(d)(3), and 801(d)(5) of the Tax Reform Act of 1986 (Public Law 99-514), as modified by Section 1008(a) of Public Law 100-647, shall apply to each taxable year beginning on or after January 1, 1987.",
    "(c) (1) For taxable years beginning on or after January 1, 2019, the amendments made by Section 13102(a) of the Tax Cuts and Jobs Act (Public Law 115-97) to Section 448 of the Internal Revenue Code, relating to limitation on use of cash method of accounting, shall apply, except as otherwise provided.",
    "(2) (A) Any change in method of accounting made pursuant to this subdivision shall be treated for purposes of applying Section 24721, as initiated by the taxpayer and made with the consent of the Franchise Tax Board.",
    "(B) Section 13102(e)(1) of the Tax Cuts and Jobs Act (Public Law 115-97) does not apply to this subdivision.",
    "(C) Notwithstanding subparagraph (B), a taxpayer may elect to apply the provisions of this subdivision to taxable years beginning on or after January 1, 2018, and before January 1, 2019."]
  -- CA:24661.3@RTC24661.3.20023554
  | .tax24661z3 =>
    ["(a) (1) The options under Sections 112(d)(2) and 112(d)(3) of the Federal Agriculture Improvement and Reform Act of 1996 (7 U.S.C. Sec. 7212(d)(2) and (3)), as in effect on October 12, 1998, shall be disregarded in determining the taxable year for which any payment under a production flexibility contract under Subtitle B of Title I of that act (as so in effect) is properly includable in gross income for purposes of this part, Part 10 (commencing with Section 17001), or Part 10.2 (commencing with Section 18401).",
    "(2) In order to provide farmers with the same tax treatment for all payments in years beginning before January 1, 2002, with respect to production flexibility contract payments as provided under federal law as modified by Public Law 105-277, this subdivision shall apply to taxable years ending after December 31, 1995.",
    "(b) Any option to accelerate the receipt of any payment under a production flexibility contract entered into on or after January 1, 2002, that is payable under the Federal Agriculture Improvement and Reform Act of 1996 (7 U.S.C. Sec. 7200 et seq.) as in effect on December 17, 1999, shall be disregarded in determining the taxable year for which that payment is properly includable in gross income for purposes of this part, Part 10 (commencing with Section 17001), or Part 10.2 (commencing with Section 18401)."]
  -- CA:17552.3@RTC17552.3.20023422
  | .tax17552z3y20023422 =>
    ["(a) (1) The options under Sections 112(d)(2) and 112(d)(3) of the Federal Agriculture Improvement and Reform Act of 1996 (7 U.S.C. Sec. 7212(d)(2) and (3)), as in effect on October 21, 1998, shall be disregarded in determining the taxable year for which any payment under a production flexibility contract under Subtitle B of Title I of that act (as so in effect) is properly includable in gross income for purposes of this part, Part 10.2 (commencing with Section 18401), and Part 11 (commencing with Section 23001).",
    "(2) In order to provide farmers with the same tax treatment for all payments in years beginning before January 1, 2002, with respect to production flexibility contract payments as provided under federal law as modified by Public Law 105-277, this subdivision shall apply to taxable years ending after December 31, 1995.",
    "(b) Any option to accelerate the receipt of any payment under a production flexibility contract entered into on or after January 1, 2002, that is payable under the Federal Agriculture Improvement and Reform Act of 1996 (7 U.S.C. Sec. 7200 et seq.) as in effect on December 17, 1999, shall be disregarded in determining the taxable year for which that payment is properly includable in gross income for purposes of this part, Part 10.2 (commencing with Section 18401), and Part 11 (commencing with Section 23001)."]
  -- CA:17552.3@RTC17552.3.20023522
  | .tax17552z3y20023522 =>
    ["(a) (1) The options under Sections 112(d)(2) and 112(d)(3) of the Federal Agriculture Improvement and Reform Act of 1996 (7 U.S.C. Sec. 7212(d)(2) and (3)), as in effect on October 21, 1998, shall be disregarded in determining the taxable year for which any payment under a production flexibility contract under Subtitle B of Title I of that act (as so in effect) is properly includable in gross income for purposes of this part, Part 10.2 (commencing with Section 18401), and Part 11 (commencing with Section 23001).",
    "(2) In order to provide farmers with the same tax treatment for all payments in years beginning before January 1, 2002, with respect to production flexibility contract payments as provided under federal law as modified by Public Law 105-277, this subdivision shall apply to taxable years ending after December 31, 1995.",
    "(b) Any option to accelerate the receipt of any payment under a production flexibility contract entered into on or after January 1, 2002, that is payable under the Federal Agriculture Improvement and Reform Act of 1996 (7 U.S.C. Sec. 7200 et seq.) as in effect on December 17, 1999, shall be disregarded in determining the taxable year for which that payment is properly includable in gross income for purposes of this part, Part 10.2 (commencing with Section 18401), and Part 11 (commencing with Section 23001)."]
  -- CA:24685@RTC24685.2000862190
  | .tax24685 =>
    ["(a) In the case of any taxpayer who elected to have former Section 24685 apply for that taxpayer’s last taxable year beginning prior to January 1, 1990, and who is required to change its method of accounting by reason of the amendments made by the act adding this section, each of the following shall apply:",
    "(1) The change shall be treated as initiated by the taxpayer.",
    "(2) The change shall be treated as having been made with the consent of the Franchise Tax Board.",
    "(3) The net amount of adjustments required by Chapter 13 (commencing with Section 24631) to be taken into account by the taxpayer:",
    "(A) Shall be reduced by the balance in the suspense account, under former Section 24685 as of the close of the last taxable year beginning before January 1, 1990, and",
    "(B) Shall be taken into account over the two taxable year period beginning with the taxable year following that last taxable year, as follows:",
    "| The percentage to be In the case of the: | taken into account is: 1st Year | 50 2nd Year | 50",
    "(b) Notwithstanding subparagraph (B) of paragraph (3) of subdivision (a), if the period during which the adjustments are required to be taken into account under Chapter 13 (commencing with Section 24631) is less than two years, those adjustments shall be taken into account ratably over the shorter period."]
  -- CA:24685.5@RTC24685.5.20023556
  | .tax24685z5 =>
    ["(a) The amendment made by Section 7001(a) of the Internal Revenue Service Restructuring and Reform Act of 1998 (Public Law 105-206) to Section 404(a)(11) of the Internal Revenue Code, regarding determinations relating to deferred compensation, shall apply to taxable years beginning on or after January 1, 2002.",
    "(b) In the case of any taxpayer required by enactment of this section to change its method of accounting, for that taxpayer’s first taxable year beginning on or after January 1, 2002, each of the following shall apply for purposes of this part, Part 10 (commencing with Section 17001), and Part 10.2 (commencing with Section 18401):",
    "(1) The change shall be treated as initiated by the taxpayer.",
    "(2) The change shall be treated as made with the consent of the Franchise Tax Board.",
    "(3) The net amount of the adjustments required to be taken into account by the taxpayer under Chapter 13 (commencing with Section 24631) shall be taken into account ratably over the three taxable year period beginning with that taxpayer’s first taxable year beginning on or after January 1, 2002."]
  -- CA:17563.5@RTC17563.5.20023424
  | .tax17563z5y20023424 =>
    ["(a) The amendment made by Section 7001(a) of the Internal Revenue Service Restructuring and Reform Act of 1998 (Public Law 105-206) to Section 404(a)(11) of the Internal Revenue Code, regarding determinations relating to deferred compensation, shall apply to taxable years beginning on or after January 1, 2002.",
    "(b) In the case of any taxpayer required by enactment of this section to change the method of accounting, for that taxpayer’s first taxable year beginning on or after January 1, 2002, each of the following shall apply for purposes of this part, Part 10.2 (commencing with Section 18401), and Part 11 (commencing with Section 23001):",
    "(1) The change shall be treated as initiated by the taxpayer.",
    "(2) The change shall be treated as made with the consent of the Franchise Tax Board.",
    "(3) The net amount of the adjustments required to be taken into account by the taxpayer under Chapter 6 (commencing with Section 17551) shall be taken into account ratably over the three-taxable-year period beginning with that taxpayer’s first taxable year beginning on or after January 1, 2002."]
  -- CA:17563.5@RTC17563.5.20023524
  | .tax17563z5y20023524 =>
    ["(a) The amendment made by Section 7001(a) of the Internal Revenue Service Restructuring and Reform Act of 1998 (Public Law 105-206) to Section 404(a)(11) of the Internal Revenue Code, regarding determinations relating to deferred compensation, shall apply to taxable years beginning on or after January 1, 2002.",
    "(b) In the case of any taxpayer required by enactment of this section to change the method of accounting, for that taxpayer’s first taxable year beginning on or after January 1, 2002, each of the following shall apply for purposes of this part, Part 10.2 (commencing with Section 18401), and Part 11 (commencing with Section 23001):",
    "(1) The change shall be treated as initiated by the taxpayer.",
    "(2) The change shall be treated as made with the consent of the Franchise Tax Board.",
    "(3) The net amount of the adjustments required to be taken into account by the taxpayer under Chapter 6 (commencing with Section 17551) shall be taken into account ratably over the three taxable year period beginning with that taxpayer’s first taxable year beginning on or after January 1, 2002."]
  -- CA:24710@RTC24710.20023557
  | .tax24710 =>
    ["(a) For each taxable year beginning on or after January 1, 1997, Section 475 of the Internal Revenue Code, relating to mark to market accounting method for securities dealers, shall apply, except as otherwise provided.",
    "(b) Section 13233(c)(2)(C) of the Revenue Reconciliation Act of 1993 (Public Law 103-66), relating to the effective date for changes in the mark to market accounting method for securities dealers, is modified to provide that the amount taken into account under Section 481 of the Internal Revenue Code of 1986 shall be taken into account ratably over the five-taxable-year period beginning with the first taxable year beginning on or after January 1, 1997.",
    "(c) (1) If a taxpayer has, at any time, made an election for federal purposes under Section 475(e) of the Internal Revenue Code, relating to election of mark to market for dealers in commodities, to have Section 475 of the Internal Revenue Code apply, Section 475 of the Internal Revenue Code shall apply to that dealer in commodities for state purposes, a separate election for state purposes shall not be allowed under paragraph (3) of subdivision (e) of Section 23051.5, and the federal election shall be binding for purposes of this part.",
    "(2) If a taxpayer fails to make, or has not previously made, an election for federal purposes under Section 475(e) of the Internal Revenue Code, relating to election of mark to market for dealers in commodities, to have Section 475 of the Internal Revenue Code apply, an election under Section 475(e) of the Internal Revenue Code shall not be allowed for state purposes, Section 475 of the Internal Revenue Code shall not apply to that dealer in commodities for state purposes, and a separate election for state purposes shall not be allowed under paragraph (3) of subdivision (e) of Section 23051.5.",
    "(d) (1) If a taxpayer has, at any time, made an election for federal purposes under Section 475(f)(1) of the Internal Revenue Code, relating to election of mark to market for traders in securities, to have Section 475 of the Internal Revenue Code apply to a trade or business, Section 475 of the Internal Revenue Code shall apply to that trader in securities for state purposes with respect to that trade or business, a separate election for state purposes with respect to that trade or business shall not be allowed under paragraph (3) of subdivision (e) of Section 23051.5, and the federal election shall be binding for purposes of this part.",
    "(2) If a taxpayer fails to make, or has not previously made, an election for federal purposes under Section 475(f)(1) of the Internal Revenue Code, relating to election of mark to market for traders in securities, to have Section 475 of the Internal Revenue Code apply to a trade or business, an election under Section 475(f)(1) of the Internal Revenue Code shall not be allowed for state purposes with respect to that trade or business, Section 475 of the Internal Revenue Code shall not apply to that trader in securities for state purposes with respect to that trade or business, and a separate election for state purposes shall not be allowed under paragraph (3) of subdivision (e) of Section 23051.5.",
    "(e) (1) If a taxpayer has, at any time, made an election for federal purposes under Section 475(f)(2) of the Internal Revenue Code, relating to election of mark to market for traders in commodities, to have Section 475 of the Internal Revenue Code apply to a trade or business, Section 475 of the Internal Revenue Code shall apply to that trader in commodities for state purposes with respect to that trade or business, a separate election for state purposes with respect to that trade or business shall not be allowed under paragraph (3) of subdivision (e) of Section 23051.5, and the federal election with respect to that trade or business shall be binding for purposes of this part.",
    "(2) If a taxpayer fails to make, or has not previously made, an election for federal purposes under Section 475(f)(2) of the Internal Revenue Code, relating to election of mark to market for traders in commodities, to have Section 475 of the Internal Revenue Code apply to a trade or business, an election under Section 475(f)(2) of the Internal Revenue Code shall not be allowed for state purposes with respect to that trade or business, Section 475 of the Internal Revenue Code shall not apply to that trader in commodities for state purposes with respect to that trade or business, and a separate election for state purposes with respect to that trade or business shall not be allowed under paragraph (3) of subdivision (e) of Section 23051.5.",
    "(f) (1) An election under Section 475(e) or (f) of the Internal Revenue Code made for federal purposes with respect to a taxable year beginning before January 1, 1998, shall be treated as having been made for state purposes with respect to the first taxable year beginning on or after January 1, 1998.",
    "(2) Section 1001(d)(4)(B) of the Taxpayer Relief Act of 1997 (Public Law 105-34), relating to the effective date for election of mark to market by securities traders and traders and dealers in commodities, is modified to provide that the requirement for timely identification shall be treated as timely made for state purposes if that identification is treated as timely made for federal purposes, and the amount taken into account under Section 481 of the Internal Revenue Code of 1986 shall be taken into account ratably over the four-taxable-year period beginning with the first taxable year beginning on or after January 1, 1998.",
    "(g) In the case of any taxpayer required to change its method of accounting by the enactment of the act amending this subdivision, incorporating by reference to the amendments made by Section 7003 of the Internal Revenue Service Restructuring and Reform Act of 1998 (Public Law 105-206) to Section 475 of the Internal Revenue Code, each of the following shall apply for purposes of this part, Part 10 (commencing with Section 17001), or Part 10.2 (commencing with Section 18401):",
    "(1) The change shall be treated as initiated by the taxpayer.",
    "(2) The change shall be treated as made with the consent of the Franchise Tax Board.",
    "(3) The taxpayer shall not be required to change its method of accounting until the first taxable year beginning on or after January 1, 2002.",
    "(4) The net amount of the adjustments required to be taken into account by the taxpayer under Chapter 13 (commencing with Section 24631) shall be taken into account ratably over the three taxable year period beginning with that taxpayer’s first taxable year beginning on or after January 1, 2002."]
  -- CA:17570@RTC17570.20023525
  | .tax17570 =>
    ["(a) Section 13233(c)(2)(C) of the Revenue Reconciliation Act of 1993 (Public Law 103-66), relating to the effective date for changes in the mark to market accounting method for securities dealers, is modified to provide that the amount taken into account under Section 481 of the Internal Revenue Code of 1986 shall be taken into account ratably over the five-taxable-year period beginning with the first taxable year beginning on or after January 1, 1997.",
    "(b) In the case of any taxpayer required by the enactment of the act adding this subdivision, which act incorporated by reference the amendments made by Section 7003 of the Internal Revenue Service Restructuring and Reform Act of 1998 (Public Law 105-206) to Section 475 of the Internal Revenue Code, for taxable years beginning on or after January 1, 2002, to change its method of accounting on its first taxable year beginning on or after January 1, 2002, then each of the following shall apply for purposes of this part, Part 10.2 (commencing with Section 18401), and Part 11 (commencing with Section 23001):",
    "(1) The change shall be treated as initiated by the taxpayer.",
    "(2) The change shall be treated as made with the consent of the Franchise Tax Board.",
    "(3) The taxpayer shall not be required to make a change in the method of accounting until the first taxable year beginning on or after January 1, 2002.",
    "(4) The net amount of the adjustments required to be taken into account by the taxpayer under Chapter 6 (commencing with Section 17551) shall be taken into account ratably over the three taxable year period beginning with that taxpayer’s first taxable year beginning on or after January 1, 2002.",
    "(c) (1) If a taxpayer has, at any time, made an election for federal purposes under Section 475(e) of the Internal Revenue Code, relating to election of mark to market for dealers in commodities, to have Section 475 of the Internal Revenue Code apply, Section 475 of the Internal Revenue Code shall apply to that dealer in commodities for state purposes, a separate election for state purposes shall not be allowed under paragraph (3) of subdivision (e) of Section 17024.5, and the federal election shall be binding for purposes of this part.",
    "(2) If a taxpayer fails to make, or has not previously made, an election for federal purposes under Section 475(e) of the Internal Revenue Code, relating to election of mark to market for dealers in commodities, to have Section 475 of the Internal Revenue Code apply, an election under Section 475(e) of the Internal Revenue Code shall not be allowed for state purposes, Section 475 of the Internal Revenue Code shall not apply to that dealer in commodities for state purposes, and a separate election for state purposes shall not be allowed under paragraph (3) of subdivision (e) of Section 17024.5.",
    "(d) (1) If a taxpayer has, at any time, made an election for federal purposes under Section 475(f)(1) of the Internal Revenue Code, relating to election of mark to market for traders in securities, to have Section 475 of the Internal Revenue Code apply to a trade or business, Section 475 of the Internal Revenue Code shall apply to that trader in securities for state purposes with respect to that trade or business, a separate election for state purposes with respect to that trade or business shall not be allowed under paragraph (3) of subdivision (e) of Section 17024.5, and the federal election shall be binding for purposes of this part.",
    "(2) If a taxpayer fails to make, or has not previously made, an election for federal purposes under Section 475(f)(1) of the Internal Revenue Code, relating to election of mark to market for traders in securities, to have Section 475 of the Internal Revenue Code apply to a trade or business, an election under Section 475(f)(1) of the Internal Revenue Code shall not be allowed for state purposes with respect to that trade or business, Section 475 of the Internal Revenue Code shall not apply to that trader in securities for state purposes with respect to that trade or business, and a separate election for state purposes shall not be allowed under paragraph (3) of subdivision (e) of Section 17024.5.",
    "(e) (1) If a taxpayer has, at any time, made an election for federal purposes under Section 475(f)(2) of the Internal Revenue Code, relating to election of mark to market for traders in commodities, to have Section 475 of the Internal Revenue Code apply to a trade or business, Section 475 of the Internal Revenue Code shall apply to that trader in commodities for state purposes with respect to that trade or business, a separate election for state purposes with respect to that trade or business shall not be allowed under paragraph (3) of subdivision (e) of Section 17024.5, and the federal election with respect to that trade or business shall be binding for purposes of this part.",
    "(2) If a taxpayer fails to make, or has not previously made, an election for federal purposes under Section 475(f)(2) of the Internal Revenue Code, relating to election of mark to market for traders in commodities, to have Section 475 of the Internal Revenue Code apply to a trade or business, an election under Section 475(f)(2) of the Internal Revenue Code shall not be allowed for state purposes with respect to that trade or business, Section 475 of the Internal Revenue Code shall not apply to that trader in commodities for state purposes with respect to that trade or business, and a separate election for state purposes with respect to that trade or business shall not be allowed under paragraph (3) of subdivision (e) of Section 17024.5.",
    "(f) (1) An election under Section 475(e) or (f) of the Internal Revenue Code made for federal purposes with respect to a taxable year beginning before January 1, 1998, shall be treated as having been made for state purposes with respect to the first taxable year beginning on or after January 1, 1998.",
    "(2) Section 1001(d)(4)(B) of the Taxpayer Relief Act of 1997 (Public Law 105-34), relating to the effective date for election of mark to market by securities traders and traders and dealers in commodities, is modified to provide that the requirement for timely identification shall be treated as timely made for state purposes if that identification is treated as timely made for federal purposes, and the amount taken into account under Section 481 of the Internal Revenue Code of 1986 shall be taken into account ratably over the four-taxable-year period beginning with the first taxable year beginning on or after January 1, 1998."]
  -- CA:24721@RTC24721.2025231115
  | .tax24721 =>
    ["(a) Section 481 of the Internal Revenue Code, relating to adjustments required by changes in method of accounting, shall apply, except as otherwise provided.",
    "(b) Section 481(d) of the Internal Revenue Code, relating to adjustments attributable to conversion from “S” corporation to “C” corporation, shall not apply."]
  -- CA:24667@RTC24667.200280719
  | .tax24667 =>
    ["(a) (1) Sections 453, 453A, and 453B of the Internal Revenue Code, relating to installment method, special rules for nondealers, and gain or loss on disposition of installment obligations, respectively, shall apply, except as otherwise provided.",
    "(2) Sections 811(c)(4), 811(c)(6), and 811(c)(7) of Public Law 99-514, as modified by Section 1008(f) of Public Law 100-647, shall apply to each taxable year beginning on or after January 1, 1988.",
    "(3) Section 812 of Public Law 99-514, relating to the disallowance of use of the installment method for certain obligations, as modified by Section 1008(g) of Public Law 100-647, shall apply to each taxable year beginning on or after January 1, 1988.",
    "(b) For purposes of subdivision (a), any references in the Internal Revenue Code to sections that have not been incorporated into this part by reference shall be deemed to refer to the corresponding section, if any, of this part.",
    "(c) In the case of any taxpayer who made sales under a revolving credit plan and was on the installment method under former Section 24667 or 24668 for the taxpayer’s last taxable year beginning before January 1, 1988, the provisions of this section shall be treated as a change in method of accounting for the first taxable year beginning after December 31, 1987, and all of the following shall apply:",
    "(1) That change shall be treated as initiated by taxpayer.",
    "(2) That change shall be treated as having been made with the consent of the Franchise Tax Board.",
    "(3) The period for taking into account adjustments under Article 6 (commencing with Section 24721) by reason of that change shall not exceed four years.",
    "(d) The repeal of Section 453C of the Internal Revenue Code by Section 10202(a) of Public Law 100-203, relating to repeal of the proportionate disallowance of the installment method, shall apply to dispositions on or after January 1, 1990, in taxable years beginning on or after January 1, 1990.",
    "(e) (1) In the case of any installment obligations to which Section 453(l)(2)(B) of the Internal Revenue Code applies, in lieu of the provisions of Section 453(l)(3)(A) of the Internal Revenue Code, the “tax” (as defined by subdivision (a) of Section 23036) for any taxable year for which payment is received on that obligation shall be increased by the amount of interest determined in the manner provided under Section 453(l)(3)(B) of the Internal Revenue Code.",
    "(2) Sections 10202 and 10204 of Public Law 100-203, are modified to provide for each of the following:",
    "(A) Section 10202 shall apply to dispositions in taxable years beginning on or after January 1, 1990.",
    "(B) Section 10204 shall apply to costs incurred in taxable years beginning on or after January 1, 1990.",
    "(C) Any adjustments required by Section 481 of the Internal Revenue Code shall be included in gross income as follows:",
    "(i) Fifty percent in the first taxable year beginning on or after January 1, 1990.",
    "(ii) Fifty percent in the second taxable year beginning on or after January 1, 1990.",
    "(f) (1) The amendments to Section 453A of the Internal Revenue Code made by Section 2004 of Public Law 100-647, relating to special rules for nondealers, shall apply to each taxable year beginning on or after January 1, 1990.",
    "(2) In the case of any installment obligation to which Section 453A of the Internal Revenue Code applies and which is outstanding as of the close of the taxable year, in lieu of the provisions of Section 453A(c)(1) of the Internal Revenue Code, the “tax” (as defined by subdivision (a) of Section 23036) for the taxable year shall be increased by the amount of interest determined in the manner provided under Section 453A(c)(2) of the Internal Revenue Code.",
    "(3) The provisions of Section 453A(c)(3)(B) of the Internal Revenue Code, relating to the maximum rate used in calculating the deferred tax liability, are modified to refer to the maximum rate of tax imposed under Section 23151, 23186, or 23802, whichever applies, in lieu of the maximum rate of tax imposed under Section 1 or 11 of the Internal Revenue Code."]
  -- CA:24672@RTC24672.199695251
  | .tax24672 =>
    ["(a) Where a taxpayer reports income arising from the sale or other disposition of property as provided in this article, and the entire income therefrom has not been reported prior to the year that the taxpayer ceases to be subject to the tax imposed by Chapter 2 (commencing with Section 23101) or Chapter 3 (commencing with Section 23501), the unreported income shall be included in the measure of the tax for the last year in which the taxpayer is subject to the tax imposed by Chapter 2 (commencing with Section 23101) or Chapter 3 (commencing with Section 23501).",
    "(b) Subdivision (a) shall not be applicable where the installment obligation is transferred pursuant to a reorganization (as defined in Section 368(a) of the Internal Revenue Code) to another taxpayer that is a party to the reorganization (as defined in Section 368(b) of the Internal Revenue Code) subject to tax under the same chapter as the transferor, or is transferred to any exempt nonprofit cemetery corporation as defined in Section 23701c of this code.",
    "(c) The determination of any deficiency resulting from this section shall be made under Article 3 (commencing with Section 19032) of Chapter 4 of Part 10.2, but the period of limitation under that article, and the accrual of interest under Article 6 (commencing with Section 19101) of Chapter 4 of Part 10.2, shall commence on the date the taxpayer ceases to be subject to the tax imposed by Chapter 2 (commencing with Section 23101) or Chapter 3 (commencing with Section 23501)."]
  -- CA:24673.2@RTC24673.2.2025231114
  | .tax24673z2 =>
    ["(a) Section 460 of the Internal Revenue Code, relating to special rules for long-term contracts, shall apply, except as otherwise provided.",
    "(b) (1) Section 804(d) of Public Law 99-514, relating to the effective date of modifications in the method of accounting for long-term contracts, shall apply to taxable years beginning on or after January 1, 1987.",
    "(2) In the case of a contract entered into after February 28, 1986, during a taxable year beginning before January 1, 1987, an adjustment to income shall be made upon completion of the contract, if necessary, to correct any underreporting or overreporting of income, for purposes of this part, resulting from differences between state and federal law for the taxable year in which the contract began.",
    "(c) (1) The amendments to Section 460 of the Internal Revenue Code made by Section 10203 of Public Law 100-203, relating to a reduction in the percentage of items taken into account under the completed contract method, shall apply to each taxable year beginning on or after January 1, 1990.",
    "(2) In the case of a contract entered into after October 13, 1987, during a taxable year beginning before January 1, 1990, an adjustment to income shall be made upon completion of the contract, if necessary, to correct any underreporting or overreporting of income, for purposes of this part, resulting from differences between state and federal law for each taxable year beginning prior to January 1, 1990.",
    "(d) (1) The amendments to Section 460 of the Internal Revenue Code made by Section 5041 of Public Law 100-647, relating to a reduction in the percentage of items taken into account under the completed contract method, shall apply to each taxable year beginning on or after January 1, 1990.",
    "(2) In the case of a contract entered into after June 20, 1988, during a taxable year beginning before January 1, 1990, an adjustment to income shall be made upon completion of the contract, if necessary, to correct any underreporting or overreporting of income, for purposes of this part, resulting from differences between state and federal law for each taxable year beginning prior to January 1, 1990.",
    "(e) (1) The amendments to Section 460 of the Internal Revenue Code made by Section 7621 of Public Law 101-239, relating to the repeal of the completed contract method of accounting for long-term contracts, shall apply to each taxable year beginning on or after January 1, 1990.",
    "(2) In the case of a contract entered into after July 10, 1989, during a taxable year beginning on or before January 1, 1990, an adjustment to income shall be made upon completion of the contract, if necessary, to correct any underreporting or overreporting of income, for purposes of this part, resulting from differences between state and federal law for each taxable year beginning prior to January 1, 1990.",
    "(f) For purposes of applying paragraphs (2) to (6), inclusive, of Section 460(b) of the Internal Revenue Code, relating to the look-back method, any adjustment to income computed under paragraph (2) of subdivision (b), (c), (d), or (e) shall be deemed to have been reported in the taxable year from which the adjustment arose, rather than the taxable year in which the contract was completed.",
    "(g) (1) For contracts entered into on or after the effective date of the act adding this subdivision, the amendments made by Section 13102(d) of the Tax Cuts and Jobs Act, 2017 (Public Law 115-97) to Section 460 of the Internal Revenue Code, relating to special rules for long-term contracts, shall apply, except as otherwise provided.",
    "(2) For contracts entered into on or after the effective date of the act adding this subdivision, the amendments made by Section 13102(e)(3) of the Tax Cuts and Jobs Act, 2017 (Public Law 115-97), relating to exemption from percentage completion for long-term contracts, shall apply, expect as otherwise provided.",
    "(3) (A) Any change in method of accounting made pursuant to this paragraph shall be treated for purposes of applying Section 24721, as initiated by the taxpayer and made with the consent of the Franchise Tax Board.",
    "(B) Section 13102(e)(1) of the Tax Cuts and Jobs Act, 2017 (Public Law 115-97) does not apply to this subdivision.",
    "(C) Notwithstanding subparagraph (B), a taxpayer may elect to apply the provisions of this subdivision, where otherwise allowed, to contracts entered into on or after January 1, 2018, in taxable years ending after January 1, 2018.",
    "(h) The amendments to Section 460(c)(6)(B)(ii) of the Internal Revenue Code made by Section 143(a)(2) and Section 143(b)(6)(I) of Public Law 114-113, relating to the special rule for federal long-term contracts, shall not apply."]
  -- CA:17564@RTC17564.202523155
  | .tax17564 =>
    ["(a) Long-term contracts shall be accounted for in accordance with the special rules set forth in Section 460 of the Internal Revenue Code.",
    "(b) (1) The provisions of Section 804(d) of Public Law 99-514, relating to the effective date of modifications in the method of accounting for long-term contracts, shall be applicable to taxable years beginning on or after January 1, 1987.",
    "(2) In the case of a contract entered into after February 28, 1986, during a taxable year beginning before January 1, 1987, an adjustment to income shall be made upon completion of the contract, if necessary, to correct any underreporting or overreporting of income, for purposes of this part, resulting from differences between state and federal law for the taxable year in which the contract began.",
    "(c) (1) The amendments to Section 460 of the Internal Revenue Code made by Section 10203 of Public Law 100-203, relating to a reduction in the percentage of items taken into account under the completed contract method, shall apply to taxable years beginning on or after January 1, 1990.",
    "(2) In the case of a contract entered into after October 13, 1987, during a taxable year beginning before January 1, 1990, an adjustment to income shall be made upon completion of the contract, if necessary, to correct any underreporting or overreporting of income, for purposes of this part, resulting from differences between California and federal law for taxable years beginning prior to January 1, 1990.",
    "(d) (1) The amendments to Section 460 of the Internal Revenue Code made by Section 5041 of Public Law 100-647, relating to a reduction in the percentage of items taken into account under the completed contract method, shall apply to taxable years beginning on or after January 1, 1990.",
    "(2) In the case of a contract entered into after June 20, 1988, during a taxable year beginning before January 1, 1990, an adjustment to income shall be made upon completion of the contract, if necessary, to correct any underreporting or overreporting of income, for purposes of this part, resulting from differences between California and federal law for taxable years beginning prior to January 1, 1990.",
    "(e) (1) The amendments to Section 460 of the Internal Revenue Code made by Section 7621 of Public Law 101-239, relating to the repeal of the completed contract method of accounting for long-term contracts, shall apply to taxable years beginning on or after January 1, 1990.",
    "(2) In the case of a contract entered into after July 10, 1989, during a taxable year beginning before January 1, 1990, an adjustment to income shall be made upon completion of the contract, if necessary, to correct any underreporting or overreporting of income, for purposes of this part, resulting from differences between California and federal law for taxable years beginning prior to January 1, 1990.",
    "(f) For purposes of applying paragraphs (2) to (6), inclusive, of Section 460(b) of the Internal Revenue Code, relating to the look-back method, any adjustment to income computed under paragraph (2) of subdivision (b), (c), (d), or (e) shall be deemed to have been reported in the taxable year from which the adjustment arose, rather than the taxable year in which the contract was completed.",
    "(g) (1) For contracts entered into on or after the effective date of the act adding this subdivision, the amendments made by Section 13102(d) of the Tax Cuts and Jobs Act, 2017 (Public Law 115-97) to Section 460 of the Internal Revenue Code, relating to special rules for long-term contracts, shall apply, except as otherwise provided.",
    "(2) For contracts entered into on or after the effective date of the act adding this subdivision, the amendments made by Section 13102(e)(3) of the Tax Cuts and Jobs Act, 2017 (Public Law 115-97), relating to exemption from percentage completion for long-term contracts, shall apply, except as otherwise provided.",
    "(3) (A) Any change in method of accounting made pursuant to this section shall be treated for purposes of applying Section 481 of the Internal Revenue Code, as applicable for California purposes under Section 17551, as initiated by the taxpayer and made with the consent of the Franchise Tax Board.",
    "(B) Section 13102(e)(1) of the Tax Cuts and Jobs Act, 2017 (Public Law 115-97) does not apply to this subdivision.",
    "(C) Notwithstanding subparagraph (B), a taxpayer may elect to apply the provisions of this subdivision, where otherwise allowed, to contracts entered into on or after January 1, 2018, in taxable years ending after January 1, 2018.",
    "(h) The amendments to Section 460(c)(6)(B)(ii) of the Internal Revenue Code made by Section 143(a)(2) and Section 143(b)(6)(I) of Public Law 114-113, relating to the special rule for federal long-term contracts, shall not apply."]
  -- CA:24674@RTC24674.2000862184
  | .tax24674 =>
    ["(a) If, in the case of a taxpayer owning any non-interest-bearing obligation issued at a discount and redeemable for fixed amounts increasing at stated intervals the increase in the redemption price of such obligation occurring in the taxable year does not (under the method of accounting used in computing its income) constitute income to it in such year, such taxpayer may, at its election made in its return for any taxable year, treat such increase as income received in such taxable year. If any such election is made with respect to any such obligation, it shall apply also to all such obligations owned by the taxpayer at the beginning of the first taxable year to which it applies and to all such obligations thereafter acquired by it and shall be binding for all subsequent taxable years, unless on application by the taxpayer the Franchise Tax Board permits it, subject to such conditions as the Franchise Tax Board deems necessary, to change to a different method.",
    "(b) In the case of any obligation—",
    "(1) Of the United States; or",
    "(2) Of a state, a territory, or a possession of the United States, or any political subdivision of any of the foregoing, or of the District of Columbia,",
    "which is issued on a discount basis and payable without interest at a fixed maturity date not exceeding one year from the date of issue, the amount of discount at which such obligation is originally sold shall not be considered to accrue until the date on which such obligation is paid at maturity, sold, or otherwise disposed of."]
  -- CA:24676@RTC24676.2000862186
  | .tax24676 =>
    ["(a) Prepaid subscription income to which this section applies shall be included in gross income for the taxable years during which the liability described in subsection (d)(2) exists.",
    "(b) In the case of any prepaid subscription income to which this section applies—",
    "(1) If the liability described in subsection (d)(2) ends, then so much of such income as was not includable in gross income under subsection (a) for preceding taxable years shall be included in gross income for the taxable year in which the liability ends.",
    "(2) If the taxpayer ceases to be subject to tax measured by net income imposed under Chapter 2 (commencing at Section 23101) or Chapter 3 (commencing at Section 23501) of this part, then so much of such income as was not includable in gross income under subsection (a) for preceding taxable years shall be included in the measure of tax for the last year in which the taxpayer is subject to the tax measured by net income imposed under Chapter 2 or Chapter 3 of this part.",
    "(c) (1) This section shall apply to prepaid subscription income if and only if the taxpayer makes an election under this section with respect to the trade or business in connection with which such income is received. The election shall be made in such manner as the Franchise Tax Board may by regulations prescribe. No election may be made with respect to a trade or business if in computing net income the cash receipts and disbursements method of accounting is used with respect to such trade or business.",
    "(2) An election made under this section shall apply to all prepaid subscription income received in connection with the trade or business with respect to which the taxpayer has made the election; except that the taxpayer may, to the extent permitted under regulations prescribed by the Franchise Tax Board, include in gross income for the taxable year of receipt the entire amount of any prepaid subscription income if the liability from which it arose is to end within 12 months after the date of receipt. An election made under this section shall not apply to any prepaid subscription income received before the first taxable year for which the election is made.",
    "(3) (A) A taxpayer may, with the consent of the Franchise Tax Board, make an election under this section at any time.",
    "(B) A taxpayer may, without the consent of the Franchise Tax Board, make an election under this section for his first taxable year (i) which begins after December 31, 1960, and (ii) in which it receives prepaid subscription income in the trade or business. Such election shall be made not later than the time prescribed by law for filing the return for the taxable year (including extensions thereof) with respect to which such election is made.",
    "(4) An election under this section shall be effective for the taxable year with respect to which it is first made and for all subsequent taxable years, unless the taxpayer secures the consent of the Franchise Tax Board to the revocation of such election. For purposes of this part, the computation of net income under an election made under this section shall be treated as a method of accounting.",
    "(d) For purposes of this section—",
    "(1) The term “prepaid subscription income” means any amount (includable in gross income) which is received in connection with, and is directly attributable to, a liability which extends beyond the close of the taxable year in which such amount is received, and which is income from a subscription to a newspaper, magazine, or other periodical.",
    "(2) The term “liability” means a liability to furnish or deliver a newspaper, magazine, or other periodical.",
    "(3) Prepaid subscription income shall be treated as received during the taxable year for which it is includable in gross income under Section 24661 (without regard to this section).",
    "(e) Notwithstanding the provisions of this section, any taxpayer who has, for taxable years prior to the first taxable year to which this section applies, reported his income under an established and consistent method or practice of accounting for prepaid subscription income (to which this section would apply if an election were made) may continue to report his income for taxable years to which this part applies in accordance with such method or practice."]
  -- CA:24676.5@RTC24676.5.2000862187
  | .tax24676z5 =>
    ["(a) A taxpayer who is on an accrual method of accounting may elect not to include in the gross income for the taxable year the income attributable to the qualified sale of any magazine, paperback, or record which is returned to the taxpayer before the close of the merchandise return period.",
    "(b) For purposes of this section—",
    "(1) The term “magazine” includes any other periodical.",
    "(2) The term “paperback” means any book which has a flexible outer cover and the pages of which are affixed directly to such outer cover. Such term does not include a magazine.",
    "(3) The term “record” means a disc, tape, or similar object on which musical, spoken, or other sounds are recorded.",
    "(4) If a taxpayer makes qualified sales of more than one category of merchandise in connection with the same trade or business, this section shall be applied as if the qualified sales of each such category were made in connection with a separate trade or business. For purposes of the preceding sentence, magazines, paperbacks, and records shall each be treated as a separate category of merchandise.",
    "(5) A sale of a magazine, paperback, or record is a qualified sale if—",
    "(A) At the time of sale, the taxpayer has a legal obligation to adjust the sales price of such magazine, paperback, or record if it is not resold, and",
    "(B) The sales price of such magazine, paperback, or record is adjusted by the taxpayer because of a failure to resell it.",
    "(6) The amount excluded under this section with respect to any qualified sale shall be the lesser of—",
    "(A) The amount covered by the legal obligation described in paragraph (5)(A), or",
    "(B) The amount of the adjustment agreed to by the taxpayer before the close of the merchandise return period.",
    "(7) (A) Except as provided in subparagraph (B), the term “merchandise return period” means, with respect to any taxable year—",
    "(i) In the case of magazines, the period of 2 months and 15 days first occurring after the close of the taxable year, or",
    "(ii) In the case of paperbacks and records, the period of 4 months and 15 days first occurring after the close of the taxable year.",
    "(B) The taxpayer may select a shorter period than the applicable period set forth in subparagraph (A).",
    "(C) Any change in the merchandise return period shall be treated as a change in the method of accounting.",
    "(8) As prescribed by the Franchise Tax Board, the taxpayer may substitute, for the physical return of magazines, paperbacks, or records required by subdivision (a), certification or other evidence that the magazine, paperback, or record has not been resold and will not be resold if such evidence—",
    "(A) Is in the possession of the taxpayer at the close of the merchandise return period, and",
    "(B) Is satisfactory to the Franchise Tax Board.",
    "(9) A repurchase by the taxpayer shall be treated as an adjustment of the sales price rather than as a resale.",
    "(c) (1) This section shall apply to qualified sales of magazines, paperbacks, or records, as the case may be, if and only if the taxpayer makes an election under this section with respect to the trade or business in connection with which such sales are made. An election under this section may be made without the consent of the Franchise Tax Board. The election shall be made in such manner as the Franchise Tax Board may prescribe and shall be made for any taxable year not later than the time prescribed by law for filing the return for such taxable year (including extensions thereof).",
    "(2) An election made under this section shall apply to all qualified sales of magazines, paperbacks, or records, as the case may be, made in connection with the trade or business with respect to which the taxpayer has made the election.",
    "(3) An election under this section shall be effective for the taxable year for which it is made and for all subsequent taxable years, unless the taxpayer secures the consent of the Franchise Tax Board to the revocation of such election.",
    "(4) Except to the extent inconsistent with the provisions of this section, for purposes of this subtitle, the computation of taxable income under an election made under this section shall be treated as a method of accounting.",
    "(d) In applying Section 24723 with respect to any election under this section which applies to magazines, the period of taking into account any decrease in taxable income resulting from the application of subdivision (b) of Section 24721 shall be the taxable year for which the election is made and the four succeeding taxable years.",
    "(e) (1) In the case of any election under this section which applies to paperbacks or records, in lieu of applying Sections 24721 through 24725, the taxpayer shall establish a suspense account for the trade or business for the taxable year for which the election is made.",
    "(2) The opening balance of the account described in paragraph (1) for the first taxable year to which the election applies shall be the largest dollar amount of returned merchandise which would have been taken into account under this section for any of the three immediately preceding taxable years if this section had applied to such preceding three taxable years. This paragraph and paragraph (3) shall be applied by taking into account only amounts attributable to the trade or business for which such account is established.",
    "(3) At the close of each taxable year the suspense account shall be—",
    "(A) Reduced by the excess (if any) of—",
    "(i) The opening balance of the suspense account for the taxable year, over",
    "(ii) The amount excluded from gross income for the taxable year under subdivision (a), or",
    "(B) Increased (but not in excess of the initial opening balance) by the excess (if any) of—",
    "(i) The amount excluded from gross income for the taxable year under subdivision (a), over",
    "(ii) The opening balance of the account for the taxable year.",
    "(4) (A) In the case of any reduction under paragraph (3)(A) in the account for the taxable year, an amount equal to such reduction shall be excluded from gross income for such taxable year.",
    "(B) In the case of any increase under paragraph (3)(B) in the account for the taxable year, an amount equal to such increase shall be included in gross income for such taxable year.",
    "If the initial opening balance exceeds the dollar amount of returned merchandise which would have been taken into account under subdivision (a) for the taxable year preceding the first taxable year for which the election is effective if this section had applied to such preceding taxable year, then an amount equal to the amount of such excess shall be included in gross income for such first taxable year.",
    "(5) The application of this subdivision with respect to a taxpayer which is a party to any transaction with respect to which there is nonrecognition of gain or loss to any party to the transaction by reason of Chapter 8 shall be determined as prescribed by the Franchise Tax Board.",
    "(6) The amendments to this section made by the 1979–80 Regular Session of the Legislature shall apply to taxable years beginning on or after October 1, 1979."]
  -- CA:24677@RTC24677.2000862188
  | .tax24677 =>
    ["(a) If an amount representing damages is received or accrued by a corporation during a taxable year as a result of an award in a civil action for breach of contract or breach of a fiduciary duty or relationship, then the tax attributable to the inclusion in gross income for the taxable year of that part of the amount that would have been received or accrued by the corporation in a prior taxable year or years but for the breach of contract, or breach of a fiduciary duty or relationship, shall not be greater than the aggregate of the increases in taxes that would have resulted had that part been included in gross income for that prior taxable year or years.",
    "(b) A corporation in computing the tax shall be entitled to deduct all credits and deductions for depletion, depreciation, and other items to which it would have been entitled, had the income been received or accrued by the corporation in the year during which it would have received or accrued it, except for the breach of contract or for the breach of fiduciary duty or relationship. The credits, deductions, or other items referred to in the prior sentence, attributable to property, shall be allowed only with respect to that part of the award which represents the corporation’s share of income from the actual operation of the property.",
    "(c) Subdivision (a) shall not apply unless the amount representing damage is three thousand dollars ($3,000) or more."]
  -- CA:24678@RTC24678.2000862189
  | .tax24678 =>
    ["(a) If an amount representing damages is received or accrued during a taxable year as a result of an award in, or settlement of, a civil action brought under Section 4 of the act entitled “An act to supplement existing laws against unlawful restraints and monopolies, and for other purposes,” approved October 15, 1914 (commonly known as the Clayton Act), for injuries sustained by a corporation in its business or property by reason of anything forbidden in the antitrust laws, then the tax attributable to the inclusion of that amount in gross income for the taxable year shall not be greater than the aggregate of the increases in taxes which would have resulted if that amount had been included in gross income in equal installments for each month during the period in which the injuries were sustained by the corporation.",
    "(b) This section shall apply to taxable years ending after June 23, 1961, but only with respect to amounts received or accrued after that date as a result of awards or settlements made after that date."]
  -- CA:24690@RTC24690.2000862191
  | .tax24690 =>
    ["(a) The provisions of Section 468A of the Internal Revenue Code, relating to special rules for nuclear decommissioning costs, shall be applicable, except as otherwise provided.",
    "(b) The deduction allowed for the 1987 taxable year may include contributions to a fund that are required to bring the balance in that fund up to the balance it would have contained if allowable contributions had been made for the 1985 and 1986 taxable years.",
    "(c) The provisions of Section 468A(e)(2) of the Internal Revenue Code, which impose a tax upon the gross income of the Nuclear Decommissioning Reserve Fund, shall be modified for purposes of this part to provide that a tax shall be imposed upon the gross income of that fund for any taxable year at a rate equal to the rate in effect for that taxable year under Section 23501. The income tax imposed upon the gross income of the fund by this section is in lieu of any other tax imposed by this part or Part 10 (commencing with Section 17001) upon or measured by that income."]
  -- CA:24692@RTC24692.201915927
  | .tax24692 =>
    ["(a) Section 469 of the Internal Revenue Code, relating to passive activity losses and credits limited, shall apply, except as otherwise provided.",
    "(b) Section 469(c)(7) of the Internal Revenue Code, relating to special rules for taxpayers in real property business, shall not apply.",
    "(c) Section 469(d)(2) of the Internal Revenue Code, relating to passive activity credits, is modified to refer to the following credits:",
    "(1) The credit for research expenses allowed by Section 23609.",
    "(2) The credit for clinical testing expenses allowed by Section 23609.5.",
    "(3) The credit for low-income housing allowed by Section 23610.5.",
    "(4) The credit for certain wages paid (targeted jobs) allowed by Section 23621.",
    "(d) Section 469(g)(1)(A) of the Internal Revenue Code is modified to provide that if all gain or loss realized on the disposition of the taxpayer’s entire interest in any passive activity (or former passive activity) is recognized, the excess of—",
    "(1) The sum of—",
    "(A) Any loss from that activity for that taxable year (determined after application of Section 469(b) of the Internal Revenue Code), plus",
    "(B) Any loss realized on that disposition, over",
    "(2) Net income or gain for the taxable year from all passive activities (determined without regard to losses described in paragraph (1)), shall be treated as a loss which is not from a passive activity.",
    "(e) (1) For purposes of applying Section 469(i) of the Internal Revenue Code, relating to the twenty-five thousand dollars ($25,000) offset for rental real estate activities, the dollar limitation specified in Section 469(i)(2) of the Internal Revenue Code, relating to dollar limitation, for the credit allowed under Section 23610.5, relating to low-income housing, shall not apply.",
    "(2) The amendments made to this subdivision by the act adding this paragraph shall apply to each taxable year beginning on or after January 1, 2020.",
    "(f) Section 502 of the Tax Reform Act of 1986 (Public Law 99-514) shall apply.",
    "(g) For each taxable year beginning on or after January 1, 1987, Section 10212 of Public Law 100-203, relating to treatment of publicly traded partnerships under Section 469 of the Internal Revenue Code, shall apply, except as otherwise provided.",
    "(h) The amendments to Section 469(k) of the Internal Revenue Code made by Section 2004 of Public Law 100-647, relating to separate application of section in case of publicly traded partnerships, shall apply to each taxable year beginning on or after January 1, 1990, except as otherwise provided."]
  -- CA:17561@RTC17561.201915925
  | .tax17561 =>
    ["(a) Section 469(c)(7) of the Internal Revenue Code, relating to special rules for taxpayers in real property business, shall not apply.",
    "(b) Section 469(d)(2) of the Internal Revenue Code, relating to passive activity credits, is modified to refer to the following credits:",
    "(1) The credit for research expenses allowed by Section 17052.12.",
    "(2) The credit for certain wages paid (targeted jobs) allowed by Section 17053.7.",
    "(3) The credit allowed by former Section 17057 (relating to clinical testing expenses).",
    "(4) The credit for low-income housing allowed by Section 17058.",
    "(c) Section 469(g)(1)(A) of the Internal Revenue Code is modified to provide that if all gain or loss realized on the disposition of the taxpayer’s entire interest in any passive activity (or former passive activity) is recognized, the excess of—",
    "(1) The sum of—",
    "(A) Any loss from that activity for that taxable year (determined after application of Section 469(b) of the Internal Revenue Code), plus",
    "(B) Any loss realized on that disposition, over",
    "(2) Net income or gain for the taxable year from all passive activities (determined without regard to losses described in paragraph (1)),",
    "shall be treated as a loss which is not from a passive activity.",
    "(d) (1) For purposes of applying the provisions of Section 469(i) of the Internal Revenue Code, relating to the twenty-five thousand dollars ($25,000) offset for rental real estate activities, the dollar limitation specified in Section 469(i)(2) of the Internal Revenue Code, relating to dollar limitation, for the credit allowed under Section 17058, relating to low-income housing, shall not apply.",
    "(2) The amendments made to this subdivision by the act adding this paragraph shall apply to each taxable year beginning on or after January 1, 2020.",
    "(e) Section 502 of the Tax Reform Act of 1986 (P.L. 99-514) shall apply.",
    "(f) For taxable years beginning on or after January 1, 1987, the provisions of Section 10212 of Public Law 100-203, relating to treatment of publicly traded partnerships under Section 469 of the Internal Revenue Code, shall be applicable."]
  -- CA:24693@RTC24693.199387773
  | .tax24693 =>
    ["(a) Section 468B of the Internal Revenue Code, relating to special rules for designated settlement funds, shall apply, except as otherwise provided.",
    "(b) Section 468B(b) of the Internal Revenue Code, which imposes a tax upon the designated settlement fund, shall be modified for purposes of this part to provide that a tax shall be imposed upon the gross income of the fund at a rate equal to the rate in effect for the taxable year under Section 23501. The income tax imposed upon the gross income of the fund by this section is in lieu of any other tax imposed by this part or Part 10 (commencing with Section 17001) upon or measured by that income."]
  -- CA:24871@RTC24871.201535938
  | .tax24871 =>
    ["(a) (1) Section 852(b)(1) of the Internal Revenue Code, relating to imposition of tax on regulated investment companies, shall not apply.",
    "(2) Every regulated investment company shall be subject to the taxes imposed under Chapter 2 (commencing with Section 23101) and Chapter 3 (commencing with Section 23501), except that its “net income” shall be equal to its “investment company income,” as defined in subdivision (b).",
    "(3) (A) Section 851(d)(2)(C)(i)(I) of the Internal Revenue Code is modified by substituting “$12,500” for “$50,000.”",
    "(B) Section 851(d)(2)(C)(i)(II) of the Internal Revenue Code is modified by substituting the phrase “the rate of tax specified in Section 23151” for the phrase “the highest rate of tax specified in section 11” contained therein.",
    "(C) Section 851(d)(2)(C)(iii) of the Internal Revenue Code, relating to administrative provisions, is modified by substituting the phrase “Article 3 of Part 10.2 (commencing with Section 19031), a tax imposed by this subparagraph shall be treated as a tax with respect to which the deficiency procedures of such article apply” for the phrase “subtitle F, a tax imposed by this subparagraph shall be treated as an excise tax with respect to which the deficiency procedures of such subtitle apply” contained therein.",
    "(D) Section 851(i)(2) of the Internal Revenue Code, relating to imposition of tax on failures, shall not apply.",
    "(b) “Investment company income” means investment company taxable income, as defined in Section 852(b)(2) of the Internal Revenue Code, modified as follows:",
    "(1) Section 852(b)(2)(A) of the Internal Revenue Code, relating to an exclusion for net capital gain, does not apply.",
    "(2) Section 852(b)(2)(B) of the Internal Revenue Code, relating to net operating losses, is modified to deny the deduction allowed under Sections 24416 and 24416.1, in lieu of denying the deduction allowed by Section 172 of the Internal Revenue Code.",
    "(3) In lieu of the provision of Section 852(b)(2)(C) of the Internal Revenue Code, relating to special deductions for corporations, no deduction shall be allowed under Sections 24402, 24406, 24410, and 25106.",
    "(4) The deduction for dividends paid, under Section 852(b)(2)(D) of the Internal Revenue Code, is modified to allow capital gain dividends and exempt interest dividends (to the extent that interest is included in gross income under this part) to be included in the computation of the deduction.",
    "(c) Section 852(b)(3)(A) of the Internal Revenue Code, relating to imposition of tax, shall not apply.",
    "(d) (1) Section 852(b)(5) of the Internal Revenue Code, relating to exempt-interest dividends, is modified by substituting the phrase “that, when held by an individual, the interest therefrom is exempt from taxation by this state” for the phrase “described in section 103(a)” contained therein.",
    "(2) Section 852(b)(5)(A)(iv)(V) of the Internal Revenue Code, relating to exempt interest, is modified by substituting the phrase “on obligations that, if held by an individual, is exempt from taxation by this state, over the amounts disallowed as deductions under subdivision (b) of Section 24360 or Section 24425” for the phrase “excludable from gross income under section 103(a) over the amounts disallowed as deductions under sections 265 and 171(a)(2)” contained therein.",
    "(3) Section 852(b)(5)(B) of the Internal Revenue Code, relating to treatment of exempt-interest dividends by shareholders, shall not apply.",
    "(e) Section 854 of the Internal Revenue Code, relating to limitations applicable to dividends received from regulated investment companies, is modified to refer to Sections 24402, 24406, 24410, and 25106, in lieu of Section 243 of the Internal Revenue Code.",
    "(f) Section 852(g)(1)(A) of the Internal Revenue Code is modified by substituting the phrase “subdivision (a) of Section 17145” for the phrase “the first sentence of subsection (b)(5)” contained therein."]
  -- CA:24872@RTC24872.200569173
  | .tax24872 =>
    ["(a) A real estate investment trust shall be deemed to have satisfied the distribution requirements of Section 857(a)(1) of the Internal Revenue Code for purposes of this part if it satisfies the distribution requirements of Section 857(a)(1) of the Internal Revenue Code for federal purposes.",
    "(b) (1) Section 857(b)(1) of the Internal Revenue Code, relating to imposition of tax on real estate investment trusts, shall not apply.",
    "(2) Every real estate investment trust shall be subject to the taxes imposed under Chapter 2 (commencing with Section 23101) and Chapter 3 (commencing with Section 23501), except that its “net income” shall be equal to its “real estate investment trust income,” as defined in subdivision (c).",
    "(c) “Real estate investment trust income” means real estate investment company taxable income, as defined in Section 857(b)(2) of the Internal Revenue Code, modified as follows:",
    "(1) In lieu of Section 857(b)(2)(A) of the Internal Revenue Code, relating to special deductions for corporations, no deduction shall be allowed under Section 24402.",
    "(2) Section 857(b)(2)(D) of the Internal Revenue Code, relating to an exclusion for an amount equal to the net income from foreclosure property, shall not apply.",
    "(3) Section 857(b)(2)(E) of the Internal Revenue Code, relating to a deduction for an amount equal to the tax imposed in the case of failure to meet certain requirements for the taxable year, shall not apply.",
    "(4) Section 857(b)(2)(F) of the Internal Revenue Code, relating to an exclusion for an amount equal to any net income derived from prohibited transactions, shall not apply.",
    "(d) Section 857(b)(3) of the Internal Revenue Code, relating to an alternative tax in case of capital gains, shall not apply.",
    "(e) Section 857(b)(4)(A) of the Internal Revenue Code, relating to the imposition of tax on income from foreclosure property, shall not apply.",
    "(f) Section 857(b)(5) of the Internal Revenue Code, relating to the imposition of tax in case of failure to meet certain requirements, shall not apply.",
    "(g) Section 857(b)(6)(A) of the Internal Revenue Code, relating to the imposition of tax on income from prohibited transactions, shall not apply.",
    "(h) Section 857(b)(7) of the Internal Revenue Code, relating to income from redetermined rents, redetermined deductions, and excess interest, shall not apply.",
    "(i) Section 857(c) of the Internal Revenue Code, relating to restrictions applicable to dividends received from real estate investment trusts, is modified to refer to Sections 24402, 24406, 24410, and 25106, in lieu of Section 243 of the Internal Revenue Code.",
    "(j) The amendments to this section by Chapter 878 of the Statutes of 1993 are clarifications of legislative intent and shall apply to taxable years beginning on or after January 1, 1987."]
  -- CA:24872.4@RTC24872.4.200318538
  | .tax24872z4 =>
    ["(a) Section 856(d)(7)(C)(ii) of the Internal Revenue Code is modified by substituting the phrase “if received by an organization described in subdivision (b) of Section 17651 of Part 10 or Section 23731” for the phrase “if received by an organization described in section 511(a)(2).”",
    "(b) (1) An election under Section 856(e)(5) of the Internal Revenue Code for federal income tax purposes is treated for purposes of this part as an election made by the real estate investment trust under Section 856(e)(5) of the Internal Revenue Code for state purposes and a separate election under paragraph (3) of subdivision (e) of Section 23051.5 is not allowed.",
    "(2) Any revocation of an election under Section 856(e)(5) of the Internal Revenue Code for federal income tax purposes is treated for purposes of this part as a revocation of the election made by the real estate investment trust under Section 856(e)(5) of the Internal Revenue Code for state purposes and a separate election under paragraph (3) of subdivision (e) of Section 23051.5 is not allowed with respect to the property for any subsequent taxable year.",
    "(3) If the real estate investment trust fails to make an election under Section 856(e)(5) of the Internal Revenue Code for federal income tax purposes with respect to any property, that property may not be treated for purposes of this part as foreclosure property, an election under Section 856(e)(5) of the Internal Revenue Code for state purposes with respect to that property is not allowed, and a separate election under paragraph (3) of subdivision (e) of Section 23051.5 is not allowed with respect to that property."]
  -- CA:24872.6@RTC24872.6.20171764
  | .tax24872z6 =>
    ["(a) A corporation, trust, or association that is a real estate investment trust for any taxable year for federal purposes under Part II (commencing with Section 856) of Subchapter M of Chapter 1 of Subtitle A of the Internal Revenue Code (as applicable for federal purposes for the taxable year) shall be a real estate investment trust for purposes of this part for the same taxable year.",
    "(b) A corporation, trust, or association that is not a real estate investment trust for any taxable year for federal purposes under Part II (commencing with Section 856) of Subchapter M of Chapter 1 of Subtitle A of the Internal Revenue Code (as applicable for federal purposes for the taxable year) shall not be a real estate investment trust for purposes of this part for the same taxable year.",
    "(c) (1) An election to be a real estate investment trust for federal purposes under Section 856(c)(1) of the Internal Revenue Code (as applicable for federal purposes for the taxable year) shall be treated, for purposes of Part 10 (commencing with Section 17001), Part 10.2 (commencing with Section 18401), and this part, as an election to be a real estate investment trust for state purposes for the same taxable year and a separate election under paragraph (3) of subdivision (e) of Section 23051.5 shall not be allowed.",
    "(2) (A) The termination or revocation of an election described in paragraph (1) for federal purposes under Section 856(g) of the Internal Revenue Code (as applicable for federal purposes for the taxable year) shall be treated, for purposes of Part 10 (commencing with Section 17001), Part 10.2 (commencing with Section 18401), and this part, as a termination or revocation, as the case may be, of an election described in paragraph (1) for state purposes and a separate termination or revocation of an election described in paragraph (1) under paragraph (3) of subdivision (e) of Section 23051.5 shall not be allowed.",
    "(B) Section 856(g)(5)(C) of the Internal Revenue Code shall not apply.",
    "(3) (A) Except as provided in subparagraph (B), this subdivision shall apply to any election to be a real estate investment trust that is effective for federal purposes for taxable years beginning on or after January 1, 2001.",
    "(B) Subparagraph (B) of paragraph (2) shall apply to taxable years beginning on or after January 1, 2005."]
  -- CA:24872.7@RTC24872.7.2000862198
  | .tax24872z7 =>
    ["(a) (1) (A) Whenever a penalty is imposed for federal purposes under Section 857(f)(2)(A) or (B) of the Internal Revenue Code, whichever is applicable, it shall be deemed that the real estate investment trust has failed to comply with the requirements of Section 857(f)(2)(A) or (B) of the Internal Revenue Code, whichever is applicable, for state purposes for that taxable year and a penalty equal to the penalty determined for federal purposes under Section 857(f)(2)(A) or (B) of the Internal Revenue Code, whichever is applicable, shall be imposed and shall be paid on notice and demand and in the same manner as tax.",
    "(B) No penalty shall be imposed under this paragraph if the Secretary of the Treasury, under Section 857(f)(2)(D) of the Internal Revenue Code, has determined that the failure to comply is due to reasonable cause and not to willful neglect.",
    "(2) (A) Whenever a penalty is imposed for federal purposes under Section 857(f)(2)(C) of the Internal Revenue Code it shall be deemed that the real estate investment trust has failed to comply with the requirements of Section 857(f)(2)(C) of the Internal Revenue Code for state purposes for that taxable year and an additional penalty equal to the penalty determined for federal purposes under Section 857(f)(2)(C) of the Internal Revenue Code shall be imposed and shall be paid on notice and demand and in the same manner as tax.",
    "(B) No penalty shall be imposed under this paragraph if the Secretary of the Treasury, under Section 857(f)(2)(D) of the Internal Revenue Code, has determined that the failure to comply is due to reasonable cause and not to willful neglect.",
    "(b) This section shall apply to taxable years beginning after August 5, 1997.",
    "(c) The amendments made to this section by the act adding this subdivision shall apply to taxable years beginning on or after January 1, 1998."]
  -- CA:24875@RTC24875.2011296286
  | .tax24875 =>
    ["(a) A financial asset securitization investment trust (FASIT) shall be subject to the minimum franchise tax imposed under Section 23153.",
    "(b) For purposes of Chapter 4 of Part 10.2 (commencing with Section 19001) the taxes imposed by this section shall be treated as taxes to which the deficiency procedures of that article apply."]
  -- CA:24876@RTC24876.2025231116
  | .tax24876 =>
    ["(a) The amendments made to Section 860E(a)(3)(B) of the Internal Revenue Code by Section 2303(a)(2)(C) of Public Law 116-136, relating to conforming amendments, shall not apply.",
    "(b) The amendments made to Section 860E(a)(4) of the Internal Revenue Code by Section 10101(a)(4)(B)(ii) of Public Law 117-169, relating to conforming adjustments, shall not apply."]
  -- CA:17088.1@RTC17088.1.202523114
  | .tax17088z1 =>
    ["(a) The amendments made to Section 860E(a)(3)(B) of the Internal Revenue Code by Section 2303(a)(2)(C) of Public Law 116-136, relating to conforming amendments, shall not apply.",
    "(b) The amendments made to Section 860E(a)(4) of the Internal Revenue Code by Section 10101(a)(4)(B)(ii) of Public Law 117-169, relating to conforming adjustments, shall not apply."]
  -- CA:24901@RTC24901.199760599
  | .tax24901 =>
    ["(a) The gain from the sale or other disposition of property shall be the excess of the amount realized therefrom over the adjusted basis provided in Section 24911 for determining gain, and the loss shall be the excess of the adjusted basis provided in that section for determining loss over the amount realized.",
    "(b) The amount realized from the sale or other disposition of property shall be the sum of any money received plus the fair market value of the property (other than money) received. In determining the amount realized—",
    "(1) There shall not be taken into account any amount received as reimbursement for real property taxes which are treated under Section 24346 as imposed on the purchaser, and",
    "(2) There shall be taken into account amounts representing real property taxes which are treated under Section 24346 as imposed on the corporation if those taxes are to be paid by the purchaser.",
    "(c) In the case of a sale or exchange of property, the extent to which the gain or loss determined under this section shall be recognized for purposes of this part shall be determined under Section 24902.",
    "(d) Nothing in this section shall be construed to prevent (in the case of property sold under contract providing for payment in installments) the taxation of that portion of any installment payment representing gain or profit in the year in which that payment is received.",
    "(e) (1) In determining gain or loss from the sale or other disposition of a term interest in property, that portion of the adjusted basis of that interest which is determined pursuant to Sections 24914 and 24915 (to the extent that the adjusted basis is a portion of the entire adjusted basis of the property) shall be disregarded.",
    "(2) For purposes of paragraph (1), the term “term interest in property” means—",
    "(A) A life interest in property,",
    "(B) An interest in property for a term of years, or",
    "(C) An income interest in a trust.",
    "(3) Paragraph (1) shall not apply to a sale or other disposition which is a part of a transaction in which the entire interest in property is transferred to any person or persons."]
  -- CA:24905@RTC24905.199387779
  | .tax24905 =>
    ["(a) Section 988 of the Internal Revenue Code, relating to treatment of certain foreign currency transactions, shall apply, except as otherwise provided.",
    "(b) Section 988(a)(3) of the Internal Revenue Code, relating to source, shall not apply."]
  -- CA:17078@RTC17078.199387713
  | .tax17078 =>
    ["(a) Section 988 of the Internal Revenue Code, relating to treatment of certain foreign currency transactions, shall apply, except as otherwise provided.",
    "(b) Section 988(a)(3) of the Internal Revenue Code, relating to source, shall not apply."]
  -- CA:24911@RTC24911.19711
  | .tax24911 =>
    ["(a) The adjusted basis for determining the gain or loss from the sale or other disposition of property, whenever acquired, shall be the basis (determined under Section 24912) or other applicable sections of Chapter 15 (relating to gain or loss on disposition of property) and Chapter 8 (relating to corporate distributions and adjustments), adjusted as provided in Sections 24916 and 24917.",
    "(b) If a deduction is allowable under Section 24357 (relating to charitable contributions) by reason of a sale, then the adjusted basis for determining the gain from such sale shall be that portion of the adjusted basis which bears the same ratio to the adjusted basis as the amount realized bears to the fair market value of the property."]
  -- CA:24914@RTC24914.1955938
  | .tax24914 =>
    ["(a) If the property was acquired by gift after December 31, 1920, the basis shall be the same as it would be in the hands of the donor or the last preceding owner by whom it was not acquired by gift, except that if such basis (adjusted for the period before the date of the gift as provided in Sections 24916 and 24917) is greater than the fair market value of the property at the time of the gift, then for the purpose of determining loss the basis shall be such fair market value. If the facts necessary to determine the basis in the hands of the donor or the last preceding owner are unknown to the donee, the Franchise Tax Board shall, if possible, obtain such facts from such donor or last preceding owner, or any other person cognizant thereof. If the Franchise Tax Board finds it impossible to obtain such facts, the basis in the hands of such donor or last preceding owner shall be the fair market value of such property as found by the Franchise Tax Board as of the date or approximate date at which, according to the best information that the Franchise Tax Board is able to obtain, such property was acquired by such donor or last preceding owner.",
    "(b) If the property was acquired after December 31, 1920, by a transfer in trust (other than by a transfer in trust by a gift, bequest, or devise), the basis shall be the same as it would be in the hands of the grantor increased in the amount of gain or decreased in the amount of loss recognized to the grantor on such transfer under the law applicable to the year in which the transfer was made."]
  -- CA:24915@RTC24915.1961846
  | .tax24915 =>
    ["(a) If—",
    "(1) The property is acquired by gift on or after the date of the enactment of this section, the basis shall be the basis determined under Section 24914, increased (but not above the fair market value of the property at the time of the gift) by the amount of federal gift tax paid with respect to such gift, or",
    "(2) The property was acquired by gift before the date of the enactment of this section and has not been sold, exchanged, or otherwise disposed of before such date, the basis of the property shall be increased on such date by the amount of federal gift tax paid with respect to such gift, but such increase shall not exceed an amount equal to the amount by which the fair market value of the property at the time of the gift exceeded the basis of the property in the hands of the donor at the time of the gift.",
    "(b) For purposes of subsection (a), the amount of federal gift tax paid with respect to any gift is an amount which bears the same ratio to the amount of gift tax paid under Chapter 12 of Subtitle B of the Internal Revenue Code of 1954 with respect to all gifts made by the donor for the calendar year in which such gift is made as the amount of such gift bears to the taxable gifts (as defined in Section 2503(a) of the Internal Revenue Code of 1954 but computed without the deduction allowed by Section 2521 of the Internal Revenue Code of 1954) made by the donor during such calendar year. For purposes of the preceding sentence, the amount of any gift shall be the amount included with respect to such gift in determining (for the purposes of Section 2503(a) of the Internal Revenue Code of 1954) the total amount of gifts made during the calendar year, reduced by the amount of any deduction allowed with respect to such gift under Section 2522 of the Internal Revenue Code of 1954 (relating to charitable deduction) or under Section 2523 of the Internal Revenue Code of 1954 (relating to marital deduction).",
    "(c) For purposes of subsection (a), where the donor and his spouse elected, under Section 2513 of the Internal Revenue Code of 1954 to have the gift considered as made one-half by each, the amount of gift tax paid with respect to such gift under Chapter 12 of Subtitle B of the Internal Revenue Code of 1954 shall be the sum of the amounts of tax paid with respect to each half of such gift (computed in the manner provided in subsection (b)).",
    "(d) For purposes of Section 24917, an increase in basis under subsection (a) shall be treated as an adjustment under Section 24916.",
    "(e) With respect to any property acquired by gift before 1955, references in this section to any provision of this part shall be deemed to refer to the corresponding provision of the Federal Internal Revenue Code of 1939 or prior revenue laws which was effective for the year in which such gift was made."]
  -- CA:24916@RTC24916.2000862200
  | .tax24916 =>
    ["Proper adjustment with regard to the property shall in all cases be made as follows:",
    "(a) For expenditures, receipts, losses, or other items properly chargeable to capital account. However, no adjustment shall be made for any of the following:",
    "(1) Sales or use tax paid or incurred in connection with the acquisition of property for which a tax credit is claimed pursuant to Section 23612.2.",
    "(2) Taxes or other carrying charges described in Section 24426, or for expenditures described in Sections 24364 and 24369 for which deductions have been taken in determining net income for the taxable year or any prior taxable year.",
    "(b) For exhaustion, wear and tear, obsolescence, amortization, and depletion:",
    "(1) In the case of corporations subject to the tax imposed by Chapter 2 (commencing with Section 23101), to the extent sustained prior to January 1, 1928, and to the extent allowed (but not less than the amount allowable) under this part, except that no deduction shall be made for amounts in excess of the amount which would have been allowable had depreciation not been computed on the basis of January 1, 1928, value and amounts in excess of the adjustments required by Section 113(b)(1)(B) of the Federal Revenue Act of 1938 for depletion prior to January 1, 1932.",
    "(2) In the case of a taxpayer subject to the tax imposed by Chapter 3 (commencing with Section 23501), to the extent sustained prior to January 1, 1937, and for periods thereafter to the extent allowed (but not less than the amount allowable) under the provisions of this part.",
    "(3) If a taxpayer has not claimed an amortization deduction for an emergency facility, the adjustment under paragraph (1) shall be made only to the extent ordinarily provided under Sections 24349 and 24372.",
    "(c) In the case of stock (to the extent not provided for in the foregoing subdivisions) for the amount of distributions previously made which, under the law applicable to the year in which the distribution was made, either were tax free or were applicable in reduction of basis (not including distributions made by a corporation, which was classified as a personal service corporation under the provisions of the Federal Revenue Act of 1918 or 1921, out of its earnings or profits which were taxable in accordance with the provisions of Section 218 of the Federal Revenue Act of 1918 or 1921).",
    "(d) (1) In the case of corporations subject to the tax imposed by Chapter 2 (commencing with Section 23101), in the case of any bond, as defined in Section 24363, to the extent of the deductions allowable pursuant to Section 24360 with respect thereto.",
    "(2) In the case of taxpayers subject to the tax imposed by Chapter 3 (commencing with Section 23501), in the case of any bond, as defined in Section 24363, the interest on which is wholly exempt from the tax imposed by this part, to the extent of the amortizable bond premium disallowable as a deduction pursuant to subdivision (b) of Section 24360, and in the case of any other bond, as defined in Section 24363, to the extent of the deductions allowable pursuant to subdivision (a) of Section 24360 (or the amount applied to reduce interest payments under paragraph (2) of subdivision (a) of Section 24363.5) with respect thereto.",
    "(3) In the case of property pledged to the Commodity Credit Corporation, to the extent of the amount received as a loan from the Commodity Credit Corporation and treated by the taxpayer as income for the year in which received pursuant to Section 24273, and to the extent of any deficiency on that loan with respect to which the taxpayer has been relieved from liability.",
    "(e) For amounts allowed as deductions as deferred expenses under Section 616(b) of the Internal Revenue Code, relating to certain expenditures in the development of mines, and resulting in a reduction of the taxpayer’s tax, but not less than the amounts allowable under that section for the taxable year and prior years.",
    "(f) For amounts allowable as deductions as deferred expenses under Section 617(a) of the Internal Revenue Code, relating to certain exploration expenditures, and resulting in a reduction of the taxpayer’s tax, but not less than the amounts allowable under that section for the taxable year and prior years.",
    "(g) For amounts allowed as deductions as deferred expenses under subdivision (a) of Section 24366, relating to research and experimental expenditures, and resulting in a reduction of the corporation’s taxes under this part, but not less than the amounts allowable under that section for the taxable year and prior years.",
    "(h) For amounts allowed as deductions under Sections 24356.2, 24356.3, and 24356.4.",
    "(i) (1) To the extent provided in Section 179A(e)(6)(A) of the Internal Revenue Code, relating to basis reduction for clean-fuel vehicles and certain refueling property.",
    "(2) This subdivision shall apply to property placed in service after June 30, 1993, without regard to taxable year.",
    "(j) In the case of property the acquisition of which resulted under Section 1044 of the Internal Revenue Code, relating to rollover of publicly traded securities gain into specialized small business investment companies, in the nonrecognition of any part of the gain realized on the sale of other property, to the extent provided in Section 1044(d) of the Internal Revenue Code, relating to basis adjustments."]
  -- CA:24918@RTC24918.2000862201
  | .tax24918 =>
    ["(a) Section 1017 of the Internal Revenue Code, relating to discharge of indebtedness, shall apply, except as otherwise provided. References to affiliated groups which file a consolidated return under Section 1501 of the Internal Revenue Code shall be treated as meaning members of the same unitary group which file a combined report under Article 1 (commencing with Section 25101) of Chapter 17.",
    "(b) The amendments to Section 1017 of the Internal Revenue Code made by Section 13150 of the Revenue and Reconciliation Act of 1993 (Public Law 103-66), relating to modifications of discharge of indebtedness provisions, shall apply to discharges occurring on or after January 1, 1996, in taxable years beginning on or after January 1, 1996."]
  -- CA:24962@RTC24962.1957544
  | .tax24962 =>
    ["(a) If the property was acquired, after February 28, 1913, in any income year beginning before January 1, 1934, and the basis thereof, for purposes of the Revenue Act of 1932 was prescribed by Section 113(a) (6), (7), or (9) of such act (47 Stat. 199), then for purposes of this part the basis shall be the same as the basis therein prescribed in the Revenue Act of 1932.",
    "(b) If the property was acquired, after February 28, 1913, in any income year beginning before January 1, 1937, and the basis thereof, for purposes of the Revenue Act of 1934, was prescribed by Section 113(a) (6), (7), or (8) of such act (48 Stat. 706), then for purposes of this part the basis shall be the same as the basis therein prescribed in the Revenue Act of 1934.",
    "(c) If the property was acquired after February 28, 1913, in a transaction to which the Bank and Corporation Tax Law of 1954 applied, and the basis thereof, for purposes of the Bank and Corporation Tax Law of 1954, was prescribed by Section 25071(d), 25071(e), or 25071(f) of such law, then for purposes of this part the basis shall be the same as the basis therein prescribed in the Bank and Corporation Tax Law of 1954.",
    "(d) Stock rights acquired after February 28, 1913, and before January 1, 1955, shall have the basis assigned to such property under Section 25071m of the Bank and Corporation Tax Law of 1954."]
  -- CA:24966@RTC24966.1990134934.3
  | .tax24966 =>
    ["(a) The basis in stock purchased shall be reduced by the nontaxed portion of any extraordinary dividend received as provided in Section 1059 of the Internal Revenue Code, except as otherwise provided in this section.",
    "(b) The reduction described in Section 1059(b)(2)(B) of the Internal Revenue Code shall be the amount determined under Section 24402.",
    "(c) Reference to Section 301 of the Internal Revenue Code shall be reference to Sections 24451 to 24454, inclusive.",
    "(d) Reference to Section 301(b)(2) of the Internal Revenue Code shall be reference to subdivision (b) of Section 24452.",
    "(e) Reference to Section 301(c)(2) of the Internal Revenue Code shall be reference to subdivision (b) of Section 24453."]
  -- CA:24990.4@RTC24990.4.2000862211
  | .tax24990z4 =>
    ["For taxable years beginning on or after January 1, 1997:",
    "(a) Section 1237(a) of the Internal Revenue Code, relating to real property subdivided for sale, is modified to provide that the term “other than a corporation” in the material preceding Section 1237(a)(1) of the Internal Revenue Code shall instead mean “other than a C corporation.”",
    "(b) Section 1237(a)(2)(A) of the Internal Revenue Code, relating to real property subdivided for sale, is modified to provide that an improvement shall be deemed to be made by the taxpayer if that improvement was made by an “S corporation” that included the taxpayer as a shareholder."]
  -- CA:24990.5@RTC24990.5.2025231118
  | .tax24990z5 =>
    ["The provisions of Section 1212 of the Internal Revenue Code, relating to capital loss carrybacks and carryovers, are modified as follows:",
    "(a) Section 1212(a)(1)(A) of the Internal Revenue Code, relating to capital loss carrybacks, shall not apply.",
    "(b) Section 1212(a)(4) of the Internal Revenue Code, relating to special rules on carrybacks, shall not apply.",
    "(c) Sections 1212(b) and 1212(c) of the Internal Revenue Code, relating to other taxpayers and carryback of losses from Section 1256 contracts to offset prior gains from such contracts, respectively, shall not apply."]
  -- CA:24990.6@RTC24990.6.20101483
  | .tax24990z6 =>
    ["(a) Section 1245(a)(2)(C) of the Internal Revenue Code, relating to certain deductions treated as amortization, is modified to also refer to Sections 24356.2, 24356.3, and 24356.4.",
    "(b) Section 1245(b)(8) of the Internal Revenue Code, relating to disposition of amortizable Section 197 intangibles, shall apply to dispositions of property on or after January 1, 2010."]
  -- CA:18165@RTC18165.20101440
  | .tax18165 =>
    ["(a) Section 1245(a)(2)(C) of the Internal Revenue Code, relating to certain deductions treated as amortization, is modified to also refer to Sections 17252.5, 17265, and 17266.",
    "(b) Section 1245(b)(8) of the Internal Revenue Code, relating to disposition of amortizable Section 197 intangibles, shall apply to dispositions of property on or after January 1, 2010."]
  -- CA:24993@RTC24993.20101485
  | .tax24993 =>
    ["(a) Section 7872 of the Internal Revenue Code, relating to the treatment of loans with below market interest rates, shall apply, except as otherwise provided.",
    "(b) Section 7872(h) of the Internal Revenue Code, relating to exception for loans to qualified continuing care facilities, shall apply to calendar years beginning on or after January 1, 2010, with respect to loans made before, on, or after that date."]
  -- CA:18180@RTC18180.20101441
  | .tax18180 =>
    ["(a) Section 7872 of the Internal Revenue Code, relating to treatment of loans with below market interest rates, shall apply, except as otherwise provided.",
    "(b) Section 7872(h) of the Internal Revenue Code, relating to exception for loans to qualified continuing care facilities, shall apply to calendar years beginning on or after January 1, 2010, with respect to loans made before, on, or after that date."]
end TaxLaw.CorporateEarningsEnterpriseLossCarryLaw
