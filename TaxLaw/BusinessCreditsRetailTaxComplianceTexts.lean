import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.BusinessCreditsRetailTaxComplianceLaw
open Lean

inductive Code where
  | retailInspection34013
  | retailInspection34014
  | retailInspection34015
  | retailInspection34016
  | retailInspection34013_1
  | retailInspection34014_1
  | retailInspection34015_1
  | retailInspection34015_2
  | retailInspection34015_3
  | retailInspection34021_5
  | regulatedBudget34018
  | regulatedBudget34019
  | regulatedBudget34019_01
  | regulatedBudget34019_1
  | regulatedBudget34020_1
  | timberPower38104
  | timberPower38108
  | timberPower38109
  | timberPower38116
  | timberPower38202
  | timberPower38204
  | timberPower38574
  | timberPower38903
  | timberPower38904
  | timberPower40010
  | timberPower40016
  | timberPower40023
  | timberPower40061
  | timberPower40182
  | timberPower40208
  | timberPower38101_5
  | timberPower38905_1
  | resourceFees46011
  | resourceFees46012
  | resourceFees46024
  | resourceFees46054
  | resourceFees46101
  | resourceFees46151
  | resourceFees46653
  | resourceFees47000
  | resourceFees47002
  | resourceFees47010
  | resourceFees47020
  | resourceFees47070
  | resourceFees47080
  | resourceFees47090
  | resourceFees47100
  | resourceFees47115
  | resourceFees50108
  | resourceFees46001_5
  | wasteAccounts43152
  | wasteAccounts43804
  | wasteAccounts43806
  | wasteAccounts43807
  | wasteAccounts45151
  | wasteAccounts45901
  | wasteAccounts45981
  | wasteAccounts53001
  | wasteAccounts53002
  | wasteAccounts53004
  | wasteAccounts53005
  | wasteAccounts53006
  | wasteAccounts55191
  | wasteAccounts43002_3
  | wasteAccounts43152_13
  | wasteAccounts43152_6
  | wasteAccounts43152_8
  | wasteAccounts43152_9
  | wasteAccounts43507_5
  | wasteAccounts55363_5
  | phoneLines41003
  | phoneLines41007
  | phoneLines41009
  | phoneLines41020
  | phoneLines41021
  | phoneLines41022
  | phoneLines41023
  | phoneLines41046
  | phoneLines41050
  | phoneLines41052
  | phoneLines41150
  | phoneLines41152
  | phoneLines41007_1
  | phoneLines41007_2
  | phoneLines41007_3
  | phoneLines41016_5
  | phoneLines41019_5
  | fund91141030
  | fund91141031
  | fund91141135
  | fund91141136
  | fund91141137
  | fund91141138
  | fund91141140
  | prepaidPhone41028
  | prepaidPhone42100
  | prepaidPhone42101
  | prepaidPhone41007_5
  | prepaidPhone41053_1
  | prepaidPhone42101_7
  | prepaidPhone42101_8
  | prepaidPhone42101_9
  | prepaidPhone42103_1
  | districtPhone42102
  | districtPhone42103
  | districtPhone42104
  | districtPhone42105
  | districtPhone42101_5
  | districtPhone42101_6
  | districtPhone42102_5
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .retailInspection34013 => "CA:34013@RTC34013.202524849"
  | .retailInspection34014 => "CA:34014@RTC34014.202524850"
  | .retailInspection34015 => "CA:34015@RTC34015.20225630"
  | .retailInspection34016 => "CA:34016@RTC34016.202524852"
  | .retailInspection34013_1 => "CA:34013.1@RTC34013.1.202247441"
  | .retailInspection34014_1 => "CA:34014.1@RTC34014.1.20225628"
  | .retailInspection34015_1 => "CA:34015.1@RTC34015.1.20225631"
  | .retailInspection34015_2 => "CA:34015.2@RTC34015.2.20225632"
  | .retailInspection34015_3 => "CA:34015.3@RTC34015.3.202524851"
  | .retailInspection34021_5 => "CA:34021.5@RTC34021.5.201727172"
  | .regulatedBudget34018 => "CA:34018@RTC34018.202247443"
  | .regulatedBudget34019 => "CA:34019@RTC34019.2025181"
  | .regulatedBudget34019_01 => "CA:34019.01@RTC34019.01.20225634"
  | .regulatedBudget34019_1 => "CA:34019.1@RTC34019.1.20225635"
  | .regulatedBudget34020_1 => "CA:34020.1@RTC34020.1.20225636"
  | .timberPower38104 => "CA:38104@RTC38104.198194715"
  | .timberPower38108 => "CA:38108@RTC38108.1981714426"
  | .timberPower38109 => "CA:38109@RTC38109.1976176"
  | .timberPower38116 => "CA:38116@RTC38116.19985919"
  | .timberPower38202 => "CA:38202@RTC38202.198126123"
  | .timberPower38204 => "CA:38204@RTC38204.1994122216"
  | .timberPower38574 => "CA:38574@RTC38574.198518620"
  | .timberPower38903 => "CA:38903@RTC38903.1983128147"
  | .timberPower38904 => "CA:38904@RTC38904.199794015"
  | .timberPower40010 => "CA:40010@RTC40010.1974991"
  | .timberPower40016 => "CA:40016@RTC40016.2002112455"
  | .timberPower40023 => "CA:40023@RTC40023.1974991"
  | .timberPower40061 => "CA:40061@RTC40061.200245916"
  | .timberPower40182 => "CA:40182@RTC40182.198210679"
  | .timberPower40208 => "CA:40208@RTC40208.19924389"
  | .timberPower38101_5 => "CA:38101.5@RTC38101.5.199016005"
  | .timberPower38905_1 => "CA:38905.1@RTC38905.1.19962482"
  | .resourceFees46011 => "CA:46011@RTC46011.202111586"
  | .resourceFees46012 => "CA:46012@RTC46012.199636214"
  | .resourceFees46024 => "CA:46024@RTC46024.202111590"
  | .resourceFees46054 => "CA:46054@RTC46054.200737319"
  | .resourceFees46101 => "CA:46101@RTC46101.202111594"
  | .resourceFees46151 => "CA:46151@RTC46151.202111595"
  | .resourceFees46653 => "CA:46653@RTC46653.200737320"
  | .resourceFees47000 => "CA:47000@RTC47000.2022636"
  | .resourceFees47002 => "CA:47002@RTC47002.20235062"
  | .resourceFees47010 => "CA:47010@RTC47010.2022636"
  | .resourceFees47020 => "CA:47020@RTC47020.2022636"
  | .resourceFees47070 => "CA:47070@RTC47070.2022636"
  | .resourceFees47080 => "CA:47080@RTC47080.2022636"
  | .resourceFees47090 => "CA:47090@RTC47090.2022636"
  | .resourceFees47100 => "CA:47100@RTC47100.20245961"
  | .resourceFees47115 => "CA:47115@RTC47115.20235063"
  | .resourceFees50108 => "CA:50108@RTC50108.20247264"
  | .resourceFees46001_5 => "CA:46001.5@RTC46001.5.202111583"
  | .wasteAccounts43152 => "CA:43152@RTC43152.20247249"
  | .wasteAccounts43804 => "CA:43804@RTC43804.199412239"
  | .wasteAccounts43806 => "CA:43806@RTC43806.199412239"
  | .wasteAccounts43807 => "CA:43807@RTC43807.199412239"
  | .wasteAccounts45151 => "CA:45151@RTC45151.200245928"
  | .wasteAccounts45901 => "CA:45901@RTC45901.20093185"
  | .wasteAccounts45981 => "CA:45981@RTC45981.201065426"
  | .wasteAccounts53001 => "CA:53001@RTC53001.20267401"
  | .wasteAccounts53002 => "CA:53002@RTC53002.20267401"
  | .wasteAccounts53004 => "CA:53004@RTC53004.20267401"
  | .wasteAccounts53005 => "CA:53005@RTC53005.20267401"
  | .wasteAccounts53006 => "CA:53006@RTC53006.20267401"
  | .wasteAccounts55191 => "CA:55191@RTC55191.202351135"
  | .wasteAccounts43002_3 => "CA:43002.3@RTC43002.3.20217383"
  | .wasteAccounts43152_13 => "CA:43152.13@RTC43152.13.200245925"
  | .wasteAccounts43152_6 => "CA:43152.6@RTC43152.6.20247250"
  | .wasteAccounts43152_8 => "CA:43152.8@RTC43152.8.20217398"
  | .wasteAccounts43152_9 => "CA:43152.9@RTC43152.9.20217399"
  | .wasteAccounts43507_5 => "CA:43507.5@RTC43507.5.20266216"
  | .wasteAccounts55363_5 => "CA:55363.5@RTC55363.5.20135322"
  | .phoneLines41003 => "CA:41003@RTC41003.1994120073"
  | .phoneLines41007 => "CA:41007@RTC41007.2019544"
  | .phoneLines41009 => "CA:41009@RTC41009.20195411"
  | .phoneLines41020 => "CA:41020@RTC41020.202274710"
  | .phoneLines41021 => "CA:41021@RTC41021.202351120"
  | .phoneLines41022 => "CA:41022@RTC41022.202274712"
  | .phoneLines41023 => "CA:41023@RTC41023.202274713"
  | .phoneLines41046 => "CA:41046@RTC41046.202274720"
  | .phoneLines41050 => "CA:41050@RTC41050.202274721"
  | .phoneLines41052 => "CA:41052@RTC41052.202274722"
  | .phoneLines41150 => "CA:41150@RTC41150.202274737"
  | .phoneLines41152 => "CA:41152@RTC41152.20081713"
  | .phoneLines41007_1 => "CA:41007.1@RTC41007.1.2019545"
  | .phoneLines41007_2 => "CA:41007.2@RTC41007.2.202351119"
  | .phoneLines41007_3 => "CA:41007.3@RTC41007.3.20227476"
  | .phoneLines41016_5 => "CA:41016.5@RTC41016.5.20195413"
  | .phoneLines41019_5 => "CA:41019.5@RTC41019.5.2008176"
  | .fund91141030 => "CA:41030@RTC41030.202625212"
  | .fund91141031 => "CA:41031@RTC41031.202625213"
  | .fund91141135 => "CA:41135@RTC41135.202625214"
  | .fund91141136 => "CA:41136@RTC41136.202625215"
  | .fund91141137 => "CA:41137@RTC41137.2020370262"
  | .fund91141138 => "CA:41138@RTC41138.20132885"
  | .fund91141140 => "CA:41140@RTC41140.20195440"
  | .prepaidPhone41028 => "CA:41028@RTC41028.202351121"
  | .prepaidPhone42100 => "CA:42100@RTC42100.20201791"
  | .prepaidPhone42101 => "CA:42101@RTC42101.20201792"
  | .prepaidPhone41007_5 => "CA:41007.5@RTC41007.5.2019549"
  | .prepaidPhone41053_1 => "CA:41053.1@RTC41053.1.202143270"
  | .prepaidPhone42101_7 => "CA:42101.7@RTC42101.7.20201795"
  | .prepaidPhone42101_8 => "CA:42101.8@RTC42101.8.20201796"
  | .prepaidPhone42101_9 => "CA:42101.9@RTC42101.9.20201797"
  | .prepaidPhone42103_1 => "CA:42103.1@RTC42103.1.20201799"
  | .districtPhone42102 => "CA:42102@RTC42102.20148859"
  | .districtPhone42103 => "CA:42103@RTC42103.20201798"
  | .districtPhone42104 => "CA:42104@RTC42104.20152556"
  | .districtPhone42105 => "CA:42105@RTC42105.202017911"
  | .districtPhone42101_5 => "CA:42101.5@RTC42101.5.20201793"
  | .districtPhone42101_6 => "CA:42101.6@RTC42101.6.20201794"
  | .districtPhone42102_5 => "CA:42102.5@RTC42102.5.20148859"

def Code.words : Code → List String
  -- CA:34013@RTC34013.202524849
  | .retailInspection34013 =>
    ["(a) The department shall administer and collect the taxes imposed by this part pursuant to the Fee Collection Procedures Law (Part 30 (commencing with Section 55001)). For purposes of this part, the references in the Fee Collection Procedures Law to “fee” shall include the taxes imposed by this part, and references to “feepayer” shall include a person required to pay or collect the taxes imposed by this part.",
    "(b) (1) A person licensed to engage in commercial cannabis activity under Division 10 (commencing with Section 26000) of the Business and Professions Code that failed to remit amounts due by means of electronic funds transfer on and after January 1, 2022, and before January 1, 2023, is not subject to or is relieved of any of the penalties imposed by Section 55050 for that failure.",
    "(2) On or after January 1, 2022, subdivision (a) of Section 55050 shall not apply to a person required to pay or collect the taxes imposed by this part on a person licensed to engage in commercial cannabis activity under Division 10 (commencing with Section 26000) of the Business and Professions Code if the department deems it necessary to facilitate the collection of amounts due.",
    "(c) The department may prescribe, adopt, and enforce regulations relating to the administration and enforcement of this part, including, but not limited to, collections, reporting, refunds, and appeals.",
    "(d) The department shall adopt necessary rules and regulations to administer the taxes in this part. Such rules and regulations may include methods or procedures to tag cannabis or cannabis products, or the packages thereof, to designate prior tax payment.",
    "(e) (1) Until January 1, 2024, the department may prescribe, adopt, and enforce any emergency regulations as necessary to implement, administer, and enforce its duties under this division. Any emergency regulation prescribed, adopted, or enforced pursuant to this section shall be adopted in accordance with Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code, and, for purposes of that chapter, including Section 11349.6 of the Government Code, the adoption of the regulation is an emergency and shall be considered by the Office of Administrative Law as necessary for the immediate preservation of the public peace, health and safety, and general welfare. Notwithstanding any other law, the emergency regulations adopted by the department may remain in effect for two years from adoption, and may be readopted in accordance with subdivision (h) of Section 11346.1 of the Government Code.",
    "(2) Until January 1, 2030, the department may prescribe, adopt, and enforce any emergency regulations as necessary to implement, administer, and enforce its duties added to this division by the act adding this subdivision. Any emergency regulation prescribed, adopted, or enforced pursuant to this section shall be adopted in accordance with Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code, and, for purposes of that chapter, including Section 11349.6 of the Government Code, the adoption of the regulation is an emergency and shall be considered by the Office of Administrative Law as necessary for the immediate preservation of the public peace, health and safety, and general welfare. Notwithstanding any other law, the emergency regulations adopted by the department may remain in effect for two years from adoption, and may be readopted in accordance with subdivision (h) of Section 11346.1 of the Government Code.",
    "(f) Any person required to be licensed pursuant to Division 10 (commencing with Section 26000) of the Business and Professions Code who fails to pay the taxes imposed under this part shall, in addition to owing the taxes not paid, be subject to a penalty of at least one-half the amount of the taxes not paid, and shall be subject to having its license revoked pursuant to Section 26031 of the Business and Professions Code.",
    "(g) The department may bring such legal actions as are necessary to collect any deficiency in the tax required to be paid, and, upon the department’s request, the Attorney General shall bring the actions."]
  -- CA:34014@RTC34014.202524850
  | .retailInspection34014 =>
    ["(a) (1) Until January 1, 2023, all distributors must obtain a separate permit from the department pursuant to regulations adopted by the department. No fee shall be charged to any person for issuance of the permit. Any person required to obtain a permit who engages in business as a distributor without a permit or after a permit has been canceled, suspended, or revoked, and each officer of any corporation that so engages in business, is guilty of a misdemeanor.",
    "(2) On and after January 1, 2023, all cannabis retailers shall obtain a separate cannabis tax permit from the department pursuant to regulations adopted by the department. A fee shall not be charged to any person for issuance of the permit. Any person required to obtain a permit who engages in business as a cannabis retailer without a permit or after a permit has been canceled, suspended, or revoked, and each officer of any corporation that so engages in business, is guilty of a misdemeanor.",
    "(b) The department may require every licensed distributor, retailer, cultivator, microbusiness, nonprofit, or other person required to be licensed, to provide security to cover the liability for taxes imposed by state law on cannabis produced or received by the distributor, retailer, cultivator, microbusiness, nonprofit, or other person required to be licensed in accordance with procedures to be established by the department. Notwithstanding anything herein to the contrary, the department may waive any security requirement it imposes for good cause, as determined by the department. “Good cause” includes, but is not limited to, the inability of a distributor, retailer, cultivator, microbusiness, nonprofit, or other person required to be licensed to obtain security due to a lack of service providers or the policies of service providers that prohibit service to a cannabis business.",
    "(c) In fixing the amount of any security required by the department, the department shall give consideration to the financial hardship that may be imposed on licensees as a result of any shortage of available surety providers."]
  -- CA:34015@RTC34015.20225630
  | .retailInspection34015 =>
    ["(a) Unless otherwise prescribed by the department, the cannabis excise tax imposed by Section 34011.2 is due and payable to the department quarterly on or before the last day of the month following each quarterly period of three months. On or before the last day of the month following each quarterly period, each cannabis retailer shall file a return for the preceding quarterly period with the department using electronic media prescribed by the department. Returns shall be authenticated in a form or pursuant to methods as may be prescribed by the department.",
    "(b) The department may require every person engaged in the cultivation, distribution, manufacturing, or retail sale of cannabis or cannabis products, or any other person required to be licensed pursuant to Division 10 (commencing with Section 26000) of the Business and Professions Code to file, on or before the 25th day of each month, a report using electronic media prescribed by the department with respect to the person’s inventory, purchases, and sales during the preceding month and any other information as the department may require to carry out the purposes of this part. Reports shall be authenticated in a form or pursuant to methods as may be prescribed by the department.",
    "(c) The department may examine the books and records of any person licensed, or required to be licensed, pursuant to Division 10 (commencing with Section 26000) of the Business and Professions Code, as it may deem necessary in carrying out this part.",
    "(d) This section shall become operative on January 1, 2023."]
  -- CA:34016@RTC34016.202524852
  | .retailInspection34016 =>
    ["(a) Any peace officer or department employee granted limited peace officer status pursuant to paragraph (6) of subdivision (a) of Section 830.11 of the Penal Code, upon presenting appropriate credentials, is authorized to enter any place as described in paragraph (2) and to conduct inspections in accordance with the following paragraphs, inclusive.",
    "(1) Inspections shall be performed in a reasonable manner and at times that are reasonable under the circumstances, taking into consideration the normal business hours of the place to be entered.",
    "(2) Inspections may be at any place at which cannabis or cannabis products are sold to purchasers, cultivated, or stored, at any site where evidence of activities involving evasion of tax may be discovered, or at any place where any package, label, advertisement, or other document or object of any kind bearing the universal symbol as described in paragraph (7) of subdivision (c) of Section 26130 of the Business and Professions Code and any applicable regulations, are sold or stored in violation of Section 26031.6 of the Business and Professions Code.",
    "(3) Inspections shall be conducted no more than once in a 24-hour period.",
    "(b) Any person who fails or refuses to allow an inspection shall be guilty of a misdemeanor. Each offense shall be punished by a fine not to exceed five thousand dollars ($5,000), or imprisonment not exceeding one year in a county jail, or both the fine and imprisonment. The court shall order any fines assessed be deposited in the California Cannabis Tax Fund.",
    "(c) (1) (A) The department or a law enforcement agency may seize cannabis or cannabis products from a person who possesses, stores, owns, or has made a retail sale of those cannabis or cannabis products if any of the following apply:",
    "(i) Until January 1, 2023, the cannabis or cannabis products are without evidence of tax payment.",
    "(ii) The cannabis or cannabis products are not contained in secure packaging.",
    "(iii) The person is an unlicensed person specified in paragraph (1) of subdivision (a) of Section 34015.1.",
    "(iv) The cannabis or cannabis products were not reported in the track and trace system, as specified in subdivision (b) of Section 34015.1.",
    "(v) The product is presumed to be a cannabis product as provided in subparagraph (B) and is possessed, stored, offered for sale, or sold by an unlicensed person or at an unlicensed premises.",
    "(B) (i) For purposes of this section, it shall be presumed that a product that contains or purports to contain a cannabinoid, including a synthetic cannabinoid, is a cannabis product, regardless of the nature or source of the cannabinoid.",
    "(ii) This presumption may be rebutted by evidence showing that the product complies with Chapter 9 (commencing with Section 111920) of Part 5 of Division 104 of the Health and Safety Code, and any regulations promulgated pursuant to that chapter or meets the definition of industrial hemp, as that term is defined in Section 11018.5 of the Health and Safety Code.",
    "(C) The department may seize any package, label, advertisement, or other document or object of any kind bearing the universal symbol or bearing any likeness or simulation of the universal symbol in violation of Section 26031.6 of the Business and Professions Code. Any package, label, advertisement, or other document or object seized by the department pursuant to this paragraph shall be deemed forfeited and the department shall comply with the procedures set forth in Sections 30436 to 30449, inclusive.",
    "(D) Any cannabis or cannabis products seized by a law enforcement agency or the department shall be deemed forfeited and the department shall comply with the procedures set forth in Sections 30436 through 30449, inclusive.",
    "(2) Any seizures authorized pursuant to paragraph (1) of this subdivision are in addition to any criminal or civil penalties that may be imposed by law, including subdivision (e) of this section.",
    "(3) For purposes of this section, “cannabinoid” and “synthetic cannabinoid” shall have the same meaning as provided in Division 10 (commencing with Section 26000) of the Business and Professions Code.",
    "(d) Any person who renders a false or fraudulent report is guilty of a misdemeanor and subject to a fine not to exceed one thousand dollars ($1,000) for each offense.",
    "(e) Any violation of any provisions of this part, except as otherwise provided, is a misdemeanor and is punishable as such.",
    "(f) All moneys remitted to the department under this part shall be credited to the California Cannabis Tax Fund."]
  -- CA:34013.1@RTC34013.1.202247441
  | .retailInspection34013_1 =>
    ["Notwithstanding Sections 7056 and 55381:",
    "(a) The department may disclose the name, business name, business city location, account number, and account status of a person registered with the department for purposes of collecting and remitting the cannabis excise tax.",
    "(b) (1) Notwithstanding subdivision (a), the department shall, upon written request, provide to a state and local law enforcement agency any and all information collected by the department under this part regarding a person required by this part to collect and remit the cannabis excise tax and information collected under Part 1 (commencing with Section 6001). The state and local law enforcement agencies authorized by this subdivision shall only access and use this information to the extent necessary to carry out the functions and duties of that agency and the agency shall adhere to all state laws, policies, and regulations pertaining to the protection of personal information and individual privacy.",
    "(2) For purposes of this section, “law enforcement agency” means the Department of the California Highway Patrol, a sheriff department, a police department, or a California state, city, county, or city and county agency or department designated by the governing body of that agency to enforce state cannabis laws or local cannabis ordinances and regulations.",
    "(c) The department is authorized to share information obtained under this part and under Part 1 (commencing with Section 6001), with a licensing authority, pursuant to a memorandum of understanding, as deemed necessary by the department."]
  -- CA:34014.1@RTC34014.1.20225628
  | .retailInspection34014_1 =>
    ["(a) Whenever any person fails to comply with any provision of this part relating to the cannabis excise tax or any rule or regulation of the department relating to the cannabis excise tax prescribed and adopted under this part, or when a person’s seller’s permit has been suspended or revoked under Part 1 (commencing with Section 6001), or when a person’s license has been suspended or revoked under Division 10 (commencing with Section 26000) of the Business and Professions Code, the department upon conducting a hearing, after giving the person 10 days’ notice in writing specifying the time and place of hearing and requiring the person to show cause why the person’s permit or permits should not be revoked, may revoke or suspend any one or more of the permits held by the person. The department shall give to the person written notice of the suspension or revocation of any of the person’s permits. The notices herein required may be served personally or by mail in the manner prescribed for service of notice of a deficiency determination under subdivision (d) of Section 55061 of the Revenue and Taxation Code. The department shall not issue a new permit after the revocation of a permit unless it is satisfied that the former holder of the permit will comply with the provisions of this part relating to the cannabis excise tax and the regulations of the department.",
    "(b) A person whose permit has been previously suspended or revoked shall pay the department a new issuance fee of one hundred dollars ($100) for the reissuance of a permit."]
  -- CA:34015.1@RTC34015.1.20225631
  | .retailInspection34015_1 =>
    ["(a) (1) Any unlicensed person who is required to be licensed pursuant to Division 10 (commencing with Section 26000) of the Business and Professions Code and who possesses, keeps, stores, or retains for the purpose of sale, or sells or offers to sell any cannabis or cannabis products, shall be liable for the cultivation tax imposed pursuant to Section 34012 as if the person were the cultivator of the harvested cannabis and that cannabis entered the commercial market, the cannabis excise tax imposed pursuant to Section 34011 or 34011.2 as if the person were the purchaser of the cannabis or cannabis product in a retail sale from a cannabis retailer, and for applicable penalties and interest, if any, which shall become immediately due and payable.",
    "(2) (A) The department shall ascertain as best it may the category and amount of the harvested cannabis deemed as having entered the commercial market, and the average market price or gross receipts, based on any information within the department’s possession or that may come into its possession, of the retail sale of the cannabis or cannabis product deemed as purchased from a cannabis retailer, and shall determine immediately the tax on that amount, adding to the tax a penalty of 25 percent of the amount of tax or five hundred dollars ($500), whichever is greater, and shall give the unlicensed person notice of that determination in the same manner as prescribed for service of notice by Section 55061. However, if the department determines that the failure to secure a license was due to reasonable cause, the department may waive the penalty. Sections 55101 and 55102 shall be applicable with respect to the finality of the determination and the right of the person to petition for a redetermination.",
    "(B) Any person seeking to be relieved of the penalty imposed pursuant to subparagraph (A) shall file with the department a signed statement setting forth the facts upon which they base the claim for relief. Any person who signs a statement pursuant to this section that asserts the truth of any material matter that they know to be false is guilty of a misdemeanor punishable by imprisonment of up to one year in the county jail, or a fine of not more than one thousand dollars ($1,000), or both the imprisonment and the fine.",
    "(3) If the department believes that the collection of any amount of tax required to be paid by any person under this part will be jeopardized by delay, it may make a jeopardy determination pursuant to Article 4 (commencing with Section 55101) of Chapter 3 of Part 30.",
    "(4) The department may collect the tax, penalty, and interest due from the person by seizure and sale of property in the manner prescribed for the collection pursuant to Section 55181.",
    "(5) In the suit, a copy of the jeopardy determination certified by the department shall be prima facie evidence that the person is indebted to the state in the amount of the tax, penalties, and interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date the amount, or any portion thereof, should have been reported until the date of payment.",
    "(6) The foregoing remedies of the state are cumulative.",
    "(7) No action taken pursuant to this section relieves the person in any way from the penal provisions of this part or the Fee Collection Procedures Law (Part 30 (commencing with Section 55001)).",
    "(b) Any licensed person, on or after January 1, 2023, who sells or transfers to any person cannabis or cannabis products and who knowingly does not report or falsely reports that sale or transfer in the track and trace system required pursuant to Chapter 6.5 (commencing with Section 26067) of Division 10 of the Business and Professions Code or any regulations promulgated for purposes of that chapter, shall be, with respect to the cannabis or cannabis products knowingly not reported or falsely reported in the track and trace system, liable for the cannabis excise tax imposed pursuant to Section 34011 or 34011.2 as if the person were the purchaser of the cannabis or cannabis product in a retail sale from a cannabis retailer, and for applicable penalties and interest, if any, which shall become immediately due and payable."]
  -- CA:34015.2@RTC34015.2.20225632
  | .retailInspection34015_2 =>
    ["(a) Upon the termination, dissolution, or abandonment of the business of a corporation, partnership, limited partnership, limited liability partnership, or limited liability company, any officer, member, manager, partner, or other person having control or supervision of, or who is charged with the responsibility for the filing of returns or the payment of tax for, or who is under a duty to act for the corporation, partnership, limited partnership, limited liability partnership, or limited liability company in complying with any requirement of this part, shall, notwithstanding any provision in the Corporations Code to the contrary, be personally liable for any unpaid taxes and interest and penalties on those taxes, if the officer, member, manager, partner, or other person willfully fails to pay or to cause to be paid any taxes due from the corporation, partnership, limited partnership, limited liability partnership, or limited liability company pursuant to this part.",
    "(b) The officer, member, manager, partner, or other person shall be liable only for taxes that became due during the period they had the control, supervision, responsibility, or duty to act for the corporation, partnership, limited partnership, limited liability partnership, or limited liability company described in subdivision (a), plus interest and penalties on those taxes.",
    "(c) Personal liability may be imposed pursuant to this section only if the department can establish that the corporation, partnership, limited partnership, limited liability partnership, or limited liability company is required to collect the cannabis excise tax imposed pursuant to Section 34011 or 34011.2 or cultivation tax imposed pursuant to Section 34012 and that it failed to report and pay the tax.",
    "(d) Except as provided in subdivision (e), the sum due for the liability under this section may be collected by determination and collection in the manner provided in Chapter 3 (commencing with Section 55040) and Chapter 4 (commencing with Section 55121) of Part 30.",
    "(e) A notice of deficiency determination under this section shall be mailed within three years after the last day of the calendar month following the quarterly period in which the department obtains actual knowledge, through its audit or compliance activities, or by written communication by the business or its representative, of the termination, dissolution, or abandonment of the business of the corporation, partnership, limited partnership, limited liability partnership, or limited liability company, or, within eight years after the last day of the calendar month following the quarterly period in which the corporation, partnership, limited partnership, limited liability partnership, or limited liability company business was terminated, dissolved, or abandoned, whichever period expires earlier. If a business or its representative files a notice of termination, dissolution, or abandonment of its business with a state or local agency other than the department, this filing shall not constitute actual knowledge by the department under this section.",
    "(f) For purposes of this section, “willfully fails to pay or to cause to be paid” means that the failure was the result of an intentional, conscious, and voluntary course of action."]
  -- CA:34015.3@RTC34015.3.202524851
  | .retailInspection34015_3 =>
    ["(a) (1) On or after January 1, 2028, any person who possesses, keeps, stores, or retains for the purpose of sale in this state, or sells or offers to sell in this state, any product presumed to be cannabis or a cannabis product, pursuant to Section 34016 or Section 22980.6 of the Business and Professions Code, shall be liable for the cannabis excise tax imposed pursuant to Section 34011.2 as if the person were a purchaser of cannabis or a cannabis product in a retail sale from a cannabis retailer, and for applicable penalties and interest, if any, which shall become immediately due and payable.",
    "(2) The department shall ascertain as best it may the gross receipts, based on any information within the department’s possession or that may come into its possession, of the retail sale of the product presumed to be a cannabis product deemed as purchased from a cannabis retailer as set forth in paragraph (1), and shall determine immediately the tax on that amount, adding to the tax a penalty of 25 percent of the amount of tax or five hundred dollars ($500), whichever is greater, and shall give the person notice of that determination in the same manner as prescribed for service of notice by Section 55061. Sections 55101 and 55102 shall be applicable with respect to the finality of the determination and the right of the person to petition for a redetermination.",
    "(b) Any person seeking to be relieved of the penalty imposed pursuant to paragraph (2) of subdivision (a) shall file with the department a signed statement setting forth the facts upon which they base the claim for relief. Any person who signs a statement pursuant to this section that asserts the truth of any material matter that they know to be false is guilty of a misdemeanor punishable by imprisonment of up to one year in the county jail, or a fine of not more than one thousand dollars ($1,000), or both the imprisonment and the fine.",
    "(c) (1) If the department believes that the collection of any amount of tax required to be paid by any person under this part will be jeopardized by delay, it may make a jeopardy determination pursuant to Article 4 (commencing with Section 55101) of Chapter 3 of Part 30.",
    "(2) In the suit, a copy of the jeopardy determination certified by the department shall be prima facie evidence that the person is indebted to the state in the amount of the tax, penalties, and interest at the modified adjusted rate per month, or fraction thereof, established pursuant to Section 6591.5, from the date the amount, or any portion thereof, should have been reported until the date of payment.",
    "(d) The department may collect the tax, penalty, and interest due from the person by seizure and sale of property in the manner prescribed for the collection pursuant to Section 55181.",
    "(e) The foregoing remedies of the state are cumulative.",
    "(f) No action taken pursuant to this section relieves the person in any way from the penal provisions of this part or the Fee Collection Procedures Law (Part 30 (commencing with Section 55001))."]
  -- CA:34021.5@RTC34021.5.201727172
  | .retailInspection34021_5 =>
    ["(a) (1) A county may impose a tax on the privilege of cultivating, manufacturing, producing, processing, preparing, storing, providing, donating, selling, or distributing cannabis or cannabis products by a licensee operating under Division 10 (commencing with Section 26000) of the Business and Professions Code.",
    "(2) The board of supervisors shall specify in the ordinance proposing the tax the activities subject to the tax, the applicable rate or rates, the method of apportionment, if necessary, and the manner of collection of the tax. The tax may be imposed for general governmental purposes or for purposes specified in the ordinance by the board of supervisors.",
    "(3) In addition to any other method of collection authorized by law, the board of supervisors may provide for the collection of the tax imposed pursuant to this section in the same manner, and subject to the same penalties and priority of lien, as other charges and taxes fixed and collected by the county. A tax imposed pursuant to this section is a tax and not a fee or special assessment. The board of supervisors shall specify whether the tax applies throughout the entire county or within the unincorporated area of the county.",
    "(4) The tax authorized by this section may be imposed upon any or all of the activities set forth in paragraph (1), as specified in the ordinance, regardless of whether the activity is undertaken individually, collectively, or cooperatively, and regardless of whether the activity is for compensation or gratuitous, as determined by the board of supervisors.",
    "(b) A tax imposed pursuant to this section shall be subject to applicable voter approval requirements imposed by law.",
    "(c) This section is declaratory of existing law and does not limit or prohibit the levy or collection of any other fee, charge, or tax, or a license or service fee or charge upon, or related to, the activities set forth in subdivision (a) as otherwise provided by law. This section shall not be construed as a limitation upon the taxing authority of a county as provided by law.",
    "(d) This section shall not be construed to authorize a county to impose a sales or use tax in addition to the sales and use taxes imposed under an ordinance conforming to the provisions of Sections 7202 and 7203 of this code."]
  -- CA:34018@RTC34018.202247443
  | .regulatedBudget34018 =>
    ["(a) The California Cannabis Tax Fund is hereby created in the State Treasury. The Tax Fund shall consist of all taxes, interest, penalties, and other amounts collected and paid to the department pursuant to this part, less payment of refunds.",
    "(b) Notwithstanding any other law, the California Cannabis Tax Fund is a special trust fund established solely to carry out the purposes of the Control, Regulate and Tax Adult Use of Marijuana Act and all revenues deposited into the Tax Fund, together with interest or dividends earned by the fund, are hereby continuously appropriated for the purposes of the Control, Regulate and Tax Adult Use of Marijuana Act without regard to fiscal year and shall be expended only in accordance with the provisions of this part and its purposes.",
    "(c) Notwithstanding any other law, the taxes imposed by this part and the revenue derived therefrom, including investment interest, shall not be considered to be part of the General Fund, as that term is used in Chapter 1 (commencing with Section 16300) of Part 2 of Division 4 of Title 2 of the Government Code, shall not be considered General Fund revenue for purposes of Section 8 of Article XVI of the California Constitution and its implementing statutes, and shall not be considered “moneys” for purposes of subdivisions (a) and (b) of Section 8 of Article XVI of the California Constitution and its implementing statutes."]
  -- CA:34019@RTC34019.2025181
  | .regulatedBudget34019 =>
    ["(a) (1) For each fiscal year, the Department of Finance shall estimate revenues to be received pursuant to Sections 34011, 34011.2, and 34012 and provide those estimates to the Controller no later than June 15 of each year. The Controller shall use these estimates when disbursing funds pursuant to this section. Except as provided in paragraph (2), before any funds are disbursed pursuant to subdivisions (b), (c), (d), and (e) of this section, the Controller shall disburse from the tax fund to the appropriate account, without regard to fiscal year, the following:",
    "(A) Reasonable costs incurred by the department for administering and collecting the taxes imposed by this part, except that such costs shall not exceed 4 percent of tax revenues received.",
    "(B) Reasonable costs incurred by the Department of Cannabis Control for maintaining and operating the track and trace program and for conducting any civil or criminal enforcement against unauthorized commercial cannabis activity pursuant to Division 10 (commencing with Section 26000) of the Business and Professions Code.",
    "(C) Reasonable costs incurred by the Department of Fish and Wildlife, the State Water Resources Control Board, and the Department of Pesticide Regulation for carrying out their respective duties under Division 10 (commencing with Section 26000) of the Business and Professions Code to the extent those costs are not otherwise reimbursed.",
    "(D) Reasonable costs incurred by the Governor’s Office of Business and Economic Development for implementing, administering, and enforcing Chapter 23 (commencing with Section 26240) of Division 10 of the Business and Professions Code.",
    "(E) Reasonable costs incurred by the Controller for performing duties imposed by the Control, Regulate and Tax Adult Use of Marijuana Act, including the audit required by Section 34020.",
    "(F) Reasonable costs incurred by the Department of Finance for conducting the performance audit pursuant to Section 26191 of the Business and Professions Code.",
    "(G) Reasonable costs incurred by the Legislative Analyst’s Office for performing duties imposed by Section 34017.",
    "(H) Sufficient funds to reimburse the Division of Labor Standards Enforcement and the Division of Occupational Safety and Health within the Department of Industrial Relations and the Employment Development Department for the costs of applying and enforcing state labor laws to licensees under Division 10 (commencing with Section 26000) of the Business and Professions Code.",
    "(2) Notwithstanding paragraph (1), the Controller shall not make disbursements pursuant to subparagraph (A), (B), (C), (E), or (H) for the 2022–23 and 2023–24 fiscal years.",
    "(b) The Controller shall next disburse the sum of ten million dollars ($10,000,000) to a public university or universities in California annually beginning with the 2018–19 fiscal year until the 2028–29 fiscal year to research and evaluate the implementation and effect of the Control, Regulate and Tax Adult Use of Marijuana Act, and shall, if appropriate, make recommendations to the Legislature and Governor regarding possible amendments to the Control, Regulate and Tax Adult Use of Marijuana Act. The recipients of these funds shall publish reports on their findings at a minimum of every two years and shall make the reports available to the public. The Department of Cannabis Control shall select the universities to be funded. The research funded pursuant to this subdivision shall include but not necessarily be limited to:",
    "(1) Impacts on public health, including health costs associated with cannabis use, as well as whether cannabis use is associated with an increase or decrease in use of alcohol or other drugs.",
    "(2) The impact of treatment for maladaptive cannabis use and the effectiveness of different treatment programs.",
    "(3) Public safety issues related to cannabis use, including studying the effectiveness of the packaging and labeling requirements and advertising and marketing restrictions contained in the act at preventing underage access to and use of cannabis and cannabis products, and studying the health-related effects among users of varying potency levels of cannabis and cannabis products.",
    "(4) Cannabis use rates, maladaptive use rates for adults and youth, and diagnosis rates of cannabis-related substance use disorders.",
    "(5) Cannabis market prices, illicit market prices, tax structures and rates, including an evaluation of how to best tax cannabis based on potency, and the structure and function of licensed cannabis businesses.",
    "(6) Whether additional protections are needed to prevent unlawful monopolies or anticompetitive behavior from occurring in the adult-use cannabis industry and, if so, recommendations as to the most effective measures for preventing such behavior.",
    "(7) The economic impacts in the private and public sectors, including, but not necessarily limited to, job creation, workplace safety, revenues, taxes generated for state and local budgets, and criminal justice impacts, including, but not necessarily limited to, impacts on law enforcement and public resources, short- and long-term consequences of involvement in the criminal justice system, and state and local government agency administrative costs and revenue.",
    "(8) Whether the regulatory agencies tasked with implementing and enforcing the Control, Regulate and Tax Adult Use of Marijuana Act are doing so consistent with the purposes of the act, and whether different agencies might do so more effectively.",
    "(9) Environmental issues related to cannabis production and the criminal prohibition of cannabis production.",
    "(10) The geographic location, structure, and function of licensed cannabis businesses, and demographic data, including race, ethnicity, and gender, of licenseholders.",
    "(11) The outcomes achieved by the changes in criminal penalties made under the Control, Regulate and Tax Adult Use of Marijuana Act for cannabis-related offenses, and the outcomes of the juvenile justice system, in particular, probation-based treatments and the frequency of up-charging illegal possession of cannabis or cannabis products to a more serious offense.",
    "(c) The Controller shall next disburse the sum of three million dollars ($3,000,000) annually to the Department of the California Highway Patrol beginning with the 2018–19 fiscal year until the 2022–23 fiscal year to establish and adopt protocols to determine whether a driver is operating a vehicle while impaired, including impairment by the use of cannabis or cannabis products, and to establish and adopt protocols setting forth best practices to assist law enforcement agencies. The Department of the California Highway Patrol may hire personnel to establish the protocols specified in this subdivision. In addition, the Department of the California Highway Patrol may make grants to public and private research institutions for the purpose of developing technology for determining when a driver is operating a vehicle while impaired, including impairment by the use of cannabis or cannabis products.",
    "(d) The Controller shall next disburse the sum of ten million dollars ($10,000,000) beginning with the 2018–19 fiscal year and increasing ten million dollars ($10,000,000) each fiscal year thereafter until the 2022–23 fiscal year, at which time the disbursement shall be fifty million dollars ($50,000,000) each year thereafter, to the Governor’s Office of Business and Economic Development, in consultation with the Labor and Workforce Development Agency and the State Department of Social Services, to administer a community reinvestments grants program to local health departments and at least 50 percent to qualified community-based nonprofit organizations to support job placement, mental health treatment, substance use disorder treatment, system navigation services, legal services to address barriers to reentry, and linkages to medical care for communities disproportionately affected by past federal and state drug policies. The office shall solicit input from community-based job skills, job placement, and legal service providers with relevant expertise as to the administration of the grants program. In addition, the office shall periodically evaluate the programs it is funding to determine the effectiveness of the programs, shall not spend more than 4 percent for administrative costs related to implementation, evaluation, and oversight of the programs, and shall award grants annually, beginning no later than January 1, 2020.",
    "(e) The Controller shall next disburse the sum of two million dollars ($2,000,000) annually to the University of California San Diego Center for Medicinal Cannabis Research to further the objectives of the center, including the enhanced understanding of the efficacy and adverse effects of cannabis as a pharmacological agent.",
    "(f) By July 15 of each fiscal year beginning in the 2018–19 fiscal year, the Controller shall, after disbursing funds pursuant to subdivisions (a), (b), (c), (d), and (e), disburse funds deposited in the tax fund during the prior fiscal year into sub-trust accounts, which are hereby created, as follows:",
    "(1) Sixty percent shall be deposited in the Youth Education, Prevention, Early Intervention and Treatment Account, and disbursed by the Controller to the State Department of Health Care Services for programs for youth that are designed to educate about and to prevent substance use disorders and to prevent harm from substance use. The State Department of Health Care Services shall enter into interagency agreements with the State Department of Public Health and the State Department of Education to implement and administer these programs. The programs shall emphasize accurate education, effective prevention, early intervention, school retention, and timely treatment services for youth, their families, and caregivers. The programs may include, but are not limited to, the following components:",
    "(A) Prevention and early intervention services including outreach, risk survey and education to youth, families, caregivers, schools, primary care health providers, behavioral health and substance use disorder service providers, community and faith-based organizations, foster care providers, juvenile and family courts, and others to recognize and reduce risks related to substance use, and the early signs of problematic use and of substance use disorders.",
    "(B) Grants to schools to develop and support student assistance programs, or other similar programs, designed to prevent and reduce substance use, and improve school retention and performance, by supporting students who are at risk of dropping out of school and promoting alternatives to suspension or expulsion that focus on school retention, remediation, and professional care. Schools with higher than average dropout rates should be prioritized for grants.",
    "(C) Grants to programs for outreach, education, and treatment for homeless youth and out-of-school youth with substance use disorders.",
    "(D) Access and linkage to care provided by county behavioral health programs for youth, and their families and caregivers, who have a substance use disorder or who are at risk for developing a substance use disorder.",
    "(E) Youth-focused substance use disorder treatment programs that are culturally and gender competent, trauma informed, evidence based, and that provide a continuum of care that includes screening and assessment (substance use disorder as well as mental health), early intervention, active treatment, family involvement, case management, overdose prevention, prevention of communicable diseases related to substance use, relapse management for substance use and other cooccurring behavioral health disorders, vocational services, literacy services, parenting classes, family therapy and counseling services, medication-assisted treatments, psychiatric medication, and psychotherapy. When indicated, referrals must be made to other providers.",
    "(F) To the extent permitted by law and where indicated, interventions shall utilize a two-generation approach to addressing substance use disorders with the capacity to treat youth and adults together. This would include supporting the development of family-based interventions that address substance use disorders and related problems within the context of families, including parents, foster parents, caregivers, and all their children.",
    "(G) Programs to assist individuals, as well as families and friends of drug-using young people, to reduce the stigma associated with substance use including being diagnosed with a substance use disorder or seeking substance use disorder services. This includes peer-run outreach and education to reduce stigma, anti-stigma campaigns, and community recovery networks.",
    "(H) Workforce training and wage structures that increase the hiring pool of behavioral health staff with substance use disorder prevention and treatment expertise. Provide ongoing education and coaching that increases substance use treatment providers’ core competencies and trains providers on promising and evidence-based practices.",
    "(I) Construction of community-based youth treatment facilities.",
    "(J) The State Department of Health Care Services, the State Department of Public Health, and the State Department of Education may contract with each county behavioral health program for the provision of services.",
    "(K) Funds shall be allocated to counties based on demonstrated need, including the number of youth in the county, the prevalence of substance use disorders among adults, and confirmed through statistical data, validated assessments, or submitted reports prepared by the applicable county to demonstrate and validate need.",
    "(L) The State Department of Health Care Services, State Department of Public Health, and the State Department of Education shall periodically evaluate the programs they are funding to determine the effectiveness of the programs.",
    "(M) The State Department of Health Care Services, State Department of Public Health, and the State Department of Education may use up to 4 percent of the moneys allocated to the Youth Education, Prevention, Early Intervention and Treatment Account for administrative costs related to implementation, evaluation, and oversight of the programs.",
    "(N) If the Department of Finance ever determines that funding pursuant to cannabis taxation exceeds demand for youth prevention and treatment services in the state, the State Department of Health Care Services, State Department of Public Health, and the State Department of Education shall provide a plan to the Department of Finance to provide treatment services to adults as well as youth using these funds.",
    "(O) The State Department of Health Care Services, the State Department of Public Health, and the State Department of Education shall solicit input from volunteer health organizations, physicians who treat addiction, treatment researchers, family therapy and counseling providers, and professional education associations with relevant expertise as to the administration of any grants made pursuant to this paragraph.",
    "(P) On or before July 10, 2023, the State Department of Health Care Services shall provide to the Legislature, pursuant to Section 9795 of the Government Code, a spending report of funds from the Youth Education, Prevention, Early Intervention and Treatment Account for the 2021–22 and 2022–23 fiscal years. On or before July 10, 2024, and annually thereafter, the State Department of Health Care Services shall provide to the Legislature, pursuant to Section 9795 of the Government Code, a spending report of funds from the Youth Education, Prevention, Early Intervention and Treatment Account for the prior fiscal year.",
    "(2) Twenty percent shall be deposited in the Environmental Restoration and Protection Account, and disbursed by the Controller as follows:",
    "(A) To the Department of Fish and Wildlife and the Department of Parks and Recreation for the cleanup, remediation, and restoration of environmental damage in watersheds affected by cannabis cultivation and related activities, including, but not limited to, damage that occurred prior to enactment of this part, and to support local partnerships for this purpose. The Department of Fish and Wildlife and the Department of Parks and Recreation may distribute a portion of the funds they receive from the Environmental Restoration and Protection Account through grants for purposes specified in this paragraph. The Department of Fish and Wildlife shall use moneys made available pursuant to subparagraph (D) for purposes of this subparagraph to fund its activities required pursuant to Sections 1024 and 1025 of the Fish and Game Code.",
    "(B) To the Department of Fish and Wildlife and the Department of Parks and Recreation for the stewardship and operation of state-owned wildlife habitat areas and state park units in a manner that discourages and prevents the illegal cultivation, production, sale, and use of cannabis and cannabis products on public lands, and to facilitate the investigation, enforcement, and prosecution of illegal cultivation, production, sale, and use of cannabis or cannabis products on public lands.",
    "(C) To the Department of Fish and Wildlife to assist in funding the watershed enforcement program and multiagency task force established pursuant to subdivisions (b) and (c) of Section 12029 of the Fish and Game Code to facilitate the investigation, enforcement, and prosecution of these offenses and to ensure the reduction of adverse impacts of cannabis cultivation, production, sale, and use on fish and wildlife habitats throughout the state.",
    "(D) For purposes of this paragraph, the Secretary of the Natural Resources Agency shall determine the allocation of revenues between the Department of Fish and Wildlife and the Department of Parks and Recreation. During the first five years of implementation, first consideration should be given to funding purposes specified in subparagraph (A).",
    "(E) Funds allocated pursuant to this paragraph shall be used to increase and enhance activities described in subparagraphs (A), (B), and (C), and not replace allocation of other funding for these purposes. Accordingly, annual General Fund appropriations to the Department of Fish and Wildlife and the Department of Parks and Recreation shall not be reduced below the levels provided in the Budget Act of 2014 (Chapter 25 of the Statutes of 2014).",
    "(3) Twenty percent shall be deposited into the State and Local Government Law Enforcement Account and disbursed by the Controller as follows:",
    "(A) To the Department of the California Highway Patrol for conducting training programs for detecting, testing, and enforcing laws against driving under the influence of alcohol and other drugs, including driving under the influence of cannabis. The Department of the California Highway Patrol may hire personnel to conduct the training programs specified in this subparagraph.",
    "(B) To the Department of the California Highway Patrol to fund internal California Highway Patrol programs and grants to qualified nonprofit organizations and local governments for education, prevention, and enforcement of laws related to driving under the influence of alcohol and other drugs, including cannabis; programs that help enforce traffic laws, educate the public in traffic safety, provide varied and effective means of reducing fatalities, injuries, and economic losses from collisions; and for the purchase of equipment related to enforcement of laws related to driving under the influence of alcohol and other drugs, including cannabis.",
    "(C) To the Board of State and Community Corrections for making grants to local governments to assist with law enforcement, fire protection, or other local programs addressing public health and safety associated with the implementation of the Control, Regulate and Tax Adult Use of Marijuana Act. A local government shall be eligible for a grant only if it either allows the retail sale of cannabis in storefronts or, for jurisdictions with a population of 10,000 residents or less, allows cannabis delivery in the jurisdiction that serves both medicinal and adult-use consumers. The Board of State and Community Corrections shall prioritize grant awards for local governments whose grant application includes illicit cannabis enforcement. The board may award grants both competitively and based on a formula to provide consistent and ongoing funding for local governments to implement the programs described in this subparagraph.",
    "(D) For purposes of this paragraph, the Department of Finance shall determine the allocation of revenues between the agencies; provided, however, beginning in the 2022–23 fiscal year the amount allocated pursuant to subparagraph (A) shall not be less than ten million dollars ($10,000,000) annually and the amount allocated pursuant to subparagraph (B) shall not be less than forty million dollars ($40,000,000) annually. In determining the amount to be allocated before the 2022–23 fiscal year pursuant to this paragraph, the Department of Finance shall give initial priority to subparagraph (A).",
    "(g) Funds allocated pursuant to subdivision (f) shall be used to increase the funding of programs and purposes identified and shall not be used to replace allocation of other funding for these purposes.",
    "(h) Effective July 1, 2028, the Legislature may amend this section by majority vote to further the purposes of the Control, Regulate and Tax Adult Use of Marijuana Act, including allocating funds to programs other than those specified in subdivisions (d) and (f). Any revisions pursuant to this subdivision shall not result in a reduction of funds to accounts established pursuant to subdivisions (d) and (f) in any subsequent year from the amount allocated to each account in the 2027–28 fiscal year. Prior to July 1, 2028, the Legislature may not change the allocations to programs specified in subdivisions (d) and (f)."]
  -- CA:34019.01@RTC34019.01.20225634
  | .regulatedBudget34019_01 =>
    ["Notwithstanding subdivision (f) of Section 34019, for the 2021–22 fiscal year, the 2022–23 fiscal year, and the 2023–24 fiscal year, after disbursing funds pursuant to subdivisions (a), (b), (c), (d), and (e) of Section 34019, by November 1 following the fiscal year, the Controller shall disburse funds deposited in the tax fund during the prior fiscal year into sub-trust accounts in an amount not to exceed the 2020–21 fiscal year baseline. Any amount of funds that exceeds the 2020–21 fiscal year baseline shall remain in the tax fund for that fiscal year and shall be disbursed, as follows:",
    "(a) (1) For the 2021–22 fiscal year, by November 1, 2022, the Controller shall disburse from the tax fund, to the extent available, an amount necessary to enable funds disbursed to the sub-trust accounts for the 2021–22 fiscal year pursuant to subdivision (f) of Section 34019 and Section 34019.1 to be equal to the 2020–21 fiscal year baseline.",
    "(2) For the 2022–23 fiscal year, by November 1, 2023, the Controller shall disburse, to the extent available, an amount necessary to enable funds disbursed to the sub-trust accounts for the 2022–23 fiscal year pursuant to subdivision (f) of Section 34019 and Section 34019.1 to be equal to the 2020–21 fiscal year baseline.",
    "(3) For the 2023–24 fiscal year, by November 1, 2024, the Controller shall disburse, to the extent available, an amount necessary to enable funds disbursed to the sub-trust accounts for the 2023–24 fiscal year pursuant to subdivision (f) of Section 34019 and Section 34019.1 to be equal to the 2020–21 fiscal year baseline.",
    "(b) On or before January 1, 2026, any remaining moneys in the tax fund retained pursuant to this section and any interest derived shall be disbursed to the sub-trust accounts pursuant to subdivision (f) of Section 34019."]
  -- CA:34019.1@RTC34019.1.20225635
  | .regulatedBudget34019_1 =>
    ["(a) In the 2022–23 fiscal year, the sum of ten thousand dollars ($10,000) is hereby appropriated from the General Fund for the purposes of this section. In the 2023–24 fiscal year, the sum of one hundred fifty million dollars ($150,000,000) is hereby appropriated from the General Fund, as specified in subdivision (b), for the purposes of this section. In no event shall any funds in excess of those amounts be transferred pursuant to this section. These funds shall be available for encumbrance or expenditure until June 30, 2025.",
    "(b) Upon the order of the Department of Finance, the Controller shall make the following transfers from the General Fund, in an amount not to exceed one hundred fifty million dollars ($150,000,000) in fiscal years 2023–24 and 2024–25, cumulatively:",
    "(1) By November 1, 2023, the Controller shall, subject to the limitation in subdivision (a), transfer from the General Fund an amount that would enable funds disbursed to the sub-trust accounts for the 2022–23 fiscal year, pursuant to subdivision (f) of Section 34019, Section 34019.01, and this paragraph, to be equal to the 2020–21 fiscal year baseline.",
    "(2) By November 1, 2024, the Controller shall, subject to the limitation in subdivision (a), transfer from the General Fund an amount that would enable funds disbursed to the sub-trust accounts for the 2023–24 fiscal year, pursuant to subdivision (f) of Section 34019, Section 34019.01, and this paragraph, to be equal to the 2020–21 fiscal year baseline.",
    "(c) This section shall remain in effect only until December 31, 2026, and as of that date is repealed."]
  -- CA:34020.1@RTC34020.1.20225636
  | .regulatedBudget34020_1 =>
    ["(a) On or before March 1, 2025, the Department of Cannabis Control, in consultation with the Department of Finance and the California Department of Tax and Fee Administration, shall submit a report to the Legislature on the condition and health of the cannabis industry in the state. The report shall include, but is not limited to, the following information:",
    "(1) How many local jurisdictions have permitted commercial cannabis activity.",
    "(2) How many local jurisdictions have not permitted commercial cannabis activity.",
    "(3) Information or analysis concerning the potential expansion or contraction of the cannabis market in the state, which may include information concerning any increase in retail cannabis sales and activity in the illicit market.",
    "(4) How many equity licensees have been approved by the Department of Cannabis Control.",
    "(5) In what counties the state equity licensees located.",
    "(6) The health of the Cannabis Tax Fund, and any future projections of Cannabis Tax Fund revenues.",
    "(7) Information on the viability of cannabis businesses in the state, and the ability to continue to operate cannabis businesses in the state, from a general and equity licensee standpoint.",
    "(8) The impacts of the suspension of the cultivation tax imposed by paragraph (2) of subdivision (a) of Section 34012, including whether that suspension resulted in a decrease in retail cannabis prices or increased participation in the legal cannabis market.",
    "(b) The report may include recommendations to strengthen the state’s legal cannabis market.",
    "(c) The Department of Cannabis Control may contract with a public university or universities in California to prepare the report. Subject to approval by the Department of Cannabis Control, the university or universities may contract with other organizations in connection with the report.",
    "(d) The Department of Cannabis Control may consolidate this report with any other reports required under Division 10 (commencing with Section 26000) of the Business and Professions Code."]
  -- CA:38104@RTC38104.198194715
  | .timberPower38104 =>
    ["“Timber owner” means any person who owns timber immediately prior to felling or the first person who acquires either the legal title or beneficial title to timber after it has been felled from land owned by a federal agency or any other person or agency or entity exempt from property taxation under the Constitution or laws of the United States or under the Constitution or laws of the State of California. “Timber owner” includes any person who owns or acquires legal title or beneficial title to downed timber in this state.",
    "“Timber owner” also includes the seller of timber located on land owned by that seller if the timber sales agreement, contract, or other document provides for the payment of the purchase price on the basis of actual timber volume scaled and does not contain a passage of title clause."]
  -- CA:38108@RTC38108.1981714426
  | .timberPower38108 =>
    ["“Scaling date” means the date when the quantity of timber harvested, by species, is first definitely determined.",
    "Except for national forest timber, the scaling date shall be no later than the date of delivery of the felled trees to the storage or wood-processing area, whichever is first, or an alternative approved by the board. For national forest timber, the definitely determined timber volume included in forest service, United States Department of Agriculture, billing statements to timber sale contract holders, or an alternative approved by the board after a public hearing, shall be the basis for tax payment."]
  -- CA:38109@RTC38109.1976176
  | .timberPower38109 =>
    ["“Immediate harvest value” means the amount that each species or subclassification of timber would sell for on the stump at a voluntary sale made in the ordinary course of business for purposes of immediate harvest. Such immediate harvest values shall be expressed in terms of amount to the nearest dollar per thousand board feet, net Scribner Decimal C log rule, or other unit of measure chosen by the board, and shall be determined in a manner which makes reasonable and adequate allowances for age, size, quality, costs of removal, accessibility to point of conversion, market conditions and all other relevant factors as determined by the board.",
    "For the purposes of this section, the immediate harvest value of Christmas trees shall be the sale price of the Christmas trees in quantities of 100 trees or more in the market area nearest to the place where the trees are cut.",
    "Prior to December 31, 1976, and periodically thereafter as determined by the board, the board in consultation with the Timber Advisory Committee and with the California Division of Forestry and after public hearings, shall adopt rules and regulations establishing a standard unit of measure and establishing conversion factors which convert prevalent units of measure in use in California to Scribner Decimal C log rule or other unit of measure chosen as a standard."]
  -- CA:38116@RTC38116.19985919
  | .timberPower38116 =>
    ["(a) Subject to the limitation in subdivision (b), there is exempted from the tax imposed by this part timber whose immediate harvest value is so low that, if not exempt, the tax on the timber would amount to less than the cost of administering and collecting the tax, as determined by the board by rule. The board, after consultation with the Timber Advisory Committee, shall establish by rule the level at which the tax that would apply is less than the cost to administer and collect the tax.",
    "(b) The board shall have no authority to exempt timber with an estimated immediate harvest value of more than three thousand dollars ($3,000)."]
  -- CA:38202@RTC38202.198126123
  | .timberPower38202 =>
    ["During December, 1978, and December of each subsequent year, after public hearings, the board shall adjust the yield tax rate to the nearest one-tenth of 1 percent in the same proportion that the average rate of general property taxation in the rate adjustment counties in the current tax year differs from the average rate of general property taxation in the rate adjustment counties in the preceding tax year. The board shall compute the average rate of general property taxation in the rate adjustment counties by (a) adding the county, city, school district, and other general taxes, but not the special taxes on intangibles, aircraft, or any other property, which is subject to a uniform statewide tax rate, nor special assessments, and (b) dividing the amount obtained by the total assessed valuation in the rate adjustment counties, exclusive of the homeowners’ and business inventory exemptions, as shown by the county tax rolls for the same year.",
    "“Total assessed valuation,” as used in this section, does not include the assessment of property which is subject to a uniform statewide tax rate.",
    "“Special assessment” as used in this section, means any amount levied solely against land or land and improvements.",
    "When calculating the yield tax rate for the 1981–82 fiscal year, the 1980–81 average rate of general property taxation should first be divided by four."]
  -- CA:38204@RTC38204.1994122216
  | .timberPower38204 =>
    ["(a) On or before December 31, 1976, and periodically thereafter as determined by the board, the board after consultation with the Timber Advisory Committee and after public hearings held pursuant to the Administrative Procedure Act, shall designate areas containing timber having similar growing, harvesting, and marketing conditions to be used as timber value areas for the preparation and application of immediate harvest values. The board may designate areas for timber standing on lands owned by local agencies and on timberland as defined in Section 51104 of the Government Code and designate separate areas for timber standing on national forest lands owned by the United States government. On or before March 1, 1977, for timber harvested between April 1 and December 31, 1977, and on or before December 31, 1977, and on June 30 and December 31 of each year thereafter for timber harvested during the succeeding two calendar quarters, the board, after consultation with the Timber Advisory Committee, shall estimate the immediate harvest values of each species or subclassification of timber within those areas as of the initial date of the period. These values shall be determined under rules adopted pursuant to the Administrative Procedure Act from the best evidence available, including (1) gross proceeds from sales on the stump of similar timber of like quality and character at similar locations, or (2) gross proceeds from sales of logs, or of finished products, adjusted to reflect only the portion of those proceeds attributable to value on the stump immediately prior to harvest, or a combination of (1) and (2), and shall be determined in a manner that makes reasonable allowance for differences in age, size, quality, cost of removal, accessibility to point of conversion, market conditions and other relevant factors.",
    "(b) The board, either on its own motion after consultation with the Timber Advisory Committee or in response to application from a timber owner, may modify the immediate harvest values to reflect material changes in timber values that result from fire, blowdown, ice storm, flood, disease, insect damage or other cause, for any area or part thereof in which damaged timber is located. The board shall specify any additional accounting or other requirements to be complied with in reporting and paying the tax on that timber."]
  -- CA:38574@RTC38574.198518620
  | .timberPower38574 =>
    ["(a) Upon termination, dissolution, or abandonment of a corporate business, any officer or other person having control or supervision of, or who is charged with the responsibility for the filing of returns or the payment of tax, or who is under a duty to act for the corporation in complying with any requirement of this part, shall be personally liable for any unpaid taxes and interest and penalties on those taxes, if that officer or other person willfully fails to pay or to cause to be paid any taxes due from the corporation pursuant to this part.",
    "(b) The officer or other person shall be liable only for taxes which became due during the period he or she had the control, supervision, responsibility, or duty to act for the corporation described in subdivision (a), plus interest and penalties on those taxes.",
    "(c) For purposes of this section, “willfully fails to pay or cause to be paid” means that the failure was the result of an intentional, conscious, and voluntary course of action.",
    "(d) The sum due for the liability under this section may be collected by determination and collection in the manner provided in Chapter 5 (commencing with Section 38401) and Chapter 6 (commencing with Section 38501)."]
  -- CA:38903@RTC38903.1983128147
  | .timberPower38903 =>
    ["(a) All taxes, interest, penalties and other amounts paid or collected pursuant to this part on or before July 31, 1983, except taxes paid or collected pursuant to Section 38301, shall be deposited in the Timber Tax Fund, which is hereby created.",
    "(b) On and after August 1, 1983, all taxes, interest, penalties, and other amounts paid or collected pursuant to this part shall be deposited in the Timber Tax Fund."]
  -- CA:38904@RTC38904.199794015
  | .timberPower38904 =>
    ["The money in the Timber Tax Fund is appropriated as follows:",
    "(a) To reimburse the General Fund for funds advanced for costs incurred by the board in administration of this part as follows:",
    "(1) Four hundred sixty-seven thousand nine hundred thirty dollars ($467,930) for fiscal years 1975–76 and 1976–77.",
    "(2) Amounts identified and approved in subsequent fiscal years as approved in the Budget Bill. One-half of this amount shall be reimbursed to the General Fund between November 1 and November 10, and the remaining one-half between May 1 and May 10. In the event that not all funds approved in the Budget Bill are actually expended by the board, then in the succeeding fiscal year, the amount to be reimbursed to the General Fund between November 1 and November 10 shall be reduced by an amount equal to the unexpended appropriation of the preceding fiscal year.",
    "(b) To reimburse the General Fund for funds advanced for costs incurred by the State Forester in administration of Section 4582.8 of the Public Resources Code as follows:",
    "(1) Thirteen thousand five hundred dollars ($13,500) for fiscal years 1975–76 and 1976–77.",
    "(2) Amounts identified and approved in subsequent fiscal years as approved in the Budget Bill.",
    "(c) To the Controller to allocate pursuant to Sections 38905 and 38905.1.",
    "(d) To pay refunds authorized by this part of taxes imposed pursuant to Section 38115 and interest, penalties, and other amounts paid or collected pursuant to this part and deposited in the Timber Tax Fund."]
  -- CA:40010@RTC40010.1974991
  | .timberPower40010 =>
    ["“Electric utility” means any person engaged in producing, generating, transmitting, furnishing, distributing or delivering electrical energy for sale without regard to whether the person is subject to regulation or is regulated by the Public Utilities Commission. The term does not include a person who generates electrical energy or redistributes electrical energy solely for his own use or for the use of his tenants and not for sale to others.",
    "When the board determines that it is necessary for the efficient administration of this part, the board may regard any person not primarily engaged in the business of selling electrical energy who purchases electrical energy for distribution to others as a consumer and not as an electric utility."]
  -- CA:40016@RTC40016.2002112455
  | .timberPower40016 =>
    ["(a) A surcharge is imposed on the consumption in this state of electrical energy purchased from an electric utility on and after January 1, 2003, at the rate of three-tenths mill ($0.0003) per kilowatt-hour, or at the rate determined pursuant to subdivision (b).",
    "(b) The Energy Commission shall fix the rate at a public meeting in each November for each calendar year starting the following January. Under no circumstances may the rate fixed exceed three-tenths mill ($0.0003) per kilowatt-hour. If the commission fails to fix the rate in any November, the surcharge shall continue at the rate in effect during that November."]
  -- CA:40023@RTC40023.1974991
  | .timberPower40023 =>
    ["An electric utility is relieved from liability to collect the surcharge insofar as the base upon which the surcharge is imposed is represented by accounts which have been found to be worthless and charged off in accordance with generally accepted accounting principles. If the electric utility has previously paid the amount of the surcharge it may, under regulations prescribed by the board, take as a deduction on its return the amount found to be worthless and charged off. If any such accounts are thereafter collected in whole or in part the surcharge so collected shall be paid with the first return filed after such collection.",
    "The board may by regulation promulgate such other rules with respect to uncollected or worthless accounts as it shall deem necessary to the fair and efficient administration of this part."]
  -- CA:40061@RTC40061.200245916
  | .timberPower40061 =>
    ["On or before the last day of the month following each calendar quarter, a return for the preceding quarterly period shall be filed with the board in the form as prescribed by the board, which may include, but not be limited to, electronic media.",
    "A return shall be filed by every electric utility and by every person purchasing electrical energy, the consumption of which is subject to the surcharge and who has not paid the surcharge billed and required to be collected by an electric utility. The return shall be signed by the person required to file the return or by his or her duly authorized agent. Returns shall be authenticated in a form or pursuant to methods as may be prescribed by the board."]
  -- CA:40182@RTC40182.198210679
  | .timberPower40182 =>
    ["All money deposited in the Energy Resources Surcharge Fund under this part shall upon order of the Controller be drawn therefrom and transferred to pay the refunds authorized by this part. The balance shall be transferred to the Energy Resources Programs Account, which is hereby created in the General Fund.",
    "It is the intent of the Legislature that the funds in the Energy Resources Programs Account be used for ongoing energy programs and energy projects deemed appropriate by the Legislature, including, but not limited to, the activities of the State Energy Resources Conservation and Development Commission.",
    "Notwithstanding any other provisions of law to the contrary, all appropriations from the Energy Resources Programs Account shall be made by the annual Budget Act."]
  -- CA:40208@RTC40208.19924389
  | .timberPower40208 =>
    ["Procedures of the board, relating to appeals staff review conferences before a staff attorney of supervising tax auditor independent of the assessing department, shall include all of the following:",
    "(a) Any conference shall be held at a reasonable time at a board office that is convenient to the taxpayer.",
    "(b) The conference may be recorded only if prior notice is given to the taxpayer and the taxpayer is entitled to receive a copy of the recording.",
    "(c) The taxpayer shall be informed prior to any conference that he or she has a right to have present at the conference his or her attorney, accountant, or other designated agent."]
  -- CA:38101.5@RTC38101.5.199016005
  | .timberPower38101_5 =>
    ["(a) The Legislature finds and declares that the forest resources and timberlands of the state are among the most valuable of the natural renewable resources of the state and that there is great concern throughout the state relating to their protection, restoration, and utilization.",
    "(b) The Legislature further finds and declares that the forest resources and timberlands of the state produce timber and other forest products, recreational opportunities, regional economic vitality, employment opportunities, and aesthetic enjoyment while providing watershed protection and maintaining fisheries and wildlife.",
    "(c) The Legislature further finds and declares that it is the policy of this state to encourage prudent and responsible forest resource management calculated to serve the public’s need for timber and other forest products, while giving consideration to the public’s need for watershed protection, fisheries and wildlife, employment opportunities, regional economic vitality, and recreational opportunities alike in this and future generations.",
    "(d) The Legislature further finds that it is not the intent of the Legislature by the enactment of this part to take private property for public use without payment of just compensation in violation of the California and United States Constitutions."]
  -- CA:38905.1@RTC38905.1.19962482
  | .timberPower38905_1 =>
    ["(a) Commencing with the 1983–84 fiscal year, the Controller shall, pursuant to subdivision (c) of Section 38904, on November 30 and May 31 of each fiscal year, transmit to county treasurers the balance that existed in the Timber Tax Fund on the preceding November 10 or May 10, respectively, in accordance with the following allocation schedule:",
    "(1) For the 1983–84 fiscal year, 50 percent of the balance in Timber Tax Fund shall be transmitted to county treasurers based on the annual yield tax revenue guarantee certified for each county pursuant to subdivision (c) or (e) of Section 27423 of the Government Code. The remaining 50 percent of the balance in the fund shall be transmitted to county treasurers in the same proportion that the balance to be transmitted was generated from each county, as certified by the State Board of Equalization.",
    "(2) For the 1984–85 fiscal year and each fiscal year thereafter, 100 percent of the balance in the fund shall be transmitted to county treasurers in the same proportion that the balance to be transmitted was generated from each county, as certified by the State Board of Equalization.",
    "(b) Upon receipt of funds pursuant to subdivision (a), the county auditor shall within 10 days distribute the funds among the jurisdictions (as defined in Section 95) within the county in the same proportion that each jurisdiction’s minimum revenue guarantee, determined pursuant to Section 27423 of the Government Code, bears to the total of all those amounts for all jurisdictions within the county.",
    "(c) It is the intent of the Legislature that the provisions of subdivision (a) shall provide a final and conclusive disposition of the problem of allocating yield tax revenues among counties entitled to those revenues."]
  -- CA:46011@RTC46011.202111586
  | .resourceFees46011 =>
    ["(a) “Facility” means any of the following located in state waters or located where an oil spill may impact state waters:",
    "(1) A building, structure, installation, or equipment used in oil exploration, oil well drilling operations, oil production, oil refining, oil storage, oil gathering, oil processing, oil transfer, oil distribution, or oil transportation.",
    "(2) A marine terminal.",
    "(3) A pipeline that transports oil.",
    "(4) A railroad that transports oil as cargo.",
    "(5) A drill ship, semisubmersible drilling platform, jack-up type drilling rig, or any other floating or temporary drilling platform.",
    "(6) A renewable fuel production facility.",
    "(7) A renewable fuel receiving facility.",
    "(b) “Facility” does not include any of the following:",
    "(1) A vessel, except a vessel located and used for any purpose described in paragraph (5) of subdivision (a).",
    "(2) An owner or operator subject to Chapter 6.67 (commencing with Section 25270) of or Chapter 6.75 (commencing with Section 25299.10) of Division 20 of the Health and Safety Code.",
    "(3) Operations on a farm, nursery, logging site, or construction site that are either of the following:",
    "(A) Do not exceed 20,000 gallons in a single storage tank.",
    "(B) Have a useable tank storage capacity not exceeding 75,000 gallons.",
    "(4) A small craft refueling dock."]
  -- CA:46012@RTC46012.199636214
  | .resourceFees46012 =>
    ["“Designated amount” means an amount equal to one hundred nine million seven hundred fifty thousand dollars ($109,750,000), subject to the following:",
    "(a) Fifty-four million eight hundred seventy-five thousand dollars ($54,875,000) shall be retained in the Oil Spill Response Trust Fund as cash.",
    "(b) Fifty-four million eight hundred seventy-five thousand dollars ($54,875,000) shall be accessible in the Oil Spill Response Trust Fund in the form of financial security obtained by the Treasurer."]
  -- CA:46024@RTC46024.202111590
  | .resourceFees46024 =>
    ["(a) “Renewable fuel” means any liquid produced from nonpetroleum renewable resources that is used or useable as a fuel, or such liquid that may be blended with other types of fuels. Renewable fuel includes fuels that may contain up to 5 percent petroleum product.",
    "(b) “Renewable fuel production facility” means a facility that produces renewable fuel for blending or shipment.",
    "(c) “Renewable fuel receiving facility” means a facility that is the first point of receipt of renewable fuel in the state that originated from outside the state that receives renewable fuel delivered by railroad tank car, tank truck, pipeline, or vessel. A renewable fuel receiving facility may include, but is not limited to, a refinery, a marine terminal, a rail tank car to tank truck transfer facility, or other storage and distribution facility."]
  -- CA:46054@RTC46054.200737319
  | .resourceFees46054 =>
    ["(a) The board shall notify the feepayers that, as of the first of the month following the notification, no fee shall be imposed whenever the administrator, in consultation with the board, and with the approval of the Treasurer, determines that the amount in the Oil Spill Response Trust Fund, collected pursuant to Section 46052, is equal to the amount specified in subdivision (a) of Section 46012, and the collection of the fee is not required for any of the following purposes:",
    "(1) The purposes specified in subdivision (k) of Section 8670.48 of the Government Code.",
    "(2) To repay any draw on a financial security obtained by the Treasurer pursuant to subdivision (o) of Section 8670.48 of the Government Code, including any principal, interest, premium, fees, charges, or costs of any kind incurred in connection with that financial security.",
    "(3) To repay any borrowing by the Treasurer pursuant to Article 7.5 (commencing with Section 8670.53.1) of Chapter 7.4 of Division 1 of Title 2 of the Government Code, including any principal, interest, premium, fees, charges, or costs of any kind incurred in connection with that borrowing.",
    "(b) Whenever the fee has ceased to be imposed in accordance with subdivision (a), the administrator may direct the board to resume collection of the fee, if the administrator, in consultation with the board, pursuant to paragraph (1) of subdivision (f) of Section 8670.48 of the Government Code, makes one of the following determinations:",
    "(1) The amount in the Oil Spill Response Trust Fund is less than or equal to 95 percent of the amount specified in subdivision (a) of Section 46012.",
    "(2) Additional money is required for the purposes specified in subdivision (k) of Section 8670.48 of the Government Code.",
    "(3) That revenue is necessary to repay any draw on a financial security obtained by the Treasurer pursuant to subdivision (o) of Section 8670.48 of the Government Code or any borrowing by the Treasurer pursuant to Article 7.5 (commencing with Section 8670.53.1) of the Government Code, including any principal, interest, premium, fees, charges, or costs of any kind incurred in connection with those borrowings or that financial security.",
    "(c) If the administrator directs the board to resume collection of the fee, the board shall notify the feepayers, upon the first of the month following the notification, that the fee will be imposed."]
  -- CA:46101@RTC46101.202111594
  | .resourceFees46101 =>
    ["(a) Every person who operates a refinery in this state, a marine terminal in the state, or operates a pipeline to transport crude oil out of the state or petroleum products into the state shall register with the California Department of Tax and Fee Administration for the purposes of Section 8670.48 of the Government Code.",
    "(b) Every person who operates a refinery in the state, a marine terminal in the state, a renewable fuel receiving facility in the state, or a renewable fuel production facility in the state shall register with the California Department of Tax and Fee Administration for the purposes of Section 8670.40 of the Government Code."]
  -- CA:46151@RTC46151.202111595
  | .resourceFees46151 =>
    ["(a) The fees collected and administered under Sections 46051 and 46052 are due and payable to the California Department of Tax and Fee Administration monthly on or before the 25th day of the calendar month following the monthly period for which the fee is due. Each feepayer, on or before the 25th day of the month following each monthly period, shall file a return for the preceding monthly period, using electronic media, showing the information required to be reported by Sections 8670.40 and 8670.48 of the Government Code and any other information that the California Department of Tax and Fee Administration determines to be necessary to carry out this part. Returns shall be authenticated in a form, or pursuant to methods, as may be prescribed by the California Department of Tax and Fee Administration.",
    "(b) The feepayer shall file the return, together with a remittance of the amount of fee due, if any, payable to the California Department of Tax and Fee Administration on or before the 25th day of the month following the monthly period for which the fee is due.",
    "(c) In addition to the returns due pursuant to subdivision (a), each feepayer shall provide an annual information return, in the form as prescribed by the California Department of Tax and Fee Administration, which may include, but is not limited to, electronic media showing the information required to be reported by Section 8670.48 of the Government Code and any other information that the California Department of Tax and Fee Administration determines to be necessary to carry out this part. The feepayer shall deliver the return containing the required information for the preceding calendar year to the California Department of Tax and Fee Administration on or before February 1 of each year. Returns shall be authenticated in a form or pursuant to methods as may be prescribed by the California Department of Tax and Fee Administration."]
  -- CA:46653@RTC46653.200737320
  | .resourceFees46653 =>
    ["(a) Except as provided in subdivision (c), the administrator shall direct the board to provide refunds of the excess money whenever the administrator makes both of the following determinations:",
    "(1) The administrator determines, pursuant to subdivision (i) of Section 8670.48 of the Government Code, that the total amount in the Oil Spill Response Trust Fund, collected pursuant to Section 46052, exceeds the total of the amount specified in subdivision (a) of Section 46012.",
    "(2) The administrator determines additional collection is not necessary to provide for the purposes specified in paragraphs (1) to (6), inclusive, and paragraph (8), of subdivision (k) of Section 8670.48 of the Government Code or to repay any draw upon the financial security obtained by the Treasurer pursuant to subdivision (o) of Section 8670.48 of the Government Code or money borrowed pursuant to Article 7.5 (commencing with Section 8670.53.1) of Chapter 7.4 of Division 1 of Title 2 of the Government Code, including principal, interest, premium, fees, charges, or costs of any kind incurred in connection with those borrowings or that financial security.",
    "(b) The board, as directed by the administrator pursuant to subdivision (a), shall refund the excess money in that fund to each person who paid the fee to the state in proportion to the amount that person paid into the fund during the preceding 12 monthly reporting periods in which there was a fee due, including the month in which the fund exceeded the amount specified in subdivision (a) of Section 46012.",
    "(c) If the amount of money in the fund exceeds the amount specified in this section by 10 percent or less, the administrator is not required to order refunds pursuant to this section.",
    "(d) Nothing in this section shall require the refund of excess fees more frequently than once each year."]
  -- CA:47000@RTC47000.2022636
  | .resourceFees47000 =>
    ["(a) This part shall be known, and may be cited, as the Lithium Extraction Tax Law.",
    "(b) The purpose of this part is to promote a robust California-based lithium extraction industry that considers the needs of the local communities where the lithium extraction occurs, while recognizing the significant benefit of having a domestic supply of lithium for the state’s goals for reducing the emissions of greenhouse gases. By imposing a statewide tax on lithium extraction and preempting the taxing authority of counties, municipalities, and districts on the extraction and storage of lithium, lithium producers will have greater certainty about the potential costs of doing business and will be more likely to engage in lithium production activities.",
    "(c) It is the intent of the Legislature to comprehensively regulate the imposition and collection of taxes on the extraction and storage of lithium and to occupy the field to the exclusion of local action, except as specifically provided in this part.",
    "(d) The Legislature finds and declares that promoting the development of a robust lithium production industry in the state to reduce the impact of climate change is a matter of statewide concern and, therefore, is not a municipal affair as that term is used in Section 5 of Article XI of the California Constitution."]
  -- CA:47002@RTC47002.20235062
  | .resourceFees47002 =>
    ["For purposes of this part, the following definitions apply:",
    "(a) “Department” means the California Department of Tax and Fee Administration.",
    "(b) “Extraction” means the process of removing lithium from geothermal fluid, spodumene ore, rock, minerals, clay, or any other naturally occurring substance by a physical or chemical process.",
    "(c) “Geothermal fluid” means naturally occurring groundwater, brines, vapor, and steam associated with, or derived from, a geothermal resource.",
    "(d) “Geothermal resource” has the same meaning as defined in Section 6903 of the Public Resources Code.",
    "(e) “In this state” means within the exterior limits of the State of California and includes all territory within these limits owned by, or ceded to, the United States.",
    "(f) “Metric ton” means a unit of mass equal to 1,000 kilograms.",
    "(g) “Minerals” has the same meaning as defined in Section 2005 of the Public Resources Code.",
    "(h) “Producer” means any person who extracts lithium from geothermal fluid, spodumene ore, rock, minerals, clay, or any other naturally occurring substance in this state.",
    "(i) “Committee” means the Lithium Extraction Tax Citizens Oversight Committee."]
  -- CA:47010@RTC47010.2022636
  | .resourceFees47010 =>
    ["(a) Beginning January 1, 2023, a producer shall pay a lithium extraction excise tax upon each metric ton of lithium carbonate equivalent extracted from geothermal fluid, spodumene ore, rock, minerals, clay, or any other naturally occurring substance in this state, at the following amounts:Lifetime cumulative metric tons of lithium carbonate equivalent extracted by a producer: Applicable tax rate: 20,000 or less $400 per metric ton extracted. Over 20,000 but not over 30,000. $600 per metric ton extracted over 20,000 up to 30,000 metric tons, inclusive. Over 30,000 metric tons. $800 per metric ton extracted over 30,000.",
    "(b) (1) The tax brackets specified in subdivision (a) shall apply to the total metric tons of lithium carbonate extracted by a producer cumulatively beginning from the date the first metric ton of lithium carbonate was extracted. In each quarterly reporting period, as described in Section 47070, the producer shall add the amount of metric tons of lithium carbonate extracted during that quarter to the cumulative amount of lithium carbonate previously reported by the producer.",
    "(2) Where the permit (ownership) of a mine, lithium extraction facility, or well changes, the cumulative amount of lithium carbonate extracted previously reported by the producer shall be assumed to be 30,000 metric tons.",
    "(c) Beginning January 1, 2025, the lithium extraction tax rate imposed under subdivision (a) shall be adjusted annually by the department consistent with increases and decreases in the cost of living, as measured by the California Consumer Price Index issued by the Department of Industrial Relations or a successor agency, rounded to the nearest whole dollar. The first adjustment pursuant to this subdivision shall be an amount equal to the increase or decrease in the California Consumer Price Index for all urban consumers (CPI-U) from June 2023 to June 2024. Subsequent annual adjustments shall cover subsequent 12-month periods. The adjusted rate shall apply beginning the following January 1.",
    "(d) A producer shall remit the tax to the department in a manner and form as prescribed by this part."]
  -- CA:47020@RTC47020.2022636
  | .resourceFees47020 =>
    ["(a) It is the intent of the Legislature that this part preempt provisions pertaining to the imposition of taxes by counties, municipalities, and districts to the extent that the provisions are inconsistent with this part.",
    "(b) Except as provided in subdivision (c), the taxes imposed by this part are in lieu of all county, municipal, or district taxes on lithium extraction or lithium storage by producers.",
    "(c) This section does not prohibit the application of Part 1 (commencing with Section 6001), Part 1.5 (commencing with Section 7200), or Part 1.6 (commencing with Section 7251) to the sale, storage, use, or other consumption of lithium."]
  -- CA:47070@RTC47070.2022636
  | .resourceFees47070 =>
    ["(a) The taxes imposed by this part shall be due and payable quarterly on or before the last day of the month following each calendar quarter.",
    "(b) The payments shall be accompanied by a return filed by the producer using electronic media on or before the last day of the month following each quarterly period for the preceding quarterly period. Returns shall be authenticated in a form or pursuant to methods as may be prescribed by the department."]
  -- CA:47080@RTC47080.2022636
  | .resourceFees47080 =>
    ["(a) The department may prescribe, adopt, and enforce regulations relating to the administration and enforcement of this part, including, but not limited to, provisions governing collections, reporting, refunds, and appeals.",
    "(b) The department may prescribe, adopt, and enforce emergency regulations relating to the administration and enforcement of this part. Any emergency regulations prescribed, adopted, or enforced pursuant to this section shall be adopted in accordance with Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code, and, for purposes of that chapter, including Section 11349.6 of the Government Code, the adoption of these regulations is an emergency and shall be considered by the Office of Administrative Law as necessary for the immediate preservation of the public peace, health and safety, and general welfare."]
  -- CA:47090@RTC47090.2022636
  | .resourceFees47090 =>
    ["(a) A producer subject to this part shall register for a permit with the department using electronic media and shall set forth the name under which it transacts or intends to transact business and any other information as the department may require.",
    "(b) By September 1 of each year, the Department of Conservation shall provide to the department the annual reports submitted pursuant to Section 2207 of the Public Resources Code that report on the extraction of lithium from geothermal fluid, spodumene ore, rock, minerals, clay, or any other naturally occurring substance by a physical or chemical process."]
  -- CA:47100@RTC47100.20245961
  | .resourceFees47100 =>
    ["All revenues collected pursuant to this part, less refunds and reimbursement to the department for expenses incurred in the administration and collection of the taxes imposed by this part, shall be deposited into the Lithium Extraction Excise Tax Fund, which is hereby created in the State Treasury. Notwithstanding Section 13340 of the Government Code, moneys in the fund are continuously appropriated, without regard to fiscal year, as follows:",
    "(a) (1) Eighty percent shall be disbursed by the Controller to all counties in proportion to the amounts of the taxes, interest, penalties, and other amounts collected for lithium extraction within each county. Each county shall establish for deposit of these revenues an account or fund separate from the other accounts and funds of the county.",
    "(2) (A) Of the amount disbursed to the County of Imperial pursuant to this subdivision, the county shall establish a method to distribute an amount not less than 30 percent of that disbursed amount to the County of Imperial communities that are most directly and indirectly impacted by the lithium extraction activities, including, but not limited to, the following communities:",
    "(i) The directly affected communities listed below:",
    "(I) Bombay Beach.",
    "(II) The City of Brawley.",
    "(III) The City of Calipatria.",
    "(IV) Niland.",
    "(V) The City of Westmorland.",
    "(ii) The indirectly affected communities listed below:",
    "(I) Bard.",
    "(II) The City of Calexico.",
    "(III) Desert Shores.",
    "(IV) The City of El Centro.",
    "(V) Heber.",
    "(VI) The City of Holtville.",
    "(VII) The City of Imperial.",
    "(VIII) Ocotillo.",
    "(IX) Palo Verde.",
    "(X) Salton City.",
    "(XI) Salton Sea Beach.",
    "(XII) Seeley.",
    "(XIII) Winterhaven.",
    "(XIV) Vista Del Mar.",
    "(B) The County of Imperial shall annually, on a date and in a manner determined by the department, report to the department the communities to which funding was distributed pursuant to this paragraph.",
    "(b) Twenty percent shall be disbursed as follows:",
    "(1) Twenty percent of the revenues collected in the County of Imperial shall be deposited into the Salton Sea Lithium Fund created in Section 2951 of the Fish and Game Code.",
    "(2) Twenty percent of the revenues collected in a county other than the County of Imperial shall be disbursed to that county for distribution to communities in that county that are the most impacted by the lithium extraction activities."]
  -- CA:47115@RTC47115.20235063
  | .resourceFees47115 =>
    ["(a) Subject to subdivision (b), the committee shall report to the Legislature on how the revenues from the collection of the lithium extraction excise tax were distributed pursuant to subparagraph (A) of paragraph (2) of subdivision (a) of Section 47100 and how revenues deposited pursuant to subdivision (b) were allocated pursuant to Section 2951 of the Fish and Game Code in the prior fiscal year and any recommendations for improving the distribution or allocation, or both, of those revenues to enhance the health and welfare of the local communities where the lithium extraction occurs.",
    "(b) (1) Notwithstanding Section 10231.5 of the Government Code, the report required pursuant to subdivision (a) shall be submitted on April 1, 2027 and every April 1 thereafter.",
    "(2) The report shall be submitted in accordance with Section 9795 of the Government Code."]
  -- CA:50108@RTC50108.20247264
  | .resourceFees50108 =>
    ["(a) The fee imposed pursuant to Sections 25299.41 and 25299.43 of the Health and Safety Code shall be administered and collected by the California Department of Tax and Fee Administration in accordance with this part.",
    "(b) The inoperability of certain portions of Chapter 6.75 (commencing with Section 25299.10) of Division 20 of the Health and Safety Code pursuant to Section 25299.81 of the Health and Safety Code does not terminate the rights, obligations, or authorities, or any provision necessary to carry out the rights and obligations for the California Department of Tax and Fee Administration to collect unpaid fees pursuant to this part that are imposed, or to issue refunds or allow credits, dispose of moneys collected, or commence any action or proceeding regarding fees, pursuant to Article 5 (commencing with Section 25299.40) of Chapter 6.75 of Division 20 of the Health and Safety Code, as that article read on December 31, 2035, or that have become due before January 1, 2036, including any interest or penalties that accrue before, on, or after January 1, 2036, associated with those unpaid fees, for deposit into the Underground Storage Tank Cleanup Fund."]
  -- CA:46001.5@RTC46001.5.202111583
  | .resourceFees46001_5 =>
    ["(a) The California Department of Tax and Fee Administration may adopt regulations relating to the administration and enforcement of this part pursuant to the Administrative Procedure Act (Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code).",
    "(b) An emergency regulation adopted pursuant to amendments made to this part by Senate Bill 861 of the 2013–14 Regular Session or by Assembly Bill 148 of the 2021–22 Regular Session shall be deemed an emergency and necessary to avoid serious harm to the public peace, health, safety, or general welfare for the purposes of Sections 11346.1 and 11349.6 of the Government Code, and the California Department of Tax and Fee Administration is hereby exempt from the requirement that it describe facts showing the need for immediate action and from review by the Office of Administrative Law."]
  -- CA:43152@RTC43152.20247249
  | .wasteAccounts43152 =>
    ["(a) The California Department of Tax and Fee Administration shall establish and annually submit to each feepayer a consolidated statement of fees required to be paid by the feepayer to the California Department of Tax and Fee Administration pursuant to Sections 25205.2, 25205.5, and 25205.6 of, or described in Section 25205.25 of, the Health and Safety Code.",
    "(b) Notwithstanding any other law, any return or other document that is required to be submitted by a feepayer to the California Department of Tax and Fee Administration in connection with the payment of any fee specified in subdivision (a) shall instead be submitted together with the consolidated statement made pursuant to subdivision (a)."]
  -- CA:43804@RTC43804.199412239
  | .wasteAccounts43804 =>
    ["“Hazardous material” means any of the following:",
    "(1) A hazardous material as defined in Section 172 of Title 49 of the Code of Federal Regulations.",
    "(2) A hazardous material as defined in Section 25501 of the Health and Safety Code.",
    "(3) A hazardous material as defined in Section 2402.7 of the Vehicle Code.",
    "(4) A hazardous material as defined in Section 1160.3 of Title 13 of the California Code of Regulations."]
  -- CA:43806@RTC43806.199412239
  | .wasteAccounts43806 =>
    ["(a) “Surface transporter” means any surface transporter required to pay the fee established pursuant to Section 7714.5 of the Public Utilities Code.",
    "(b) Notwithstanding subdivision (a), the department may, by regulation, revise the definition of the term “surface transporter” for purposes of this part."]
  -- CA:43807@RTC43807.199412239
  | .wasteAccounts43807 =>
    ["The fee imposed on surface transporters of hazardous materials pursuant to Section 7714.5 of the Public Utilities Code shall be administered and collected by the board in accordance with this part and Part 30 (commencing with Section 55001) of Division 2 of this code, and shall be due and payable as follows:",
    "(a) The fee to be paid by motor carriers is due and payable on the last day of December for each state fiscal year.",
    "(b) The fee to be paid by railroads is due and payable within 30 days from the date of assessment and the feepayer shall deliver a remittance of the amount of the assessed fee to the office of the board within that 30-day period."]
  -- CA:45151@RTC45151.200245928
  | .wasteAccounts45151 =>
    ["(a) The fee imposed pursuant to Section 48000 of the Public Resources Code is due and payable to the board quarterly on or before the 25th day of the calendar month following the quarterly period for which the fee is due. Each feepayer shall prepare a return in the form as prescribed by the board, which may include, but not be limited to, electronic media, showing the total amount of solid waste subject to the fee, the amount of fee for the period covered by the return, and any other information that the board determines to be necessary. Returns shall be authenticated in a form or pursuant to methods as may be prescribed by the board.",
    "(b) The feepayer shall deliver the return, together with a remittance of the amount of fee due, to the office of the board on or before the 25th day of the calendar month following the quarterly period for which the fee is due."]
  -- CA:45901@RTC45901.20093185
  | .wasteAccounts45901 =>
    ["All fees, interest, and penalties imposed and all amounts of fee required to be paid to the state pursuant to Section 45051 shall be paid to the board in the form of remittances payable to the State Board of Equalization of the State of California. The board shall transmit the payments in the following manner:",
    "(a) The payments from the fees paid pursuant to paragraph (1) of subdivision (b) of Section 48000 of the Public Resources Code and related interest and penalties shall be transmitted to the Treasurer for deposit in the Integrated Waste Management Account in the Integrated Waste Management Fund.",
    "(b) The payments from the fees paid pursuant to paragraph (2) of subdivision (b) of Section 48000 of the Public Resources Code and related interest and penalties shall be transmitted to the State Solid Waste Postclosure and Corrective Action Trust Fund."]
  -- CA:45981@RTC45981.201065426
  | .wasteAccounts45981 =>
    ["(a) The board shall provide any information obtained under this part to the Department of Resources Recycling and Recovery.",
    "(b) The Department of Resources Recycling and Recovery and the board may utilize any information obtained pursuant to this part to develop data on the generation or disposal of solid waste within the state. Notwithstanding any other provision of this chapter, the Department of Resources Recycling and Recovery may make waste generation and disposal data available to the public."]
  -- CA:53001@RTC53001.20267401
  | .wasteAccounts53001 =>
    ["For purposes of this part, the following definitions apply:",
    "(a) “Department” means the California Department of Tax and Fee Administration.",
    "(b) “Fiscal year” means the 12-month period beginning on July 1 and ending on the following June 30.",
    "(c) “Gross income” means gross income, as that term is defined in Sections 17071 and 24271, derived from or attributable to this state.",
    "(d) “Private detention facility” and “private detention facility operator” have the same meanings as those terms are defined in Section 7320 of the Government Code."]
  -- CA:53002@RTC53002.20267401
  | .wasteAccounts53002 =>
    ["(a) Beginning July 1, 2028, and every July 1 thereafter, an annual tax is imposed upon all private detention facility operators equal to 25 percent of the operator’s gross income for that fiscal year.",
    "(b) The tax imposed by this section shall apply regardless of whether the contracting agency is federal, state, or local."]
  -- CA:53004@RTC53004.20267401
  | .wasteAccounts53004 =>
    ["(a) The department may prescribe, adopt, and enforce regulations relating to the administration and enforcement of this part, including, but not limited to, provisions governing collections, reporting, refunds, and appeals.",
    "(b) The department may prescribe, adopt, and enforce emergency regulations relating to the administration and enforcement of this part. Any emergency regulations prescribed, adopted, or enforced pursuant to this section shall be adopted in accordance with Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code, and, for purposes of that chapter, including Section 11349.6 of the Government Code, the adoption of these regulations is an emergency and shall be considered by the Office of Administrative Law as necessary for the immediate preservation of the public peace, health and safety, and general welfare."]
  -- CA:53005@RTC53005.20267401
  | .wasteAccounts53005 =>
    ["(a) (1) Subject to paragraph (2), all revenues collected pursuant to this part, less refunds and reimbursement to the department for expenses incurred in the administration and collection of the taxes imposed by this part, shall be deposited into the Due Process for All Fund, which is hereby created in the State Treasury.",
    "(2) In the event that Assembly Bill 2465 of the 2025–26 regular session is enacted, paragraph (1) shall not become operative, and instead all revenues collected pursuant to this part, less refunds and reimbursement to the department for expenses incurred in the administration and collection of the taxes imposed by this part, shall be deposited into the Due Process for All Fund, established pursuant to Section 7300.3 of the Government Code.",
    "(b) Moneys in the fund shall, upon appropriation by the Legislature, be used for immigration-related services."]
  -- CA:53006@RTC53006.20267401
  | .wasteAccounts53006 =>
    ["(a) The taxes imposed by this part shall be due and payable annually on or before July 31 following the close of the prior fiscal year.",
    "(b) The payments shall be accompanied by a return filed using electronic media on or before July 31 of each year for the preceding fiscal year. Returns shall be authenticated in a form or pursuant to methods as may be prescribed by the department."]
  -- CA:55191@RTC55191.202351135
  | .wasteAccounts55191 =>
    ["(a) To the extent that a feepayer is subject to liability for sales and use taxes pursuant to Section 6071.1 or 6814, the feepayer is also subject to liability for the same periods for taxes, fees, and surcharges administered pursuant to Part 30 (commencing with Section 55001), as applicable.",
    "(b) (1) For purposes of this section, “fees administered pursuant to Part 30 (commencing with Section 55001)” shall include, but are not limited to:",
    "(A) A charge pursuant to the Lead-Acid Battery Recycling Act of 2016 (Article 10.5 (commencing with Section 25215) of Chapter 6.5 of Division 20 of the Health and Safety Code).",
    "(B) A lumber products assessment pursuant to Article 9.5 (commencing with Section 4629) of Chapter 8 of Part 2 of Division 4 of the Public Resources Code.",
    "(C) A covered electronic waste recycling fee pursuant to the Electronic Waste Recycling Act of 2003 (Chapter 8.5 (commencing with Section 42460) of Part 3 of Division 30 of the Public Resources Code).",
    "(D) A California tire fee pursuant to Article 5 (commencing with Section 42885) of Chapter 17 of Part 3 of Division 30 of the Public Resources Code.",
    "(E) A California electronic cigarette excise tax pursuant to the Healthy Outcomes and Prevention Education (HOPE) Act (Part 13.6 (commencing with Section 31000)).",
    "(F) A cannabis excise tax pursuant to the Cannabis Tax Law (Part 14.5 (commencing with Section 34010)).",
    "(2) “Fees administered pursuant to Part 30 (commencing with Section 55001)” shall not include the fee administered pursuant to Local Prepaid Mobile Telephony Services Collection Act (Part 21.1 (commencing with Section 42100)).",
    "(c) This section shall be applied and administered in the same manner as specified in Sections 6071.1, 6811, 6812, 6813, 6814, and 6815."]
  -- CA:43002.3@RTC43002.3.20217383
  | .wasteAccounts43002_3 =>
    ["(a) For purposes of the collection of the fees specified in subdivision (a) of Section 25174 of the Health and Safety Code, a determination by the Department of Toxic Substances Control that a waste is nonhazardous shall be effective only for wastes generated and handled commencing with the month during which the Department of Toxic Substances Control receives a completed application for that determination.",
    "(b) This section shall become operative on July 1, 2022, and shall apply to the fees due after the June 2022 reporting period, including the prepayments due following the reporting period and the fee due and payable following the reporting period."]
  -- CA:43152.13@RTC43152.13.200245925
  | .wasteAccounts43152_13 =>
    ["(a) The fee imposed pursuant to Section 105190 of the Health and Safety Code, which is collected and administered under Section 43056, is due and payable on the last day of the second month following the end of the calendar year.",
    "(b) Every employer subject to the fee imposed pursuant to Section 105190 of the Health and Safety Code shall in the form as prescribed by the board, which may include, but not be limited to, electronic media file an annual return and pay the proper amount of fee due. Returns shall be authenticated in a form or pursuant to methods as may be prescribed by the board."]
  -- CA:43152.6@RTC43152.6.20247250
  | .wasteAccounts43152_6 =>
    ["(a) (1) (A) Except as provided in paragraph (2), the fee imposed pursuant to Section 25205.2 of the Health and Safety Code that is collected and administered under Section 43053 of this code is due and payable to the California Department of Tax and Fee Administration in two equal installments, on or before the last day of November and the last day of February of each fiscal year.",
    "(B) Notwithstanding subparagraph (A), for the 2023–24 fiscal year only, the facility fee imposed pursuant to Section 25205.2 of the Health and Safety Code and collected and administered under Section 43053 of this code is due and payable to the California Department of Tax and Fee Administration in two equal installments, on or before November 30, 2023, and February 28, 2024.",
    "(2) For the 2022–23 fiscal year, the fees imposed under subdivision (j) of Section 25205.2 of the Health and Safety Code collected and administered under Section 43053 are due and payable within 30 days after the date of assessment and every operator of a facility shall deliver a remittance of the amount of the assessed fee to the California Department of Tax and Fee Administration within that 30-day period.",
    "(b) Every operator of a facility subject to the fee imposed pursuant to Section 25205.2 of the Health and Safety Code shall file a fiscal year return accompanying the second installment payment required pursuant to subdivision (a), in the form prescribed by the California Department of Tax and Fee Administration, and pay the proper amount of fee due. Returns shall be filed with the California Department of Tax and Fee Administration using electronic media and authenticated in a form or pursuant to methods as may be prescribed by the California Department of Tax and Fee Administration. This subdivision does not apply to an operator with respect to the operation of a facility subject to the fee imposed under subdivision (j) of Section 25205.2 of the Health and Safety Code for the 2022–23 fiscal year.",
    "(c) For purposes of subdivision (a), the operator of a facility shall pay the applicable fee based on the type and size of the facility, as specified in Section 25205.2 of the Health and Safety Code.",
    "(d) This section shall become operative on July 1, 2022, and applies to the fees due for the 2022–23 fiscal year and thereafter."]
  -- CA:43152.8@RTC43152.8.20217398
  | .wasteAccounts43152_8 =>
    ["The department shall notify the California Department of Tax and Fee Administration of the occurrence of either of the following:",
    "(a) The issuance of a hazardous waste facilities permit or grant of interim status to any facility operator, who has not previously been granted interim status, within 30 days after the facility permit or grant of interim status is issued.",
    "(b) When any facility changes size or type specified in Section 25205.2 of the Health and Safety Code."]
  -- CA:43152.9@RTC43152.9.20217399
  | .wasteAccounts43152_9 =>
    ["(a) The fee imposed pursuant to Section 25205.6 of the Health and Safety Code, which is collected and administered under Section 43054, is due and payable on the last day of the second month following the end of the calendar year.",
    "(b) Every corporation, limited liability company, limited partnership, limited liability partnership, general partnership, and sole proprietorship subject to the fee imposed pursuant to Section 25205.6 of the Health and Safety Code shall file an annual return in the form as prescribed by the California Department of Tax and Fee Administration, and pay the proper amount of fee due. Returns shall be filed with the California Department of Tax and Fee Administration using electronic media and authenticated in a form or pursuant to methods as may be prescribed by the California Department of Tax and Fee Administration."]
  -- CA:43507.5@RTC43507.5.20266216
  | .wasteAccounts43507_5 =>
    ["(a) The Legislature hereby finds and declares that changes made to the imposition and administration of the disposal fee, generator fee, and transportable treatment unit fee set forth in Sections 28, 54, and 64 of Chapter 73 of the Statutes of 2021 were not intended to repeal the authority of the Department of Toxic Substances Control and the California Department of Tax and Fee Administration to continue to administer and collect those fees. Therefore, the California Department of Tax and Fee Administration may continue billing and collecting fees due, making any refunds and effecting any credits, disposing of the money collected, and assessing any interest or penalties that have accrued, and may commence or continue to pursue any action or proceeding regarding the following fees:",
    "(1) The disposal fee imposed pursuant to Section 25174.1 of the Health and Safety Code, as that section read on December 31, 2022, for hazardous waste disposed of on or before June 30, 2022, that was due and payable on or before September 30, 2022.",
    "(2) The generator fee imposed pursuant to Section 25205.5 of the Health and Safety Code, as that section read on December 31, 2021, for hazardous waste generated on or before December 31, 2021, that was due and payable on or before February 28, 2022.",
    "(3) The transportable treatment unit fee imposed pursuant to Section 25205.14 of the Health and Safety Code, as that section read on December 31, 2022, for each facility or transportable treatment unit authorized on or before June 30, 2022, and that was due and payable on or before December 31, 2022.",
    "(b) A fee, including any applicable penalty or interest, collected pursuant to this section shall be administered pursuant to this part as it read at the time the fees described in subdivision (a) were originally imposed."]
  -- CA:55363.5@RTC55363.5.20135322
  | .wasteAccounts55363_5 =>
    ["(a) Notwithstanding any other provision of this part, any person who purchases, installs, or uses in this state any automated sales suppression device or zapper or phantom-ware with the intent to defeat or evade the determination of an amount collected pursuant to this part is guilty of a misdemeanor.",
    "(b) (1) Any person who, for commercial gain, sells, purchases, installs, transfers, or possesses in this state any automated sales suppression device or zapper or phantom-ware with the knowledge that the sole purpose of the device is to defeat or evade the determination of an amount collected pursuant to this part is guilty of an offense punishable by a fine as specified in paragraph (2), by imprisonment in a county jail for not more than one year, or, pursuant to subdivision (h) of Section 1170 of the Penal Code, for 16 months, or two or three years, or by both that fine and imprisonment. In addition, any person who uses an automated sales suppression device or zapper or phantom-ware shall be liable for all taxes, interest, and penalties due as a result of the use of that device.",
    "(2) (A) Where a person is guilty of the offense described in paragraph (1) and the person sold, installed, transferred, or possessed three or fewer automated sales suppression devices or zappers or phantom-ware, that person shall be guilty of an offense punishable by a fine of not more than five thousand dollars ($5,000).",
    "(B) Where a person is guilty of the offense described in paragraph (1) and the person sold, installed, transferred, or possessed more than three automated sales suppression devices or zappers or phantom-ware, that person shall be guilty of an offense punishable by a fine of not more than ten thousand dollars ($10,000).",
    "(3) This subdivision shall not apply to a person that is a corporation that possesses any automated sales suppression device or zapper or phantom-ware for the sole purpose of developing hardware or software to combat the evasion of taxes by use of automated sales suppression devices or zappers or phantom-ware.",
    "(c) For purposes of this section:",
    "(1) “Automated sales suppression device” or “zapper” means a software program carried on a memory stick or removable compact disc, accessed through an Internet link, or accessed through any other means, that falsifies the electronic records of electronic cash registers and other point-of-sale systems, including, but not limited to, transaction data and transaction reports.",
    "(2) “Electronic cash register” means a device that keeps a register or supporting documents through the means of an electronic device or computer system designed to record transaction data for the purpose of computing, compiling, or processing retail sales transaction data in whatever manner.",
    "(3) “Phantom-ware” means a hidden, preinstalled, or installed at a later time programming option embedded in the operating system of an electronic cash register or hardwired into the electronic cash register that can be used to create a virtual second till or may eliminate or manipulate transaction records that may or may not be preserved in digital formats to represent the true or manipulated record of transactions in the electronic cash register.",
    "(4) “Transaction data” includes information regarding items purchased by a customer, the price for each item, a taxability determination for each item, a segregated tax or fee amount for each of the items subject to the tax or fee, the amount of cash or credit tendered, the net amount returned to the customer in change, the date and time of the purchase, the name, address, and identification number of the vendor, and the receipt or invoice number of the transaction.",
    "(d) This section shall not preclude prosecution under any other law."]
  -- CA:41003@RTC41003.1994120073
  | .phoneLines41003 =>
    ["“Person” includes an individual, firm, partnership, joint venture, limited liability company, association, cooperative organization, fraternal organization, nonprofit organization, corporation, estate, trust, business or common law trust, receiver, assignee for the benefit of creditors, trustee or trustee in bankruptcy.",
    "“Person” does not include a nonprofit hospital, nonprofit educational organization, or a public agency."]
  -- CA:41007@RTC41007.2019544
  | .phoneLines41007 =>
    ["(a) “Service supplier” shall mean a person supplying an access line to a service user in this state.",
    "(b) This section shall become operative on January 1, 2020."]
  -- CA:41009@RTC41009.20195411
  | .phoneLines41009 =>
    ["(a) “Service user” means any person that subscribes for the right to utilize an access line in this state who is required to pay a surcharge under the provisions of this part.",
    "(b) This section shall become operative on January 1, 2020."]
  -- CA:41020@RTC41020.202274710
  | .phoneLines41020 =>
    ["(a) (1) (A) On and after January 1, 2020, a 911 surcharge is hereby imposed on each access line for each month or part thereof for which a service user subscribes with a service supplier, at an amount determined under Article 2 (commencing with Section 41030). Beginning January 1, 2023, a separate 988 surcharge is hereby imposed on each access line for each month or part thereof for which a service user subscribes with a service supplier, at an amount determined under Article 2 (commencing with Section 41030).",
    "(B) The surcharges shall be paid by the service user as hereinafter provided.",
    "(2) On and after January 1, 2020, the purchase of prepaid mobile telephony services in this state shall be subject to the 911 surcharge set forth under Article 2 (commencing with Section 41030). The surcharge shall be paid by the prepaid consumer in accordance with Section 41028 and remitted and administered in accordance with this part. Beginning January 1, 2023, a separate 988 surcharge is hereby imposed on the purchase of prepaid mobile telephony services, at an amount determined under Article 2 (commencing with Section 41030).",
    "(b) The surcharges imposed shall not apply to either of the following:",
    "(1) In accordance with the Mobile Telecommunications Sourcing Act (Public Law 106-252), which is incorporated herein by reference, to any charges for mobile telecommunications services billed to a customer where those services are provided, or deemed provided, to a customer whose place of primary use is outside this state. Mobile telecommunications services shall be deemed provided by a customer’s home service provider to the customer if those services are provided in a taxing jurisdiction to the customer, and the charges for those services are billed by or for the customer’s home service provider.",
    "(2) To any charges for VoIP service billed to a customer where those services are provided to a customer whose place of primary use of VoIP service is outside this state.",
    "(c) For purposes of this section:",
    "(1) “Charges for mobile telecommunications services” means any charge for, or associated with, the provision of commercial mobile radio service, as defined in Section 20.3 of Title 47 of the Code of Federal Regulations, as in effect on June 1, 1999, or any charge for, or associated with, a service provided as an adjunct to a commercial mobile radio service, that is billed to the customer by or for the customer’s home service provider, regardless of whether individual transmissions originate or terminate within the licensed service area of the home service provider.",
    "(2) “Customer” means (A) the person or entity that contracts with the home service provider for mobile telecommunications services, or with a VoIP service provider for VoIP service, or (B) if the end user of mobile telecommunications services or VoIP service is not the contracting party, the end user of the mobile telecommunications service or VoIP service. This paragraph applies only for the purpose of determining the place of primary use. The term “customer” does not include (A) a reseller of mobile telecommunications service or VoIP communication service, or (B) a serving carrier under an arrangement to serve the mobile customer outside the home service provider’s licensed service area.",
    "(3) “Home service provider” means the facilities-based carrier or reseller with which the customer contracts for the provision of mobile telecommunications services.",
    "(4) “Licensed service area” means the geographic area in which the home service provider is authorized by law or contract to provide commercial mobile radio service to the customer.",
    "(5) “Mobile telecommunications service” means commercial mobile radio service, as defined in Section 20.3 of Title 47 of the Code of Federal Regulations, as in effect on June 1, 1999.",
    "(6) “Place of primary use” means the street address representative of where the customer’s use of the mobile telecommunications service or VoIP service primarily occurs, that must be:",
    "(A) The residential street address or the primary business street address of the customer.",
    "(B) With respect to mobile telecommunications service, within the licensed service area of the home service provider.",
    "(7) (A) “Reseller” means a provider who purchases telecommunications services or VoIP service from another telecommunications service provider or VoIP service and then resells the services, or uses the services as a component part of, or integrates the purchased services into, a mobile telecommunications service or VoIP service.",
    "(B) “Reseller” does not include a serving carrier with which a home service provider arranges for the services to its customers outside the home service provider’s licensed service area.",
    "(8) “Serving carrier” means a facilities-based carrier providing mobile telecommunications service to a customer outside a home service provider’s or reseller’s licensed area.",
    "(9) “Taxing jurisdiction” means any of the several states, the District of Columbia, or any territory or possession of the United States, any municipality, city, county, township, parish, transportation district, or assessment jurisdiction, or any other political subdivision within the territorial limits of the United States with the authority to impose a tax, charge, or fee.",
    "(10) “VoIP service provider” means that provider of VoIP service with whom the end user customer contracts for the provision of VoIP services for the customer’s own use and not for resale."]
  -- CA:41021@RTC41021.202351120
  | .phoneLines41021 =>
    ["(a) A service supplier shall collect the surcharges from each service user at the time it collects its billings from the service user. The duty to collect the surcharges from a service user shall commence with the beginning of the first regular billing period applicable to that person which starts on or after the operative date of the surcharge imposed by this part. If the stations or lines of more than one service supplier are utilized in furnishing the telephone communication services to the service user, the service supplier that bills the customer shall collect the surcharges from the customer.",
    "(b) Only one payment per month under this part shall be required with respect to the surcharges on an access line."]
  -- CA:41022@RTC41022.202274712
  | .phoneLines41022 =>
    ["(a) The surcharges required to be collected by the service supplier shall each be added to and stated separately in its billings to the service user.",
    "(b) Notwithstanding subdivision (a), a service supplier may elect to combine the 911 and 988 surcharges into a single-line item on the service user billing. If the service supplier elects to combine the surcharges, the combined surcharge shall be labeled as the “911/988 Surcharge” on the service user’s bill. The service supplier shall remit the combined surcharges to the department in separate amounts for each surcharge on forms prescribed by the department."]
  -- CA:41023@RTC41023.202274713
  | .phoneLines41023 =>
    ["The surcharges required to be collected by the service supplier, and any amount unreturned to the service user that is not owed as part of the surcharges but was collected from the service user under the representation by the service supplier that it was owed as part of the surcharges, constitute debts owed by the service supplier to this state.",
    "A service supplier that has collected any amount of surcharges in excess of the amount of surcharges imposed by this part and actually due from a service user, may refund that amount to the service user, even though the surcharge amounts have already been paid over to the department and a corresponding credit or refund has not yet been secured. The service supplier may claim credit for that overpayment refund against the amount of surcharges imposed by this part that is due upon any other return, providing that credit is claimed in a return dated no later than three years from the date of overpayment."]
  -- CA:41046@RTC41046.202274720
  | .phoneLines41046 =>
    ["(a) There are exempt from the surcharges the following access lines and nonaccess line services:",
    "(1) Those lines supplying lifeline service.",
    "(2) Those lines connected to public telephones.",
    "(3) Those lines for which no charges are billed by a service supplier to a service user.",
    "(b) This section shall become operative on January 1, 2020."]
  -- CA:41050@RTC41050.202274721
  | .phoneLines41050 =>
    ["(a) The surcharges imposed by subparagraph (A) of paragraph (1) of subdivision (a) of Section 41020 are imposed to each access line for which a service user has subscribed in any calendar month, whether or not the subscription covered all or part of any month.",
    "(b) If a service user subscribes for service with one service supplier for a portion of a month and then subscribes for service with another service supplier for the remainder of the same month, the service user is liable for the surcharge to each of the access lines for which the service user has subscribed with the service supplier."]
  -- CA:41052@RTC41052.202274722
  | .phoneLines41052 =>
    ["(a) On or before the last day of the second month following each month in which the surcharges were collected, a return for that month shall be filed by a service supplier with the department using electronic media. Returns shall be authenticated in a form or pursuant to methods as may be prescribed by the department.",
    "(b) The service supplier shall include a list of any service users who have refused to pay a cumulative total of three dollars ($3) or more of the surcharges imposed by this part with each return filing."]
  -- CA:41150@RTC41150.202274737
  | .phoneLines41150 =>
    ["(a) The Legislature hereby declares and finds that to enable public agencies to implement “911” emergency phone systems required by the provisions of Chapter 1005 of the 1972 Regular Session (Article 6 (commencing with Section 53100) of Chapter 1 of Part 1 of Division 2 of Title 5 of the Government Code) it is necessary that a surcharge be imposed upon each access line in the state and upon the purchase of prepaid mobile telephony services in this state for access to the 911 emergency communication system. This act will provide funding for basic 911, as defined in Section 41136, and the technology and interfaces needed to deliver 911 voice and data information from the 911 caller to the emergency responder and the subsequent technologies, and interfaces needed to send information, including, but not limited to, alerts and warnings, to potential 911 callers. In addition, this part will provide funding for incremental costs.",
    "(b) The Legislature hereby finds and declares that to enable public agencies to implement the 988 Suicide and Crisis Lifeline required by the provisions of the Miles Hall Lifeline and Suicide Prevention Act (Article 6.3 (commencing with Section 53123.1) of Chapter 1 of Part 1 of Division 2 of Title 5 of the Government Code) it is necessary that a surcharge be imposed upon access lines purchased by every person in the state for access to the 988 Suicide and Crisis Lifeline. This act, as amended by the act adding this subdivision, will provide funding, in part, for 988 centers and mobile crisis team operations and services."]
  -- CA:41152@RTC41152.20081713
  | .phoneLines41152 =>
    ["The Legislature finds and declares all of the following:",
    "(a) Access to emergency telephone service has been a longstanding goal of the state.",
    "(b) The Emergency Telephone Users Surcharge Act remains an important means for making emergency telephone service available to every person in this state.",
    "(c) Every reasonable means should be employed by telephone corporations and every provider of telephone quality communication to ensure that every person using their service is informed of and is afforded the opportunity to use emergency telephone service, regardless of the means by which emergency telephone calls are placed.",
    "(d) The furnishing of emergency telephone service is in the public interest and should be supported fairly and equitably by every telephone corporation and every provider of telephone quality communication in a way that is equitable, nondiscriminatory, and competitively neutral."]
  -- CA:41007.1@RTC41007.1.2019545
  | .phoneLines41007_1 =>
    ["“Access line” shall mean any of the following:",
    "(a) A wireline communications service line.",
    "(b) A wireless communications service line.",
    "(c) A VoIP service line, as defined by Section 41016.5 as added by the act adding this section."]
  -- CA:41007.2@RTC41007.2.202351119
  | .phoneLines41007_2 =>
    ["(a) “Wireline communications service” shall mean a local exchange service provided at a physical location in this state that allows the user to make an outbound communication to the 911 emergency communications system.",
    "(b) For the purposes of the surcharge imposed by Chapter 2 (commencing with Section 41020):",
    "(1) A wireline communications service access line does not include a direct inward dialing number, extension, or other similar feature that routes an inbound call and cannot provide access to the 911 emergency communications system.",
    "(2) The number of surcharges imposed shall not exceed the total number of concurrent outbound calls that can be placed to the emergency communications system at a single point of time.",
    "(c) This definition shall apply only to this part.",
    "(d) Commencing January 1, 2023, a “wireline communications service” shall include a local exchange service provided at a physical location in this state that allows the user to make an outbound communication to the 988 Suicide and Crisis Lifeline, as defined in the Miles Hall Lifeline and Suicide Prevention Act (Article 6.3 (commencing with Section 53123.1) of Chapter 1 of Part 1 of Division 2 of Title 5 of the Government Code)."]
  -- CA:41007.3@RTC41007.3.20227476
  | .phoneLines41007_3 =>
    ["(a) (1) (A) “Wireless communications service line” shall mean a telecommunications service provided to an end user with a place of primary use in this state that allows the end user to make an outbound communication to the 911 emergency communications system.",
    "(B) Commencing January 1, 2023, a “wireless communications service line” shall include a telecommunications service provided to an end user with a place of primary use in this state that allows the user to make an outbound communication to the 988 Suicide and Crisis Lifeline, as defined in the Miles Hall Lifeline and Suicide Prevention Act (Article 6.3 (commencing with Section 53123.1) of Chapter 1 of Part 1 of Division 2 of Title 5 of the Government Code).",
    "(2) A wireless communications service line shall not include prepaid mobile telephony service.",
    "(b) For the purposes of the surcharge imposed by Chapter 2 (commencing with Section 41020), not more than one 911 surcharge and one 988 surcharge may be imposed per wireless communications service line number assigned to an end user of mobile telecommunications service.",
    "(c) The definition of “wireless communication services line” shall apply only to this part."]
  -- CA:41016.5@RTC41016.5.20195413
  | .phoneLines41016_5 =>
    ["(a) “VoIP service” means any service that satisfies the requirements set forth in paragraph (1) and (2).",
    "(1) Does all of the following:",
    "(A) Enables real-time, two-way voice communication that originates from and terminates to the user’s location using Internet Protocol (IP) or any successor protocol.",
    "(B) Requires a broadband connection from the user’s location.",
    "(C) Permits users, generally, to receive calls that originate on the public switched telephone network and to terminate calls to the public switched telephone network.",
    "(2) Does at least one of the following:",
    "(A) Requires Internet Protocol-compatible customer premises equipment (CPE).",
    "(B) When necessary, is converted to or from transmission control protocol (TCP)/IP by the service user’s service supplier before or after being switched by the public switched telephone network.",
    "(C) Is a service that the Federal Communications Commission (FCC) has affirmatively required to provide 911 service.",
    "(b) For the purposes of the surcharge imposed by Chapter 2 (commencing with Section 41020), both of the following shall apply:",
    "(1) A VoIP service line does not include a direct inward dialing number, extension, or other similar feature that routes an inbound call and cannot provide direct access to the 911 emergency communications system.",
    "(2) The number of surcharges imposed shall not exceed the total number of concurrent outbound calls that can be placed to the emergency communications system at a single point of time.",
    "(c) This definition shall only apply to this part.",
    "(d) This section shall become operative on January 1, 2020."]
  -- CA:41019.5@RTC41019.5.2008176
  | .phoneLines41019_5 =>
    ["(a) It is the intent of the Legislature that telephone quality communication utilizing VoIP shall not be regulated by the enactment of Senate Bill 1040 of the 2007–08 Regular Session. The sole purpose of this act is to ensure that all forms of telephonic quality communications that connect to the “911” emergency system contribute to the State Emergency Telephone Number Account and that this act may not be used by a court or administrative body for any purpose other than to interpret and apply this part.",
    "(b) For purposes of this section only, “VoIP” means any service that:",
    "(1) Enables real-time or two-way voice communication that originates or terminates from the user’s location using IP or any successor protocol.",
    "(2) Uses a broadband connection from the user’s location, including any service that permits users, generally, to receive calls that originate on the public switched telephone network and to terminate calls to the public switched telephone network."]
  -- CA:41030@RTC41030.202625212
  | .fund91141030 =>
    ["(a) The Office of Emergency Services shall determine annually, on or before October 1, to be effective on January 1 of the following year, surcharge amounts pursuant to subdivision (b) that it estimates will produce sufficient revenue to fund the current fiscal year’s 911 and 988 costs.",
    "(b) The surcharge amounts shall be determined annually by dividing the costs, including incremental costs, the Office of Emergency Services estimates for the current fiscal year of the following:",
    "(1) The 911 costs approved pursuant to Article 6 (commencing with Section 53100) of Chapter 1 of Part 1 of Division 2 of Title 5 of the Government Code, less the available balance in the State Emergency Telephone Number Account in the General Fund, by its estimate of the number of access lines to which the surcharge will apply per month for the period of January 1 to December 31, inclusive, of the next succeeding calendar year, but in no event shall the surcharge amount in any month be greater than eighty cents ($0.80) per access line per month.",
    "(2) For the 2023 and 2024 calendar years, the 988 surcharge shall be set at eight cents ($0.08) per access line per month.",
    "(3) For determinations that are made applicable to the calendar year beginning on January 1, 2025, and each calendar year thereafter, the 988 surcharge shall be determined by dividing the 988 costs approved pursuant to Article 6.3 (commencing with Section 53123.1) of Chapter 1 of Part 1 of Division 2 of Title 5 of the Government Code, less the available balance in the 988 State Suicide and Behavioral Health Crisis Services Fund, by the Office of Emergency Services’ estimate of the number of access lines to which the surcharge will apply per month for the period of January 1 to December 31, inclusive, of the next succeeding calendar year, but in no event shall the surcharge amount in any month be greater than thirty cents ($0.30) per access line per month.",
    "(c) When determining the 911 surcharge amount pursuant to this section, the Office of Emergency Services shall include the costs it expects to incur to plan, test, implement, and operate Next Generation 911 technology and services, including text to 911 service, and alerts and warnings, consistent with the plan and timeline required by Section 53121 of the Government Code.",
    "(d) (1) Service suppliers shall report the total number of access lines to the Office of Emergency Services, on or before August 1, for the previous period of January 1 to December 31, inclusive.",
    "(2) The total number of access lines required to be reported in paragraph (1) shall include all lines from the categories of wireline communication service line, wireless communication service line, prepaid mobile telephony service line, and VoIP service line. The number of access line figures shall be reported individually for these categories.",
    "(3) Notwithstanding any other law, the Office of Emergency Services, within 45 days of receiving a request from the department, shall provide the department the name and address of each service supplier, each service supplier’s total number of access lines, as provided in paragraph (2) for the prior calendar year, and any other information the department deems necessary to conduct its responsibilities under this part.",
    "(e) The Office of Emergency Services shall perform a validation of the number of access lines using subscription data or other comparable data collected by appropriate federal or state agencies. This subscription data or other comparable data shall be used to validate the access line data required to be reported by service suppliers in subdivision (d).",
    "(f) (1) The Office of Emergency Services shall notify the department of the surcharge amount imposed under this part, determined pursuant to this section on or before October 1 of each year.",
    "(2) The surcharge imposed on the purchase of prepaid mobile telephony services shall be equal to the amount set forth in subdivision (b) for each retail transaction in this state.",
    "(g) (1) At least 30 days prior to determining the surcharge pursuant to subdivision (a), the Office of Emergency Services shall prepare a summary of the calculation of the proposed surcharge amounts and make it available to the public, the Legislature, the California Health and Human Services Agency and relevant departments, including the State Department of Health Care Services, and on its internet website.",
    "(2) For determinations made on or before October 1, 2019, the summary shall contain all of the following:",
    "(A) The prior year revenues to fund 911 costs, including, but not limited to, revenues from prepaid service.",
    "(B) Projected expenses and revenues from all sources, including, but not limited to, prepaid service to fund 911 costs.",
    "(C) The rationale for adjustment to the surcharges determined pursuant to subdivision (b).",
    "(h) For purposes of this section, for the determination made by the Office of Emergency Services on or before October 1, 2019, that is applicable for the calendar year beginning on January 1, 2020, and ending on December 31, 2020, the following definitions shall apply:",
    "(1) “Service supplier” shall mean a person supplying an access line to a service user in this state.",
    "(2) “Service user” means any person that subscribes for the right to utilize an access line in this state who is required to pay a surcharge under the provisions of this part."]
  -- CA:41031@RTC41031.202625213
  | .fund91141031 =>
    ["(a) The Office of Emergency Services shall make its determination of the 911 surcharge amount each year no later than October 1 and shall notify the department of the new amount, which shall be effective with respect to access lines and the purchase of prepaid mobile telephony services on or after January 1 of the next succeeding calendar year.",
    "(b) The Office of Emergency Services, in consultation with the California Health and Human Services Agency and the State Department of Health Care Services, shall make its determination of the 988 surcharge amount each year no later than October 1 and shall notify the department of the new amount, which shall be effective with respect to access lines and the purchase of prepaid mobile telephone services on or after January 1 of the next succeeding calendar year. The Office of Emergency Services shall provide written notice to the California Health and Human Services Agency and the State Department of Health Care Services of the new surcharge amount at least 30 days prior to October 1 each year, or as soon thereafter as is possible."]
  -- CA:41135@RTC41135.202625214
  | .fund91141135 =>
    ["(a) All amounts required to be paid to the state under this part shall be paid to the department in the form of remittances payable to the California Department of Tax and Fee Administration. The department shall transmit the revenues to the State Treasurer to be deposited in the State Treasury to either the credit of the State Emergency Telephone Number Account in the General Fund, or the 988 State Suicide and Behavioral Health Crisis Services Fund, depending on the apportionment of the revenues arising from each surcharge.",
    "(b) The department, in consultation with the State Department of Health Care Services and the Office of Emergency Services, may adopt regulations to implement the apportionment of the revenues from each surcharge.",
    "(c) The department shall submit an annual report to the State Department of Health Care Services and the Office of Emergency Services on revenue generated by the 988 surcharge."]
  -- CA:41136@RTC41136.202625215
  | .fund91141136 =>
    ["(a) From the funds in the State Emergency Telephone Number Account, all amounts of the 911 surcharge collected shall, when appropriated by the Legislature, be spent solely for the following purposes:",
    "(1) To pay refunds authorized by this part.",
    "(2) To pay the department for the cost of the administration of the 911 surcharge under this part.",
    "(3) To pay the Office of Emergency Services for its costs in administration of the “911” emergency telephone number system.",
    "(4) To pay bills submitted to the Office of Emergency Services by service suppliers or communications equipment companies for the installation of, and ongoing expenses for, the following communications services supplied to local agencies in connection with the “911” emergency phone number system:",
    "(A) A basic system, defined as 911 systems, including, but not limited to, Next Generation 911, and the subsequent technologies, and interfaces needed to deliver 911 voice and data information from the 911 caller to the emergency responder and the subsequent technologies, and interfaces needed to send information, including, but not limited to, alerts and warnings, to potential 911 callers.",
    "(B) A basic system with telephone central office identification.",
    "(C) A system employing automatic call routing.",
    "(D) Approved incremental costs.",
    "(5) To pay claims of local agencies for approved incremental costs, not previously compensated for by another governmental agency.",
    "(6) To pay claims of local agencies for incremental costs and amounts, not previously compensated for by another governmental agency, incurred prior to the effective date of this part, for the installation and ongoing expenses for the following communication services supplied in connection with the “911” emergency telephone number system:",
    "(A) A basic system, defined as 911 systems, including, but not limited to, Next Generation 911, and the subsequent technologies, and interfaces needed to deliver 911 voice and data information from the 911 caller to the emergency responder and the subsequent technologies, and interfaces needed to send information, including, but not limited to, alerts and warnings, to potential 911 callers.",
    "(B) A basic system with telephone central office identification.",
    "(C) A system employing automatic call routing.",
    "(D) Approved incremental costs. Incremental costs shall not be allowed unless the costs are concurred in by the Office of Emergency Services.",
    "(b) (1) From the funds in the 988 State Suicide and Behavioral Health Crisis Services Fund, all amounts of the 988 surcharge collected shall be spent for purposes identified in Section 53123.4 of the Government Code. However, before funds are disbursed as provided in Section 53123.4 of the Government Code, funds shall be used for all of the following:",
    "(A) To pay refunds authorized by this part.",
    "(B) To pay the department for the cost of the administration of the 988 surcharge under this part.",
    "(C) To pay other state departments for their costs in administration of the 988 Suicide & Crisis Lifeline.",
    "(2) The remainder of the revenue shall be disbursed to the State Department of Health Care Services and the Office of Emergency Services for the purposes identified in Section 53123.4 of the Government Code."]
  -- CA:41137@RTC41137.2020370262
  | .fund91141137 =>
    ["The Office of Emergency Services shall pay, from funds appropriated from the State Emergency Telephone Number Account by the Legislature, as provided in Section 41138, bills submitted by service suppliers or communications equipment companies for the installation and ongoing costs of the following communication services provided to local agencies by service suppliers in connection with the “911” emergency telephone number system:",
    "(a) A basic system, defined as 911 systems, including, but not limited to, Next Generation 911, and the subsequent technologies, and interfaces needed to deliver 911 voice and data information from the 911 caller to the emergency responder and the subsequent technologies, and interfaces needed to send information, including, but not limited to, alerts and warnings, to potential 911 callers.",
    "(b) A basic system with telephone central office identification.",
    "(c) A system employing automatic call routing.",
    "(d) Approved incremental costs that have been concurred in by the Office of Emergency Services."]
  -- CA:41138@RTC41138.20132885
  | .fund91141138 =>
    ["(a) It is the intent of the Legislature that the reimbursement rates for “911” emergency telephone number equipment shall not exceed specified amounts negotiated with each interested supplier and approved by the Office of Emergency Services. The Office of Emergency Services shall negotiate supplier pricing to ensure cost-effectiveness and the best value for the “911” emergency telephone number system. The Office of Emergency Services shall pay those bills as provided in Section 41137 only under the following conditions:",
    "(1) The Office of Emergency Services shall have received the local agency’s “911” emergency telephone number system plan by July 1 of the prior fiscal year and approved the plan by October 1 of the prior fiscal year.",
    "(2) The Legislature has appropriated in the Budget Bill an amount sufficient to pay those bills.",
    "(3) The Office of Emergency Services has reviewed and approved each line item of a request for funding to ensure the necessity of the proposed equipment or services and the eligibility for reimbursement.",
    "(4) The amounts to be paid do not exceed the pricing submitted by the supplier and approved by the Office of Emergency Services. Extraordinary circumstances may warrant spending in excess of the established rate, but shall be preapproved by the Office of Emergency Services. In determining the reimbursement rate, the Office of Emergency Services shall utilize the approved pricing submitted by the supplier providing the equipment or service.",
    "(b) This section shall not be construed to limit an agency’s ability to select a supplier or procure telecommunications equipment as long as the supplier’s pricing is preapproved by the Office of Emergency Services. Agencies shall be encouraged to procure equipment on a competitive basis. Any amount in excess of the pricing approved by the Office of Emergency Services shall not be reimbursed."]
  -- CA:41140@RTC41140.20195440
  | .fund91141140 =>
    ["The Office of Emergency Services shall reimburse local agencies, from funds appropriated from the Emergency Telephone Number Account by the Legislature, for amounts not previously compensated for by another governmental agency, which have been paid by agencies for approved incremental costs or to service suppliers or communication equipment companies for the following communications services supplied in connection with the “911” emergency telephone number, provided local agency plans had been approved by the Office of Emergency Services:",
    "(a) A basic system, defined as 911 systems, including, but not limited to, Next Generation 911, and the subsequent technologies, and interfaces needed to deliver 911 voice and data information from the 911 caller to the emergency responder and the subsequent technologies, and interfaces needed to send information, including, but not limited to, alerts and warnings, to potential 911 callers.",
    "(b) A basic system with telephone central office identification.",
    "(c) A system employing automatic call routing.",
    "(d) Approved incremental costs."]
  -- CA:41028@RTC41028.202351121
  | .prepaidPhone41028 =>
    ["(a) (1) On and after January 1, 2020, the surcharge amounts imposed by Section 41020 on the purchase of prepaid mobile telephony services in this state shall be collected by a seller from each prepaid consumer at the time of each retail transaction in this state. The surcharges shall be imposed at an amount as determined under Article 2 (commencing with Section 41030) on each retail transaction that occurs in this state.",
    "(2) (A) The amount of the surcharges shall be separately stated on an invoice, receipt, or other similar document that is provided to the prepaid consumer of mobile telephony services by the seller, or otherwise disclosed electronically to the prepaid consumer, at the time of the retail transaction.",
    "(B) Notwithstanding subparagraph (A), a seller may elect to combine the 911 and 988 surcharges into a single-line item. If the seller elects to combine the surcharges, the combined surcharge shall be labeled as the “911/988 Surcharge” on the invoice, receipt, or other similar document that is provided to the prepaid consumer of mobile telephony services by the seller, or otherwise disclosed electronically to the prepaid consumer, at the time of the retail transaction. The seller shall remit the combined surcharges to the department in separate amounts for each surcharge on forms prescribed by the department.",
    "(b) (1) The surcharges that are required to be collected by a seller and any amount unreturned to the prepaid consumer of mobile telephony services that is not owed as part of the surcharges, but was collected from the prepaid consumer under the representation by the seller that it was owed as part of the surcharges, constitutes debts owed by the seller to this state.",
    "(2) A seller that has collected any amount of surcharge in excess of the amount of the surcharges imposed by this part and actually due from a prepaid consumer may refund that amount to the prepaid consumer, even though the surcharge amounts have already been paid over to the department and a corresponding credit or refund has not yet been secured. The seller may claim credit for that overpayment refund against the amount of surcharges imposed by this part that is due upon any other return, providing that credit is claimed in a return dated no later than three years from the date of overpayment.",
    "(c) (1) Every prepaid consumer of prepaid mobile telephony services in this state is liable for the surcharges until they have been paid to this state, except that payment to a seller registered under this part relieves the prepaid consumer from further liability for the surcharges. Any surcharge collected from a prepaid consumer that have not been remitted to the department shall be a debt owed to the state by the person required to collect and remit the surcharges. Nothing in this part shall impose any obligation upon a seller to take any legal action to enforce the collection of the surcharge imposed by this section.",
    "(2) A credit shall be allowed against, but shall not exceed, the surcharge amounts imposed on any prepaid consumer of mobile telephony services by this part to the extent that the prepaid consumer has paid surcharges on the purchase to any other state, political subdivision thereof, or the District of Columbia. The credit shall be apportioned to the charges against which it is allowed in proportion to the amounts of those charges.",
    "(d) A seller is relieved from liability to collect the surcharges imposed by this part that became due and payable, insofar as the base upon which the surcharges are imposed is represented by accounts that have been found to be worthless and charged off for income tax purposes by the seller or, if the seller is not required to file income tax returns, charged off in accordance with generally accepted accounting principles. A seller that has previously paid the surcharges may, under rules and regulations prescribed by the department take as a deduction on its return the amount found worthless and charged off by the seller. If any such accounts are thereafter in whole or in part collected by the seller, the amounts so collected shall be included in the first return filed after such collection and the surcharges shall be paid with the return.",
    "(e) For purposes of this section, a retail transaction occurs in the state under any of the following circumstances:",
    "(1) The prepaid consumer makes the retail transaction in person at a business location in the state (point-of-sale transaction).",
    "(2) If paragraph (1) is not applicable, the prepaid consumer’s address is in the state (known-address transaction). A known-address transaction occurs in the state under any of the following circumstances:",
    "(A) The retail sale involves shipping of an item to be delivered to, or picked up by, the prepaid consumer at a location in the state.",
    "(B) If the prepaid consumer’s address is known by the seller to be in the state, including if the seller’s records maintained in the ordinary course of business indicate that the prepaid consumer’s address is in the state and the records are not made or kept in bad faith.",
    "(C) The prepaid consumer provides an address during consummation of the retail transaction that is in the state, including an address provided with respect to the payment instrument if no other address is available and the address is not given in bad faith.",
    "(3) If an address is not available to the seller to determine whether any of the circumstances in paragraph (2) exist, the transaction will be deemed to be a known-address transaction occurring in this state if the mobile telephone number is associated with a location in this state.",
    "(f) The surcharge amounts imposed under this section shall be remitted by every seller, except a service supplier, as prescribed under Part 1 (commencing with Section 6001), along with a return filed using electronic media. The department shall administer such remittance and returns as prescribed under Part 1 (commencing with Section 6001).",
    "(g) Notwithstanding Article 1.1 (commencing with Section 41060) of Chapter 4, any seller, except a service supplier, required, or that elects, to remit amounts due under Part 1 (commencing with Section 6001) by electronic funds transfer pursuant to Article 1.2 (commencing with Section 6479.3) of Chapter 5 of Part 1 shall remit the surcharge upon prepaid mobile telephony service amounts due under this section by electronic funds transfer.",
    "(h) The purchase in a retail transaction in this state of prepaid mobile telephony services, either alone or in combination with mobile data or other services, by a prepaid consumer is exempt from the surcharges if all of the following apply:",
    "(1) The prepaid consumer is certified as eligible for the state lifeline program or federal lifeline program.",
    "(2) The seller is authorized to provide lifeline service under the state lifeline program or federal lifeline program."]
  -- CA:42100@RTC42100.20201791
  | .prepaidPhone42100 =>
    ["(a) This part shall be known and may be cited as the Local Prepaid Mobile Telephony Services Collection Act.",
    "(b) The Legislature finds and declares all of the following:",
    "(1) Maintaining effective and efficient communications services, 911 emergency systems, communications-related public policy programs to promote universal service, and various local programs across the state benefit all persons with access to the telecommunications system.",
    "(2) Providers of end-use communications services, including providers of mobile voice telecommunications services, which the Federal Communications Commission terms mobile telephony service, are required to collect and remit utility users taxes and local 911 or access charges (local charges) imposed by over 150 cities and counties in California on end-users of such mobile telephony services, as required by existing state or local law.",
    "(3) Local charges on telecommunication services represent an important source of tax revenue for many cities and counties and are used to pay for such essential governmental services as public safety, streets, parks, libraries, senior centers, and many more.",
    "(4) Prepaid mobile telephony services are an important and growing segment of the communications industry. Prepaid mobile telephony services, unlike postpaid mobile telephony services, are frequently sold by a third-party seller that is not the provider of mobile telephony services, and collecting local charges from prepaid consumers of mobile telephony services at the time of the retail transaction is necessary and the most efficient and competitively neutral means for the collection of those local charges.",
    "(5) The collection of prepaid mobile telephony services by third-party sellers and the remittance of those local charges to the department involves administrative costs and responsibilities that are unique to prepaid mobile telephony services, and therefore justify unique reimbursement and tax rate simplification measures, which are fair and reasonable.",
    "(c) It is a matter of statewide concern that the local charges for local prepaid mobile telephony services be collected in a uniform manner in order for the collection to be fair and uniform on a statewide basis.",
    "(d) It is the intention of the Legislature that this part shall preempt the provisions pertaining to the tax or charge rate, base, and method of collection contained in all local ordinances, rules, or regulations concerning the imposition of a local charge upon the consumption of prepaid mobile telephony services to the extent those provisions are inconsistent with the provisions of this part. It is not the intent of the Legislature to otherwise preempt, limit, or affect the general authority of local jurisdictions to impose a utility user tax, local 911 charge, or any other local charges."]
  -- CA:42101@RTC42101.20201792
  | .prepaidPhone42101 =>
    ["For purposes of this part, all of the following definitions shall apply:",
    "(a) “Department” means the California Department of Tax and Fee Administration.",
    "(b) (1) “Direct seller” means a prepaid MTS provider or services supplier, as defined in subdivision (l), that makes a sale of prepaid mobile telephony services directly to a prepaid consumer for any purpose other than resale in the regular course of business. A direct seller includes, but is not limited to, any of the following:",
    "(A) A telephone corporation, as defined in Section 234 of the Public Utilities Code.",
    "(B) An interconnected Voice over Internet Protocol (VoIP) service, as defined in Section 285 of the Public Utilities Code.",
    "(C) A retailer, as defined in Section 6203, that is a member of the same commonly controlled group, as defined in Section 25105, or that is a member of the same combined reporting group, as defined in Section 25106.5(b)(3) of Title 18 of the California Code of Regulations or any successor regulation, as an entity defined in subparagraphs (A) or (B).",
    "(2) For purposes of this subdivision, “sale” means any transfer of title, possession, exchange, or barter, conditional or otherwise.",
    "(c) “In this state” means within the exterior limits of the State of California and includes all territory within those limits owned by or ceded to the United States of America.",
    "(d) “Local charge” means the utility user taxes as described in Section 42102, and charges for access to communication services or to local “911” emergency telephone systems, as described in Section 42102.5.",
    "(e) “Local jurisdiction” or “local agency” means a city, county, or city and county, which includes a charter city, county, or city and county.",
    "(f) “Mobile data service” has the same meaning as defined in Section 224.4 of the Public Utilities Code.",
    "(g) “Mobile telephony service” or “MTS” has the same meaning as defined in Section 224.4 of the Public Utilities Code.",
    "(h) “Ordinance” refers to an ordinance of a local jurisdiction or local agency imposing a local charge, including any local enactment relating to the filing of a refund or a claim arising under the ordinance.",
    "(i) “Person” includes any individual, firm, partnership, joint venture, limited liability company, association, social club, fraternal organization, corporation, estate, trust, business trust, receiver, assignee for the benefit of creditors, trustee, trustee in bankruptcy, or syndicate, the United States, this state, any city, county, city and county, municipality, district, or other political subdivision of the state, or any other group or combination acting as a unit.",
    "(j) “Prepaid consumer” means a person who purchases prepaid mobile telephony services in a retail transaction.",
    "(k) “Prepaid mobile telephony services” means the right to use a mobile device for mobile telecommunications services or information services, including the download of digital products delivered electronically, content, and ancillary services, or both telecommunications services and information services, that must be purchased in advance of usage in predetermined units or dollars. For these purposes, “telecommunications service” and “information service” have the same meanings as defined in Section 153 of Title 47 of the United States Code.",
    "(l) “Prepaid MTS provider” means a telephone corporation, as defined in Section 234 of the Public Utilities Code, that provides prepaid mobile telephony services.",
    "(m) “Retail transaction” means the purchase of prepaid mobile telephony services, either alone or in combination with mobile data or other services, from a seller for any purpose other than resale in the regular course of business. For these purposes, a “purchase” means any transfer of title or possession, exchange, or barter, conditional or otherwise.",
    "(n) “Seller” means a person that sells prepaid mobile telephony service to a person in a retail transaction."]
  -- CA:41007.5@RTC41007.5.2019549
  | .prepaidPhone41007_5 =>
    ["For purposes of this part, all of the following definitions shall apply:",
    "(a) “Prepaid consumer” means a person who purchases prepaid mobile telephony services in a retail transaction.",
    "(b) “Prepaid mobile telephony services” means the right to utilize a mobile device for mobile telecommunications services or information services, including the download of digital products delivered electronically, content, and ancillary services, or both telecommunications services and information services, that must be purchased in advance of usage in predetermined units or dollars. For these purposes, “telecommunications service” and “information service” have the same meanings as defined in Section 153 of Title 47 of the United States Code.",
    "(c) “Retail transaction” means the purchase of prepaid mobile telephony services, either alone or in combination with mobile data or other services, from a seller for any purpose other than resale in the regular course of business.",
    "(d) “Seller” means a person that sells prepaid mobile telephony service to a person in a retail transaction."]
  -- CA:41053.1@RTC41053.1.202143270
  | .prepaidPhone41053_1 =>
    ["(a) Notwithstanding Sections 41053 and 41055, the surcharge imposed pursuant to Section 41028 and collected by a seller, except a service supplier, is due and payable to the department quarterly on or before the last day of the month following each calendar quarter.",
    "(b) On or before the last day of the month following each calendar quarter, a return for the preceding calendar quarter shall be filed using electronic media with the department. Returns shall be authenticated in a form or pursuant to methods as may be prescribed by the department."]
  -- CA:42101.7@RTC42101.7.20201795
  | .prepaidPhone42101_7 =>
    ["(a) Commencing January 1, 2017, a seller, other than a direct seller, with de minimis sales of prepaid mobile telephony services of less than fifteen thousand dollars ($15,000) during the previous calendar year is not required to collect local charges pursuant to Section 42101.5. The Department of Finance shall annually review and adjust that de minimis sales threshold as necessary to minimize program administration costs and maintain revenues to support program administration and enforcement activities. Any adjustment of the de minimis sales threshold shall become operative on January 1 of the following calendar year. Nothing in this section prevents a seller from collecting and remitting the surcharge on a voluntary basis even if the seller meets the de minimis sales threshold.",
    "(b) For purposes of this section, the de minimis sales threshold shall be based on the aggregate of all sales of prepaid mobile telephone services subject to the local charges at all retail locations operated by the seller and not the individual sales at each retail location operated by the seller."]
  -- CA:42101.8@RTC42101.8.20201796
  | .prepaidPhone42101_8 =>
    ["(a) For purposes of this part, a retail transaction occurs in the state under any of the following circumstances:",
    "(1) The prepaid consumer makes the retail transaction in person at a business location in the state (point-of-sale transaction).",
    "(2) If paragraph (1) is not applicable, the prepaid consumer’s address is in the state (known-address transaction). A known-address transaction occurs in the state under any of the following circumstances:",
    "(A) The retail sale involves shipping of an item to be delivered to, or picked up by, the prepaid consumer at a location in the state.",
    "(B) If the prepaid consumer’s address is known by the seller to be in the state, including if the seller’s records maintained in the ordinary course of business indicate that the prepaid consumer’s address is in the state and the records are not made or kept in bad faith.",
    "(C) The prepaid consumer provides an address during consummation of the retail transaction that is in the state, including an address provided with respect to the payment instrument if no other address is available and the address is not given in bad faith.",
    "(3) If an address is not available to the seller to determine whether any of the circumstances in paragraph (2) exist, the transaction will be deemed to be a known-address transaction occurring in this state if the mobile telephone number is associated with a location in this state.",
    "(b) (1) A retail transaction shall occur at only one location for purposes of determining local charges. If the retail transaction is a point-of-sale transaction, the consumption of, use of, or access to, the prepaid mobile telephony service shall be presumed to be at that location.",
    "(2) If the retail transaction is a known-address transaction, the location shall be as determined in descending order beginning with subparagraph (A) of paragraph (2) of subdivision (a); if subparagraph (A) of that paragraph is inapplicable, then pursuant to subparagraph (B) of that paragraph; if both subparagraphs (A) and (B) of that paragraph are inapplicable, then subparagraph (C) of that paragraph; and if subparagraphs (A), (B), and (C) of that paragraph are inapplicable, then paragraph (3) of subdivision (a). In a known-address transaction, the consumption of, use of, or access to the prepaid mobile telephony service shall be presumed to be at the known address.",
    "(c) (1) A seller that relies in good faith on information provided by the department to match the location of a point-of-sale transaction to the applicable local charges, that collects that amount from the prepaid consumer, and that remits the amount to the department in compliance with this part, shall not be liable for any additional local charges and shall not be required to refund any amounts collected and paid to the department to the prepaid consumer.",
    "(2) For a known-address transaction, the seller may collect the local charges that correspond to the five-digit postal ZIP Code of the prepaid consumer’s address. A seller that, with due diligence and in good faith, relies on credible information to match the five-digit postal ZIP Code of the prepaid consumer’s address to the applicable local charges amount, that collects that amount from the prepaid consumer, and that remits the amount to the department in compliance with this part, shall not be liable for any additional local charges and shall not be required to refund any amounts collected and paid to the department to the prepaid consumer, even if the five-digit postal ZIP Code of the prepaid consumer’s address that the seller uses corresponds to more than one local charge."]
  -- CA:42101.9@RTC42101.9.20201797
  | .prepaidPhone42101_9 =>
    ["(a) Except as provided in subdivisions (b) and (c), if prepaid mobile telephony services are sold in combination with mobile data services or any other services or products that are not subject to the local charges for a single price, then the local charges shall apply to the entire price unless the seller can identify the mobile data services and other services or products from its books and records kept in the ordinary course of business.",
    "(b) If prepaid mobile telephony services are sold with a mobile telephone service communication device, commonly termed a cellular telephone, for a single, nonitemized price, then the local charges shall apply to the entire nonitemized price, except if the purchase price for the cellular telephone component of the bundled charge is disclosed to the prepaid consumer on a receipt, invoice, or other written or electronic documentation provided to the prepaid consumer, the local charges may be calculated excluding the separately stated price of the cellular telephone.",
    "(c) If a minimal amount of prepaid mobile telephony service is sold for a single, nonitemized price with a mobile telephony service communications device, the seller shall not apply the local charges to the transaction. For these purposes, a service allotment denominated as 10 minutes or less, or five dollars ($5) or less, is a minimal amount."]
  -- CA:42103.1@RTC42103.1.20201799
  | .prepaidPhone42103_1 =>
    ["The department shall establish remittance schedules and methods for payment of the local charges that use existing methods established under the Sales and Use Tax Law (Part 1 (commencing with Section 6001)), including all of the following:",
    "(a) The local charges, minus the amount retained by the seller pursuant to subdivision (c) of Section 42101.6, are due and payable to the department quarterly on or before the last day of the month following each calendar quarter.",
    "(b) On or before the last day of the month following each calendar quarter, a return for the preceding calendar quarter shall be filed using electronic media with the department.",
    "(c) Returns shall be authenticated in a form or pursuant to methods as may be prescribed by the department.",
    "(d) This section applies only to those remittances of the local charges that are required to be remitted to the department pursuant to this part."]
  -- CA:42102@RTC42102.20148859
  | .districtPhone42102 =>
    ["(a) Notwithstanding any other law, on and after January 1, 2016, the authority of a city, county, or city and county, which includes a charter city, county, or city and county, to impose a utility user tax on the consumption of prepaid mobile telephony service in the city, county, or city and county at the rate as specified in an ordinance authorized pursuant to Section 7284.2 or any other law is suspended, and the utility user tax rate to be applied instead during the period under any ordinance as so adopted is the applicable of the following:",
    "(1) In the case of a city, county, or city and county that has adopted an ordinance to impose a utility user tax on the consumption of prepaid communication services in the city, county, or city and county at the rate of less than 1.5 percent, the rate shall be 0 percent.",
    "(2) In the case of a city, county, or city and county that has adopted an ordinance to impose a utility user tax on the consumption of prepaid communication services in the city, county, or city and county at the rate of 1.5 percent or more but less than 2.5 percent, the rate shall be 1.5 percent.",
    "(3) In the case of a city, county, or city and county that has adopted an ordinance to impose a utility user tax on the consumption of prepaid communication services in the city, county, or city and county at the rate of 2.5 percent or more but less than 3.5 percent, the rate shall be 2.5 percent.",
    "(4) In the case of a city, county, or city and county that has adopted an ordinance to impose a utility user tax on the consumption of prepaid communication services in the city, county, or city and county at the rate of 3.5 percent or more but less than 4.5 percent, the rate shall be 3.5 percent.",
    "(5) In the case of a city, county, or city and county that has adopted an ordinance to impose a utility user tax on the consumption of prepaid communication services in the city, county, or city and county at the rate of 4.5 percent or more but less than 5.5 percent, the rate shall be 4.5 percent.",
    "(6) In the case of a city, county, or city and county that has adopted an ordinance to impose a utility user tax on the consumption of prepaid communication services in the city, county, or city and county at the rate of 5.5 percent or more but less than 6.5 percent, the rate shall be 5.5 percent.",
    "(7) In the case of a city, county, or city and county that has adopted an ordinance to impose a utility user tax on the consumption of prepaid communication services in the city, county, or city and county at the rate of 6.5 percent or more but less than 7.5 percent, the rate shall be 6.5 percent.",
    "(8) In the case of a city, county, or city and county that has adopted an ordinance to impose a utility user tax on the consumption of prepaid communication services in the city, county, or city and county at the rate of 7.5 percent or more but less than 9 percent, the rate shall be 7.5 percent.",
    "(9) In the case of a city, county, or city and county that has adopted an ordinance to impose a utility user tax on the consumption of prepaid communication services in the city, county, or city and county at the rate of 9 percent or more, the rate shall be 9 percent.",
    "(b) Subdivision (a) is a self-executing provision that operates without regard to any decision or act on the part of any city, county, or city and county. A change in a utility user tax rate resulting from either the suspension of, or the termination of the suspension of, a utility user rate adopted by a city, county, or city and county set forth in subdivision (a) is not subject to voter approval under either statute or Article XIII C of the California Constitution.",
    "(c) Notwithstanding subdivision (a), a city, county, or city and county may levy, increase, or extend a utility user tax at any rate on the consumption of communication services, including a utility user tax on the consumption of prepaid mobile telephony service, except that during the period on and after January 1, 2016, any utility user tax rate on prepaid mobile telephony service under any ordinance as so adopted shall be the applicable rate specified in subdivision (a).",
    "(d) On and after January 1, 2016, this part shall be all of the following:",
    "(1) The exclusive method for both of the following:",
    "(A) Collecting the local utility user taxes, local 911 charges, and any other local charges imposed on consumers using prepaid mobile telephony services.",
    "(B) Defining the scope of the tax or charge with respect to prepaid mobile telephony services.",
    "(2) For the taxation of prepaid mobile telephony services only, the complete substitute for the utility user tax rate set out in the local ordinance with the applicable tiered rate as established by the Legislature.",
    "(3) This part shall not preempt, limit, or affect the general authority of local jurisdictions to impose a utility user tax, local 911 charge, or any other local charges."]
  -- CA:42103@RTC42103.20201798
  | .districtPhone42103 =>
    ["(a) (1) The department shall perform all functions incident to the collection of the local charges of a local jurisdiction or local agency and shall collect and administer the local charges pursuant to the Fee Collection Procedures Law (Part 30 (commencing with Section 55001)) in the manner prescribed by this part, subject to the limitations set forth in Section 42105. For purposes of this part, the references in the Fee Collection Procedures Law to “fee” shall include the local charges imposed by this part, and references to “feepayer” shall include a person required to pay the local charges imposed by this part, which includes the sellers, who shall be required to register with the department.",
    "(2) Notwithstanding Article 1.1 (commencing with Section 55050) of Chapter 3 of Part 30, any person required, or that elects, to remit amounts due under Part 1 (commencing with Section 6001) by electronic funds transfer pursuant to Article 1.2 (commencing with Section 6479.3) of Chapter 5 of Part 1 shall remit the local charges due under this section by electronic funds transfer.",
    "(b) All local charges collected by the department shall be deposited in the Local Charges for Prepaid Mobile Telephony Services Fund, which is hereby created in the State Treasury, and shall be held in trust for the local taxing jurisdiction, and shall not be used for any other purpose. Local charges shall consist of all taxes, charges, interest, penalties, and other amounts collected and paid to the department, less payments for refunds and reimbursement to the department for expenses incurred in the administration and collection of the local charges. The department shall transmit the funds to the local jurisdictions periodically as promptly as feasible. The transmittals required under this section shall be made at least once in each calendar quarter. The department shall furnish a quarterly statement indicating the amounts paid and withheld for expenses of the department incurred for the administration and collection of local charges.",
    "(c) (1) The department shall prescribe and adopt rules and regulations as may be necessary or desirable for the administration and collection of local charges and the distribution of the local charges collected.",
    "(2) The department may prescribe, adopt, and enforce any emergency regulations as necessary to implement this part. Any emergency regulation prescribed, adopted, or enforced pursuant to this section shall be adopted in accordance with Chapter 3.5 (commencing with Section 11340) of Part 1 of Division 3 of Title 2 of the Government Code, and, for purposes of that chapter, including Section 11349.6 of the Government Code, the adoption of the regulation is an emergency and shall be considered by the Office of Administrative Law as necessary for the immediate preservation of the public peace, health and safety, and general welfare.",
    "(d) The department shall establish procedures to be used by a seller, including a direct seller, to document that a sale is not a retail transaction.",
    "(e) The department’s audit duties under this part shall be limited to verification that the seller complied with this part.",
    "(f) Subject to the confidentiality requirements of Sections 7284.6, 7284.7, and 19542, the department shall make available to a requesting local jurisdiction or local agency any information that is reasonably available to the department regarding the proper collection and remittance of a local charge of the local jurisdiction or local agency by a seller, including a direct seller.",
    "(g) The department may contract with a third party for purposes of this part, solely in connection with the following department duties:",
    "(1) To allocate and transmit collected local charges in the Local Charges for Prepaid Mobile Telephony Services Fund pursuant to subdivision (b) to the appropriate local jurisdictions.",
    "(2) To audit proper collection and remittance of the local charge pursuant to this part.",
    "(3) To respond to requests from sellers, consumers, boards, and others regarding issues pertaining to local charges that are within the scope of the department’s duties.",
    "(h) For purposes of this part, any third-party contract under subdivision (g) shall be subject to the following limitations:",
    "(1) Any third party shall, to the same extent as the department, be subject to subdivision (b) of Section 55381, relating to unlawful disclosures.",
    "(2) A third-party contract shall not provide, in whole or in part, in any manner a contingent fee arrangement as payment for services rendered. For purposes of this section, “contingent fee” includes, but is not limited to, a fee that is based on a percentage of the tax liability reported on a return, a fee that is based on a percentage of the taxes owed, or a fee that depends on the specific tax result attained.",
    "(i) Except for those procedures established pursuant to subdivision (d) and the sharing of information pursuant to subdivision (f), this section does not apply to direct sellers."]
  -- CA:42104@RTC42104.20152556
  | .districtPhone42104 =>
    ["(a) To provide adequate cashflow for expenses incurred by the board in the administration and collection of the local charges, the Director of Finance may approve a short-term loan in the 2015–16 fiscal year from the General Fund to the Local Charges for Prepaid Mobile Telephony Services Fund.",
    "(b) For the purposes of this section, a short-term loan is a transfer that is made subject to the following conditions:",
    "(1) Any amount loaned is to be repaid in full during the same fiscal year in which the loan was made, except that the repayment may be delayed until a date not more than six months after the date of enactment of the annual Budget Act for the subsequent fiscal year.",
    "(2) Loans shall be repaid whenever the funds are needed to meet cash expenditure needs in the loaning fund or account."]
  -- CA:42105@RTC42105.202017911
  | .districtPhone42105 =>
    ["(a) The local jurisdiction or local agency that has adopted an ordinance to impose a local charge that applies to prepaid mobile telephony service shall be solely responsible for:",
    "(1) Defending any claim regarding the validity of the ordinance in its application to prepaid mobile telephony service.",
    "(2) Interpreting any provision of the ordinance, except to the extent specifically superseded by this statute.",
    "(3) Responding to any claim for refund by a consumer arising under subdivision (b), (c), or (d). The claim shall be processed in accordance with the provisions of the local enactment that allows the claim to be filed.",
    "(4) Certifying that the local jurisdiction’s or local agency’s ordinance applies the local charge to prepaid mobile telephony services and agreeing to indemnify and hold harmless the department, its officers, agents, and employees for any and all liability for damages that may result from collection of the local charge.",
    "(5) Reallocation of local charges as a result of correcting errors relating to the location of the point of sale of a seller or the known address of a consumer, for up to two past quarters from the date of knowledge.",
    "(6) Enforcement, including audits, of the collection and remittance of local charges by direct sellers pursuant to the local jurisdiction’s or local agency’s ordinance.",
    "(b) A consumer may rebut the presumed location of the retail transaction to the city or county clerk of the local jurisdiction, as provided in subdivision (b) of Section 42101.8 by filing a claim and declaration under penalty of perjury on a form established by the city or county clerk of the local jurisdiction or local agency indicating the actual location of the retail sale. The claim shall be processed in accordance with the provisions of the local enactment that allows the claim to be filed.",
    "(c) A consumer that is exempt from the local charge under the local enactment may file a claim for a refund from the local jurisdiction or local agency in accordance with the refund provisions of the local enactment that allows the claim to be filed.",
    "(d) In connection with any actions or claims relating to or arising from the invalidity of a local tax ordinance, in whole or in part, the seller shall not be liable to any consumer as a consequence of collecting the tax. In the event a local jurisdiction or local agency is ordered to refund the tax, it shall be the sole responsibility of the local jurisdiction or local agency to refund the tax. In any action seeking to enjoin collection of a local charge by a seller, in any action seeking declaratory relief concerning a local charge, in any action seeking a refund of a local charge, or in any action seeking to otherwise invalidate a local charge, the sole necessary party defendant in the action shall be the local jurisdiction or local agency on whose behalf the local charge is collected, and the seller collecting the local charge shall not be named as a party in the action. There shall be no recovery from the state for the imposition of any unconstitutional or otherwise invalid local charge that is collected pursuant to this part."]
  -- CA:42101.5@RTC42101.5.20201793
  | .districtPhone42101_5 =>
    ["(a) (1) On and after January 1, 2016, a local charge imposed by a local agency on prepaid mobile telephony services shall be collected from the prepaid consumer by a seller at the time of sale, pursuant to this part, if the local agency entered into a contract with the department for the department to perform the functions set forth in Section 42103. In the contract, the local agency shall: (A) certify to the department that its ordinance applies its local charge to prepaid mobile telephony services and that the local agency agrees to indemnify, and hold and save harmless, the department, its officers, agents, and employees for any and all liability for damages that may result from collection pursuant to the contract; and (B) certify to the department the amount of the local 911 charge, as set out in Section 42102.5, or the applicable tiered rate for a utility user tax, as set out in Section 42102.",
    "(2) A seller that is not a direct seller shall be permitted to deduct and retain an amount equal to 2 percent of the amounts that are collected by the seller from prepaid consumers for local charges.",
    "(b) In the event that a local agency adopts a new local charge that is imposed on prepaid mobile telephony services after September 1, 2015, the local agency shall enter into a contract with the department to perform the functions set forth in Section 42103, on or before December 1, with collection of the local charge to commence April 1 of the next calendar year. In the contract, the local agency shall certify to the department: (1) that its ordinance applies its local charge to prepaid mobile telephony services and that the local agency agrees to indemnify, and hold and save harmless, the department, its officers, agents, and employees for any and all liability for damages that may result from collection pursuant to the contract; and (2) the amount of the local 911 charge, as set out in Section 42102.5, or the applicable tiered rate for a utility user tax, as set out in Section 42102.",
    "(c) In the event that a local agency increases its local charge after September 1, 2015, the local agency shall provide the department with written notice of the increased local charge on or before December 1, with collection of the local charge to commence April 1 of the next calendar year.",
    "(d) In the event that a local agency reduces or eliminates a local charge on prepaid mobile telephony services, the local agency shall provide the department with written notice as required for the department to meet its obligations pursuant to subdivision (a) of Section 42101.6.",
    "(e) Notwithstanding subdivision (a), through and including December 31, 2015, a prepaid MTS provider may elect to remit the local charge to the appropriate local taxing jurisdiction based on the applicable tax rate of Section 42102, Section 42102.5, or both, and those remittances shall be deemed to be in full compliance with the local ordinance imposing a local charge on prepaid mobile telephony service."]
  -- CA:42101.6@RTC42101.6.20201794
  | .districtPhone42101_6 =>
    ["(a) (1) The department shall post, for each local jurisdiction, the rate or rates of the local charges, as calculated pursuant to Sections 42102 and 42102.5, that each local jurisdiction has adopted, not later than December 1 of each year, on its internet website. The posted combined rate shall be the rate that applies to all retail transactions during the calendar year beginning April 1 following the posting.",
    "(2) The department shall also separately post on its internet website the individual rates for each of the individual local charges reported pursuant to Section 42101.5.",
    "(3) Notwithstanding paragraph (1), if a local agency notifies the department pursuant to subdivision (d) of Section 42101.5 that the posted rate is inaccurate or it no longer imposes a local charge or local charges or that the rate of its local charge or local charges has decreased, the department shall promptly post a recalculated rate that is applicable to the jurisdiction of that local agency. The change shall become operative on the first day of the calendar quarter commencing more than 60 days from the date the local agency notifies the department of the inaccuracy or that it no longer imposes a local charge or that the rate of its local charge has decreased. Nothing in this section modifies the notice obligations of Section 799 of the Public Utilities Code. However, beginning January 1, 2016, the notification and implementation requirements of paragraphs (5) and (6) of subdivision (a) of Section 799 of the Public Utilities Code shall not apply to prepaid mobile telephony services.",
    "(4) A seller collecting the local charges pursuant to this part may rely upon the accuracy of the information posted on the department’s internet website in collecting and remitting all amounts of local charges.",
    "(b) Except for amounts retained pursuant to subdivision (c), and except as provided in subdivision (d) for a seller that is a direct seller, all amounts of local charges collected by sellers shall be remitted to the department pursuant to Sections 42103, 42103.1, and 42103.2.",
    "(c) A seller that is not a direct seller shall be permitted to deduct and retain an amount equal to 2 percent of the amounts that are collected by the seller from prepaid consumers for local charges.",
    "(d) A direct seller shall remit the local charges to the local jurisdiction or local agency imposing the local charge. Remittance of the local charges shall be separately identified from any other local taxes or other charges that are remitted to the local jurisdiction or local agency imposing the local tax or other charge. The amounts remitted to the local jurisdiction or local agency imposing the local charge pursuant to this paragraph shall be deposited into the respective local jurisdiction or local agency account.",
    "(e) A direct seller shall use the amounts posted by the department pursuant to subdivision (a) when determining what amounts to remit to each local jurisdiction or local agency.",
    "(f) The amount of the local charges shall be separately stated on an invoice, receipt, or other similar document that is provided to the prepaid consumer of mobile telephony services by the seller, or otherwise disclosed electronically to the prepaid consumer, at the time of the retail transaction.",
    "(g) The local charge that is required to be collected by a seller and any amount not returned to the prepaid consumer of mobile telephony services that is not owed as part of the local charge, but was collected from the prepaid consumer under the representation by the seller that it was owed as part of the local charge, constitute debts owed by the seller jointly to this state, for purposes of collection on behalf of, and payment to, the local jurisdiction and to the local jurisdiction imposing that local charge.",
    "(h) A seller that has collected any amount of local charges in excess of the amount imposed by this part and actually due from a prepaid consumer may refund that amount to the prepaid consumer, even though the amount has already been paid over to the department and no corresponding credit or refund has yet been secured. Any seller making a refund of any charge to a prepaid consumer may repay therewith the amount of the charges paid.",
    "(i) (1) Every prepaid consumer of mobile telephony services in this state is liable for any local charges until they have been paid to this state, except that payment to a seller registered under this part relieves the prepaid consumer from further liability for the local charges. Any local charge collected from a prepaid consumer that has not been remitted to the department shall be a debt owed jointly to the state, for purposes of collection on behalf of, and payment to, the local jurisdiction and to the local jurisdiction imposing the local charge by the person required to collect and remit the local charge. Nothing in this part shall impose any obligation upon a seller to take any legal action to enforce the collection of the local charge imposed by this section.",
    "(2) A credit shall be allowed against, but shall not exceed, the local charges imposed on any prepaid consumer of mobile telephony services by this part to the extent that the prepaid consumer has paid local charges on the purchase to any other state, political subdivision thereof, or the District of Columbia. The credit shall be apportioned to the charges against which it is allowed in proportion to the amounts of those charges.",
    "(j) (1) A seller is relieved from liability to collect the local charges imposed by this part that became due and payable, insofar as the base upon which the charges are imposed is represented by accounts that have been found to be worthless and charged off for income tax purposes by the seller or, if the seller is not required to file income tax returns, charged off in accordance with generally accepted accounting principles. A seller that has previously paid the charges may, under rules and regulations prescribed by the department, take as a deduction on its return the amount found worthless and charged off by the seller. If any of those accounts are thereafter, in whole or in part, collected by the seller, the amount so collected shall be included in the first return filed after its collection and the charges shall be paid with the return.",
    "(2) The department may, by regulation, adopt other rules with respect to uncollected or worthless accounts it deems necessary to the fair and efficient administration of this part."]
  -- CA:42102.5@RTC42102.5.20148859
  | .districtPhone42102_5 =>
    ["(a) Notwithstanding any other law, on and after January 1, 2016, the authority of a city, county, or city and county, which includes a charter city, county, or city and county, to impose a charge, that applies to prepaid mobile telephony service, for access to communication services or access to local “911” emergency telephone systems in the city, county, or city and county at the rate as specified in an ordinance is suspended, and the rate to be applied instead during that period under any ordinance as so adopted is the applicable of the following:",
    "(1) In the case of a city, county, or city and county that has adopted an ordinance to impose a charge that applies to prepaid mobile telephony service for access to communication services or access to local “911” emergency telephone systems in the city, county, or city and county at the rate of less than one dollar ($1) per month per access line, including any adjustments for inflation, the rate shall be 0 percent.",
    "(2) In the case of a city, county, or city and county that has adopted an ordinance to impose a charge that applies to prepaid mobile telephony service for access to communication services or access to local “911” emergency telephone systems in the city, county, or city and county at a specified percentage or at the rate of one dollar ($1) per month per access line, including any adjustments for inflation, or more, the rate shall be the specified percentage or the rate obtained by dividing the dollar amount by 50, rounded to the nearest one-tenth of 1 percent.",
    "(b) Subdivision (a) is a self-executing provision that operates without regard to any decision or act on the part of any city, county, or city and county. A change in an access charge rate resulting from either the suspension of, or the termination of the suspension of, a charge adopted by a city, county, or city and county set forth in subdivision (a) is not subject to voter approval under either statute or Article XIII C of the California Constitution.",
    "(c) Notwithstanding subdivision (a), a city, county, or city and county may levy, increase, or extend a charge at any rate, that applies to prepaid mobile telephony services, for access to communication services or access to local “911” emergency telephone systems in the city, county, or city and county, except that during the period on and after January 1, 2016, any charge on prepaid mobile telephony service under any ordinance as so adopted shall be the applicable rate specified in subdivision (a)."]
end TaxLaw.BusinessCreditsRetailTaxComplianceLaw
