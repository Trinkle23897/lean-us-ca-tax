import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.SectionDecisionsEnactConformLaw
open Lean

inductive Code where
  | readCA_17001
  | readCA_17003
  | readCA_17004
  | readCA_17006
  | readCA_17012
  | readCA_17020_11
  | readCA_17020_1
  | readCA_17020_2
  | readCA_17020_3
  | readCA_17020_4
  | readCA_17020_9
  | readCA_17020
  | readCA_17021
  | readCA_17022
  | readCA_17023
  | readCA_17024
  | readCA_17029
  | readCA_17032
  | readCA_17035
  | readCA_17036
  | readCA_17039_1
  | readCA_23001
  | readCA_23002
  | readCA_23004
  | readCA_23033
  | readCA_23035
  | readCA_23036_1
  | readCA_23037
  | readCA_23039
  | readCA_23040
  | readCA_23043_5
  | readCA_23044
  | readCA_23045_1
  | readCA_23045_2
  | readCA_23045_3
  | readCA_23045_4
  | readCA_23045_5
  | readCA_23048
  | readCA_23050
  | readCA_23051
  | readCA_23053
  | readCA_23056
  | readCA_23059
  | readCA_20800
  | readCA_20805
  | readCA_20806
  | readCA_1641
  | readCA_1716
  | readCA_1753
  | readCA_1756
  | readCA_2050
  | readCA_2052
  | readCA_2053
  | readCA_2055
  | readCA_401_13
  | readCA_19544
  | readCA_19546_5
  | readCA_19552
  | readCA_19560_5
  | readCA_19567
  | readCA_3366
  | readCA_3691_4
  | readCA_3691_5
  | readCA_3691_6
  | readCA_3695_3
  | readCA_3704_5
  | readCA_3709
  | readCA_3722
  | readCA_3774
  | readCA_3796
  | readCA_3801
  | readCA_3803
  | readCA_3806
  | readCA_3963
  | readCA_3970
  | readCA_3436
  | readCA_17158_5
  | readCA_18036_5
  | readCA_24902
  | readCA_24912
  | readCA_24913
  | readCA_24916_2
  | readCA_24917
  | readCA_24919
  | readCA_24946
  | readCA_24954
  | readCA_24963
  | readCA_24964
  | readCA_24965
  | readCA_24990_2
  | readCA_24990_8
  | readCA_24990_9
  | readCA_24991
  | readCA_24995
  | readCA_24998
  | readUS_1013
  | readUS_1019
  | readUS_1021
  | readUS_1053
  | readUS_1054
  | readUS_6806
  | readUS_6807
  | readUS_6872
  | readUS_7102
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .readCA_17001 => "17001"
  | .readCA_17003 => "17003"
  | .readCA_17004 => "17004"
  | .readCA_17006 => "17006"
  | .readCA_17012 => "17012"
  | .readCA_17020_11 => "17020.11"
  | .readCA_17020_1 => "17020.1"
  | .readCA_17020_2 => "17020.2"
  | .readCA_17020_3 => "17020.3"
  | .readCA_17020_4 => "17020.4"
  | .readCA_17020_9 => "17020.9"
  | .readCA_17020 => "17020"
  | .readCA_17021 => "17021"
  | .readCA_17022 => "17022"
  | .readCA_17023 => "17023"
  | .readCA_17024 => "17024"
  | .readCA_17029 => "17029"
  | .readCA_17032 => "17032"
  | .readCA_17035 => "17035"
  | .readCA_17036 => "17036"
  | .readCA_17039_1 => "17039.1"
  | .readCA_23001 => "23001"
  | .readCA_23002 => "23002"
  | .readCA_23004 => "23004"
  | .readCA_23033 => "23033"
  | .readCA_23035 => "23035"
  | .readCA_23036_1 => "23036.1"
  | .readCA_23037 => "23037"
  | .readCA_23039 => "23039"
  | .readCA_23040 => "23040"
  | .readCA_23043_5 => "23043.5"
  | .readCA_23044 => "23044"
  | .readCA_23045_1 => "23045.1"
  | .readCA_23045_2 => "23045.2"
  | .readCA_23045_3 => "23045.3"
  | .readCA_23045_4 => "23045.4"
  | .readCA_23045_5 => "23045.5"
  | .readCA_23048 => "23048"
  | .readCA_23050 => "23050"
  | .readCA_23051 => "23051"
  | .readCA_23053 => "23053"
  | .readCA_23056 => "23056"
  | .readCA_23059 => "23059"
  | .readCA_20800 => "20800"
  | .readCA_20805 => "20805"
  | .readCA_20806 => "20806"
  | .readCA_1641 => "1641"
  | .readCA_1716 => "1716"
  | .readCA_1753 => "1753"
  | .readCA_1756 => "1756"
  | .readCA_2050 => "2050"
  | .readCA_2052 => "2052"
  | .readCA_2053 => "2053"
  | .readCA_2055 => "2055"
  | .readCA_401_13 => "401.13"
  | .readCA_19544 => "19544"
  | .readCA_19546_5 => "19546.5"
  | .readCA_19552 => "19552"
  | .readCA_19560_5 => "19560.5"
  | .readCA_19567 => "19567"
  | .readCA_3366 => "3366"
  | .readCA_3691_4 => "3691.4"
  | .readCA_3691_5 => "3691.5"
  | .readCA_3691_6 => "3691.6"
  | .readCA_3695_3 => "3695.3"
  | .readCA_3704_5 => "3704.5"
  | .readCA_3709 => "3709"
  | .readCA_3722 => "3722"
  | .readCA_3774 => "3774"
  | .readCA_3796 => "3796"
  | .readCA_3801 => "3801"
  | .readCA_3803 => "3803"
  | .readCA_3806 => "3806"
  | .readCA_3963 => "3963"
  | .readCA_3970 => "3970"
  | .readCA_3436 => "3436"
  | .readCA_17158_5 => "17158.5"
  | .readCA_18036_5 => "18036.5"
  | .readCA_24902 => "24902"
  | .readCA_24912 => "24912"
  | .readCA_24913 => "24913"
  | .readCA_24916_2 => "24916.2"
  | .readCA_24917 => "24917"
  | .readCA_24919 => "24919"
  | .readCA_24946 => "24946"
  | .readCA_24954 => "24954"
  | .readCA_24963 => "24963"
  | .readCA_24964 => "24964"
  | .readCA_24965 => "24965"
  | .readCA_24990_2 => "24990.2"
  | .readCA_24990_8 => "24990.8"
  | .readCA_24990_9 => "24990.9"
  | .readCA_24991 => "24991"
  | .readCA_24995 => "24995"
  | .readCA_24998 => "24998"
  | .readUS_1013 => "US:1013"
  | .readUS_1019 => "US:1019"
  | .readUS_1021 => "US:1021"
  | .readUS_1053 => "US:1053"
  | .readUS_1054 => "US:1054"
  | .readUS_6806 => "US:6806"
  | .readUS_6807 => "US:6807"
  | .readUS_6872 => "US:6872"
  | .readUS_7102 => "US:7102"

def Code.words : Code → List String
  -- CA:17001@RTC17001.1955939
  | .readCA_17001 =>
    ["This part is known and may be cited as the “Personal Income Tax Law.”"]
  -- CA:17003@RTC17003.1955939
  | .readCA_17003 =>
    ["“Franchise Tax Board” means the Franchise Tax Board described in Part 10, Division 3, Title 2 of the Government Code. “Board” means the State Board of Equalization."]
  -- CA:17004@RTC17004.19969522
  | .readCA_17004 =>
    ["“Taxpayer” includes any individual, fiduciary, estate, or trust subject to any tax imposed by this part or any partnership."]
  -- CA:17006@RTC17006.1955939
  | .readCA_17006 =>
    ["“Fiduciary” means a guardian, trustee, executor, administrator, receiver, conservator, or any person, whether individual or corporate, acting in any fiduciary capacity for any person, estate or trust."]
  -- CA:17012@RTC17012.1955939
  | .readCA_17012 =>
    ["“Paid or incurred” and “paid or accrued” shall be construed according to the method of accounting upon the basis of which the taxable income is computed under this part."]
  -- CA:17020.11@RTC17020.11.20031856
  | .readCA_17020_11 =>
    ["Section 7701(h) of the Internal Revenue Code, relating to motor vehicle operating leases, applies, except as otherwise provided."]
  -- CA:17020.1@RTC17020.1.198711385
  | .readCA_17020_1 =>
    ["For purposes of this part, the term “substituted basis property” has the same meaning given that term by Section 7701(a)(42) of the Internal Revenue Code."]
  -- CA:17020.2@RTC17020.2.198711386
  | .readCA_17020_2 =>
    ["For purposes of this part, the term “transferred basis property” has the same meaning given that term by Section 7701(a)(43) of the Internal Revenue Code, except that reference to Subtitle A shall instead be a reference to this part."]
  -- CA:17020.3@RTC17020.3.198711387
  | .readCA_17020_3 =>
    ["For purposes of this part, the term “exchanged basis property” has the same meaning given that term by Section 7701(a)(44) of the Internal Revenue Code, except that reference to Subtitle A shall instead be a reference to this part."]
  -- CA:17020.4@RTC17020.4.198711388
  | .readCA_17020_4 =>
    ["For purposes of this part, the term “nonrecognition transaction” has the same meaning given that term by Section 7701(a)(45) of the Internal Revenue Code, except that reference to Subtitle A shall instead be a reference to this part."]
  -- CA:17020.9@RTC17020.9.198711389
  | .readCA_17020_9 =>
    ["For purposes of this part, the term “domestic building and loan association” has the same meaning given that term by Section 7701(a)(19) of the Internal Revenue Code."]
  -- CA:17020@RTC17020.1955939
  | .readCA_17020 =>
    ["“Trade or business” includes the performance of the functions of a public office."]
  -- CA:17021@RTC17021.20165095
  | .readCA_17021 =>
    ["As used in this part, if the spouses therein referred to are divorced or their registered domestic partnership has been terminated, wherever appropriate to the meaning of this part, the term “spouse” shall be read “former spouse.”"]
  -- CA:17022@RTC17022.1955939
  | .readCA_17022 =>
    ["The term “military or naval forces of the United States” and the term “armed forces of the United States” each includes all regular and reserve components of the uniformed services which are subject to the jurisdicition of the Secretary of Defense, the Secretary of the Army, the Secretary of the Navy, or the Secretary of the Air Force, and each term also includes the Coast Guard. The members of such forces include commissioned officers and personnel below the grade of commissioned officers in such forces."]
  -- CA:17023@RTC17023.1955939
  | .readCA_17023 =>
    ["The term “counsel for the Franchise Tax Board,” and “Franchise Tax Counsel” as used in this part, means attorney or attorneys appointed or employed by the Franchise Tax Board and acting subject to the approval and under the supervision of the Attorney General."]
  -- CA:17024@RTC17024.1955939
  | .readCA_17024 =>
    ["The term “Personal Income Tax Law of 1954,” means Part 10 of Division 2 of the Revenue and Taxation Code as enacted by the Statutes 1943, Chapter 659, and as subsequently amended, including all amendments enacted prior to January 1, 1955."]
  -- CA:17029@RTC17029.19911179
  | .readCA_17029 =>
    ["The repeal of any provision of the Personal Income Tax Law shall not affect any act done or any right accruing or accrued, or any suit or proceeding had or commenced in any civil cause, before such repeal; but all rights and liabilities under such law shall continue, and may be enforced in the same manner, as if such repeal had not been made."]
  -- CA:17032@RTC17032.1955939
  | .readCA_17032 =>
    ["Division, part, chapter, article, section and subsection headings contained herein shall not be deemed to govern, limit, modify, or in any manner affect the scope, meaning, or intent of the provisions of this part."]
  -- CA:17035@RTC17035.1993312
  | .readCA_17035 =>
    ["The term “withholding agent” means any person required to deduct and withhold any tax under Section 18662."]
  -- CA:17036@RTC17036.19721237
  | .readCA_17036 =>
    ["Unless expressly otherwise provided in this part, any notice may be given by first class mail postage prepaid."]
  -- CA:17039.1@RTC17039.1.20001132
  | .readCA_17039_1 =>
    ["Notwithstanding Section 17039 or any other provision in this part to the contrary, the credit allowed by Section 17053.30 (relating to natural heritage) may reduce the tax imposed under Section 17041 or 17048 plus the tax imposed under Section 17504 (relating to the separate tax lump-sum distributions) below the tentative minimum tax, as defined by Section 17062, but only after allowance of the credit allowed by Section 17063."]
  -- CA:23001@RTC23001.200154322
  | .readCA_23001 =>
    ["This part is known and may be cited as the Corporation Tax Law."]
  -- CA:23002@RTC23002.199387731
  | .readCA_23002 =>
    ["Except where otherwise expressly provided, all of the provisions of this part are applicable to the taxes imposed respectively under Chapter 2 (commencing with Section 23101), Chapter 2.5 (commencing with Section 23400), or Chapter 3 (commencing with Section 23501), or to the predecessor acts of this part, the Bank and Corporation Franchise Tax Act or the Corporation Income Tax Act, respectively."]
  -- CA:23004@RTC23004.1951374
  | .readCA_23004 =>
    ["Whenever this part refers to “regulations of the Franchise Tax Board,” or makes similar reference, the reference authorizes the Franchise Tax Board to make rules and regulations as to the subject matter concerning which the reference is made."]
  -- CA:23033@RTC23033.1949557
  | .readCA_23033 =>
    ["“Paid or incurred” and “paid or accrued” shall be construed according to the method of accounting upon the basis of which net income is computed."]
  -- CA:23035@RTC23035.195171
  | .readCA_23035 =>
    ["“Counsel for the Franchise Tax Board” means attorney or attorneys appointed or employed by the Franchise Tax Board and acting subject to the approval and under the supervision of the Attorney General."]
  -- CA:23036.1@RTC23036.1.20001134
  | .readCA_23036_1 =>
    ["Notwithstanding Section 23036 or any other provision in this part to the contrary, the credit allowed by Section 23630 (relating to natural heritage) may reduce the “tax” below the tentative minimum tax, as defined by paragraph (1) of subdivision (a) of Section 23455, but only after allowance of the credit allowed by Section 23453."]
  -- CA:23037@RTC23037.199760546
  | .readCA_23037 =>
    ["“Taxpayer” means any person subject to the tax imposed under Chapter 2 (commencing with Section 23101), Chapter 2.5 (commencing with Section 23400), or Chapter 3 (commencing with Section 23501)."]
  -- CA:23039@RTC23039.1953134
  | .readCA_23039 =>
    ["“Bank” includes national banking associations. “Bank” includes any “bank” operated by any receiver, liquidator, referee, trustee or other officers or agents appointed by any court, or an assignee for the benefit of creditors."]
  -- CA:23040@RTC23040.1949557
  | .readCA_23040 =>
    ["Income derived from or attributable to sources within this State includes income from tangible or intangible property located or having a situs in this State and income from any activities carried on in this State, regardless of whether carried on in intrastate, interstate or foreign commerce."]
  -- CA:23043.5@RTC23043.5.200318534
  | .readCA_23043_5 =>
    ["For purposes of this part, in determining the amount of gain or loss (or deemed gain or loss) with respect to any property, Section 7701(g) of the Internal Revenue Code, relating to nonrecourse indebtedness, applies, except as otherwise provided."]
  -- CA:23044@RTC23044.19818252
  | .readCA_23044 =>
    ["“International banking facility” means a facility represented by a set of asset and liability accounts segregated on the books and records of a commercial bank, the principal office of which is located in this state, and which is incorporated and doing business under the laws of the United States or of this state, a United States branch or agency of a foreign bank, an Edge corporation organized under Section 25 (a) of the Federal Reserve Act, 12 United States Code 611-631, or an Agreement corporation having an agreement or undertaking with the Board of Governors of the Federal Reserve System under Section 25 of the Federal Reserve Act, 12 United States Code 601-604 (a), that includes only international banking facility time deposits (as defined in subsection (a)(2) of Section 204.8 of Regulation D (12 CFR Part 204), as promulgated by the Board of Governors of the Federal Reserve System), and international banking facility extensions of credit (as defined in subsection (a)(3) of Section 204.8 of Regulation D)."]
  -- CA:23045.1@RTC23045.1.198711398
  | .readCA_23045_1 =>
    ["For purposes of this part, the term “substituted basis property” has the same meaning given that term by Section 7701(a)(42) of the Internal Revenue Code."]
  -- CA:23045.2@RTC23045.2.198711399
  | .readCA_23045_2 =>
    ["For purposes of this part, the term “transferred basis property” has the same meaning given that term by Section 7701(a)(43) of the Internal Revenue Code, except that reference to Subtitle A shall instead be a reference to this part."]
  -- CA:23045.3@RTC23045.3.1987113910
  | .readCA_23045_3 =>
    ["For purposes of this part, the term “exchanged basis property” has the same meaning given that term by Section 7701(a)(44) of the Internal Revenue Code, except that reference to Subtitle A shall instead be a reference to this part."]
  -- CA:23045.4@RTC23045.4.1987113911
  | .readCA_23045_4 =>
    ["For purposes of this part, the term “nonrecognition transaction” has the same meaning given that term by Section 7701(a)(45) of the Internal Revenue Code, except that reference to Subtitle A shall instead be a reference to this part."]
  -- CA:23045.5@RTC23045.5.1987113912
  | .readCA_23045_5 =>
    ["For purposes of this part, the term “domestic building and loan association” has the same meaning given that term by Section 7701(a)(19) of the Internal Revenue Code."]
  -- CA:23048@RTC23048.1987113913
  | .readCA_23048 =>
    ["Taxable mortgage pools shall be defined and treated in accordance with Section 7701(i) of the Internal Revenue Code, except as otherwise provided."]
  -- CA:23050@RTC23050.1949557
  | .readCA_23050 =>
    ["Definitions, other than general definitions, are set forth in the chapter to which specifically applicable."]
  -- CA:23051@RTC23051.1955938
  | .readCA_23051 =>
    ["The term “Bank and Corporation Tax Law of 1954,” means Part 11 of Division 2 of the Revenue and Taxation Code as enacted by Statutes 1949, Chapter 557, and as subsequently amended, including all amendments enacted prior to December 31, 1954."]
  -- CA:23053@RTC23053.199111746
  | .readCA_23053 =>
    ["The repeal of any provision of the Bank and Corporation Tax Law shall not affect any act done or any right accruing or accrued, or any suit or proceeding had or commenced in any civil cause, before such repeal; but all rights and liabilities under such law shall continue, and may be enforced in the same manner, as if such repeal had not been made."]
  -- CA:23056@RTC23056.1955938
  | .readCA_23056 =>
    ["Division, part, chapter, article, section and subsection headings contained herein shall not be deemed to govern, limit, modify, or in any manner affect the scope, meaning, or intent of the provisions of this code."]
  -- CA:23059@RTC23059.19721237
  | .readCA_23059 =>
    ["Unless expressly otherwise provided in this part, any notice may be given by first-class mail postage prepaid."]
  -- CA:20800@RTC20800.20113693
  | .readCA_20800 =>
    ["This part shall be known and may be cited as the County Deferred Property Tax Program for Senior Citizens and Disabled Citizens."]
  -- CA:20805@RTC20805.20113693
  | .readCA_20805 =>
    ["“Participating county” means a county that makes an election described in Section 20810."]
  -- CA:20806@RTC20806.20113693
  | .readCA_20806 =>
    ["“Program” means the County Deferred Property Tax Program for Senior Citizens and Disabled Citizens."]
  -- CA:1641@RTC1641.1980108115
  | .readCA_1641 =>
    ["Upon the recommendation of an assessment hearing officer the county board of equalization or assessment appeals board shall establish the assessed value for the property at the value recommended by the hearing officer."]
  -- CA:1716@RTC1716.19631801
  | .readCA_1716 =>
    ["Whenever the board of supervisors and the assessor of any county determine that, in order to maintain the equality of the assessment of property within the county, an appraisal of all or any class of property is required, the clerk of the board of supervisors and the assessor shall certify this determination to the State Board of Equalization. Thereupon, the assessor, the chairman of the board of supervisors, and the member of the State Board of Equalization from the district which includes the county constitute an appraisal commission to conduct the appraisal."]
  -- CA:1753@RTC1753.20171321
  | .readCA_1753 =>
    ["The multijurisdictional assessment appeals board shall include a minimum of three members, comprised of at least one appointed representative from each participating county. The board of supervisors of each participating county shall appoint one or more representatives to serve on the multijurisdictional assessment appeals board as either members or alternates."]
  -- CA:1756@RTC1756.20171321
  | .readCA_1756 =>
    ["This chapter shall remain in effect only until January 1, 2028, and as of that date is repealed."]
  -- CA:2050@RTC2050.1965219
  | .readCA_2050 =>
    ["Whenever, for the purpose of determining the assessed value of property on the county assessment roll or determining the names or addresses of assessees on such roll, the State Constitution, any law, any charter of a city or a county, or any ordinance, resolution, order or regulation of any city, county or other public corporation makes reference to the “last equalized county assessment roll” in those words or in similar words, or in any words intended to refer to the latest or current assessment roll of the county, such roll (hereinafter referred to as the “last equalized roll”) shall be ascertained in accordance with the rules provided in this chapter."]
  -- CA:2052@RTC2052.1983128120
  | .readCA_2052 =>
    ["The local roll as delivered to the auditor pursuant to Section 617, including any changes made by the county board during the month of July, together with the board roll as transmitted to the auditor pursuant to Section 756 and the estimate with any changes transmitted pursuant to Section 755, shall become the last equalized roll on August 20, and such rolls together shall continue to be the last equalized roll, except as otherwise provided in this chapter, (a) for the purpose of computing any debt limit for the issuance of bonds of any public entity that is based on a percentage of assessed valuation as shown on the last equalized assessment roll and (b) for all other purposes, until the assessment roll for the following year becomes the last equalized roll in accordance with the provisions of this section."]
  -- CA:2053@RTC2053.1977246
  | .readCA_2053 =>
    ["If the board makes any change in the local roll pursuant to Sections 1840 and 1841, the local roll as so changed, together with the board roll as transmitted to the auditor pursuant to Section 756 and the estimate with any changes transmitted pursuant to Section 755, shall become the last equalized roll on the date the auditor receives notice of the action of the board, except for the purpose of computing any debt limit referred to in Section 2052."]
  -- CA:2055@RTC2055.1977246
  | .readCA_2055 =>
    ["If the county board of equalization, or an assessment appeals board, as the case may be, makes any changes in the local roll pursuant to Chapter 1 (commencing with Section 1601), and including any other changes in the local roll made pursuant to law, together with the board roll as transmitted to the auditor pursuant to Section 756 and the estimate with any changes transmitted pursuant to Section 755, shall become the last equalized roll on the third day after the final adjournment of the county board of equalization or all assessment appeals boards of the county as the case may be, except for the purpose of computing any debt limit referred to in Section 2052."]
  -- CA:401.13@RTC401.13.199794110
  | .readCA_401_13 =>
    ["Notwithstanding any other provision of law, on or after January 1, 1998, the assessor shall determine the assessed value of pipelines and related rights-of-way that are located wholly within the county on the basis of a single, countywide parcel per taxpayer, and, to that end, shall combine the assessed value of each component or segment of those pipelines or rights-of-way. However, the assessor shall maintain a separate base year value for each of these components or segments."]
  -- CA:19544@RTC19544.19933126
  | .readCA_19544 =>
    ["Nothing in Section 19542, or in any other provision of law, shall be construed to require the disclosure of standards used or to be used for the selection of returns for examination, or data used or to be used for determining those standards, if the Franchise Tax Board determines that the disclosure will seriously impair assessment, collection, or enforcement under this part."]
  -- CA:19546.5@RTC19546.5.199993131
  | .readCA_19546_5 =>
    ["Any person who otherwise has or had access to any return or return information may disclose the return or return information to a committee appointed by the Assembly or Senate, or both, or any member, clerk, or other officer or employee thereof, if the person believes the return or return information may relate to possible board misconduct, maladministration, or taxpayer abuse."]
  -- CA:19552@RTC19552.19933126
  | .readCA_19552 =>
    ["Except as otherwise provided by this article, the information furnished or secured pursuant to either this article or the express provisions of law, shall be used solely for the purpose of administering the tax laws or other laws administered by the person or agency obtaining it. Any unwarranted disclosure or use of the information by the person or agency, or the employees and officers thereof, is a misdemeanor."]
  -- CA:19560.5@RTC19560.5.2011148
  | .readCA_19560_5 =>
    ["Notwithstanding any law to the contrary, to effectuate the Financial Institution Record Match System prescribed under Section 19266, the Franchise Tax Board may disclose the name and social security number or taxpayer identification number to designated financial institutions or their authorized processing agent for purposes of matching debtor records to accountholder records at the financial institution. Any use of the data provided by the Franchise Tax Board for a purpose other than those identified by Section 19266 is prohibited and considered a violation of Section 19542."]
  -- CA:19567@RTC19567.20202116
  | .readCA_19567 =>
    ["Notwithstanding Section 19542, the Franchise Tax Board may disclose information to the CalSavers Retirement Savings Board to facilitate the collection of amounts due pursuant to Section 19286 or Title 21 (commencing with Section 100000) of the Government Code and the appeals of the determination of the CalSavers Retirement Savings Board in a final notice of penalty application."]
  -- CA:3366@RTC3366.198498815
  | .readCA_3366 =>
    ["The mailed notice shall show the same information required for the published notice in Section 3362. A copy of the published notice may be mailed in lieu of a separate notice."]
  -- CA:3691.4@RTC3691.4.199849710
  | .readCA_3691_4 =>
    ["The notice shall be recorded with the county recorder. After recordation, the notice shall be forwarded to the tax collector. The recorder shall make no charge for the recording."]
  -- CA:3691.5@RTC3691.5.199849711
  | .readCA_3691_5 =>
    ["The tax collector shall file the notice in his or her office and keep a record to show the subsequent disposition of the property."]
  -- CA:3691.6@RTC3691.6.2004183321
  | .readCA_3691_6 =>
    ["Upon request of the Controller, the tax collector shall report the disposition of all tax-defaulted parcels subject to tax collections power to sell in his or her county."]
  -- CA:3695.3@RTC3695.3.198498854
  | .readCA_3695_3 =>
    ["As used in Section 3695, “assessments” does not include assessments which were, at the time of the declaration of default or sale to the taxing agency, not included in the amount required to redeem the property."]
  -- CA:3704.5@RTC3704.5.19751053
  | .readCA_3704_5 =>
    ["In addition to the published notice required by Section 3702, the tax collector may advertise the intended sale by any means authorized by the board of supervisors."]
  -- CA:3709@RTC3709.1939154
  | .readCA_3709 =>
    ["The county clerk shall take acknowledgment of the deed without charge."]
  -- CA:3722@RTC3722.1939529
  | .readCA_3722 =>
    ["As soon as practicable after the expiration of the time for filing claims, the county auditor shall present all share claims received by him to the board of supervisors."]
  -- CA:3774@RTC3774.1943669
  | .readCA_3774 =>
    ["The State has all the rights under this chapter of a taxing agency to which property has been deeded for taxes."]
  -- CA:3796@RTC3796.1939154
  | .readCA_3796 =>
    ["By written authorization, the Controller shall then direct the county tax collector to cause notice of the agreement to be given."]
  -- CA:3801@RTC3801.1939154
  | .readCA_3801 =>
    ["An affidavit showing that the notice of agreement has been given as prescribed shall be filed in the office of the county tax collector."]
  -- CA:3803@RTC3803.1978430
  | .readCA_3803 =>
    ["If not previously terminated, all rights to redeem the property shall terminate on the date and at the time the agreement becomes effective. If all or any portion of the property is redeemed before the agreement becomes effective, the agreement is null as to the property redeemed."]
  -- CA:3806@RTC3806.1978430
  | .readCA_3806 =>
    ["Except as against actual fraud, the deed is conclusive evidence of compliance with this article and otherwise has the same effect as evidence and as a conveyance as a deed to a private purchaser after sale of tax-deeded property under Chapter 7 (commencing with Section 3691) of this part. When the property is sold under an agreement providing for the resale of the property by the purchasing agent the deed given upon resale shall have the same effect."]
  -- CA:3963@RTC3963.1943897
  | .readCA_3963 =>
    ["On the trial of the action, the court shall determine the rights of all the parties thereto."]
  -- CA:3970@RTC3970.1943897
  | .readCA_3970 =>
    ["The remedy provided in this chapter shall be construed as cumulative and not exclusive of any other remedy, form or right of action or proceeding now allowed by law."]
  -- CA:3436@RTC3436.199252323
  | .readCA_3436 =>
    ["At 12:01 a.m. on July 1, the taxes, assessments, penalties, and costs on real property except tax-defaulted property and possessory interests, which have not been paid shall by operation of law be declared in default."]
  -- CA:17158.5@RTC17158.5.202523126
  | .readCA_17158_5 =>
    ["Section 3 of the Federal Disaster Tax Relief Act of 2023 (Public Law 118-148), relating to exclusion from gross income for compensation for losses or damages resulting from certain wildfires, shall not apply."]
  -- CA:18036.5@RTC18036.5.200318516
  | .readCA_18036_5 =>
    ["In addition to the adjustments to basis provided by Section 1016(a) of the Internal Revenue Code, a proper adjustment shall also be made in the case of property the acquisition of which resulted under Section 18038.5 in the nonrecognition of any part of the gain realized on the sale of other property, to the extent provided in paragraph (4) of subdivision (b) of Section 18038.5."]
  -- CA:24902@RTC24902.1955938
  | .readCA_24902 =>
    ["Except as otherwise provided in this part, on the sale or exchange of property the entire amount of the gain or loss, determined under Section 24901, shall be recognized."]
  -- CA:24912@RTC24912.1997605100
  | .readCA_24912 =>
    ["The basis of property shall be the cost of the property, except as otherwise provided in Chapter 8 (commencing with Section 24451), relating to corporate distributions and adjustments, and this chapter. The cost of real property shall not include any amount in respect of real property taxes which are treated under Section 24346 as imposed on a corporation."]
  -- CA:24913@RTC24913.1955938
  | .readCA_24913 =>
    ["If the property should have been included in the last inventory, the basis shall be the last inventory value thereof."]
  -- CA:24916.2@RTC24916.2.1977853
  | .readCA_24916_2 =>
    ["Notwithstanding the provisions of Section 24916 no adjustment shall be made for (a) abandonment fees paid in respect of property on which the open-space easement is terminated under Section 51061 or 51093 of the Government Code or (b) tax recoupment fees paid under Section 51142 of the Government Code."]
  -- CA:24917@RTC24917.1997605102
  | .readCA_24917 =>
    ["Whenever it appears that the basis of property in the hands of the corporation is a substituted basis, then the adjustments provided in Section 24916 shall be made after first making in respect of that substituted basis proper adjustments of a similar nature in respect of the period during which the property was held by the transferor, donor, or grantor, or during which the other property was held by the person for whom the basis is to be determined. A similar rule shall be applied in the case of a series of substituted bases."]
  -- CA:24919@RTC24919.1955938
  | .readCA_24919 =>
    ["Neither the basis nor the adjusted basis of any portion of real property shall, in the case of the lessor of such property, be increased or diminished on account of income derived by the lessor in respect of such property and excludable from gross income under Section 24309 (relating to improvements by lessee on lessor’s property). If an amount representing any part of the value of real property attributable to buildings erected or other improvements made by a lessee in respect of such property was included in gross income of the lessor for any taxable year beginning before January 1, 1942, the basis of each portion of such property shall be properly adjusted for the amount so included in gross income."]
  -- CA:24946@RTC24946.2000862205
  | .readCA_24946 =>
    ["If the election provided in Section 24944(a) is made by the taxpayer and such other property or such stock was purchased before the beginning of the last taxable year in which any part of the gain upon such conversion is realized, any deficiency, to the extent resulting from such election, for any taxable year ending before such last taxable year may be assessed (notwithstanding the provisions of Section 19057 or the provisions of any other law or rule of law which would otherwise prevent such assessment) at any time before the expiration of the period within which a deficiency for such last taxable year may be assessed."]
  -- CA:24954@RTC24954.2000862208
  | .readCA_24954 =>
    ["For taxable years beginning on or after January 1, 1995, Section 1042 of the Internal Revenue Code, relating to sales of stock to employee stock ownership plans or certain cooperatives, shall apply, except as otherwise provided."]
  -- CA:24963@RTC24963.1955938
  | .readCA_24963 =>
    ["In the case of property acquired before March 1, 1913, if the basis otherwise determined under this part, adjusted (for the period before March 1, 1913) as provided in Section 24916, is less than the fair market value of the property as of March 1, 1913, then the basis for determining gain shall be such fair market value. In determining the fair market value of stock in a corporation as of March 1, 1913, due regard shall be given to the fair market value of the assets of the corporation as of that date."]
  -- CA:24964@RTC24964.1955938
  | .readCA_24964 =>
    ["Whenever a taxpayer has realized gain or loss upon the receipt after January 1, 1928, at a time when it was subject to a tax under this part, of all or substantially all of the business or property of a taxpayer over which it exercised control within the meaning of Section 24564, and such gain or loss actually was not taken into account in the computation of taxes imposed by this part, the basis of the property or business acquired shall be the same as it was in the hands of the transferor."]
  -- CA:24965@RTC24965.1961846
  | .readCA_24965 =>
    ["In the case of a share of stock issued pursuant to Section 303(c) of the Federal National Mortgage Association Charter Act (12 U.S.C., Sec. 1718), the basis of such share in the hands of the initial holder shall be an amount equal to the capital contributions evidenced by such share reduced by the amount (if any) required by Section 24343(d) to be treated (with respect to such share) as ordinary and necessary expenses paid or incurred in carrying on a trade or business."]
  -- CA:24990.2@RTC24990.2.20101482
  | .readCA_24990_2 =>
    ["Section 301 of Title III of Division A of the Emergency Economic Stabilization Act of 2008 (Public Law 110-343), relating to gain or loss from sale of certain preferred stock, shall not apply."]
  -- CA:24990.8@RTC24990.8.20101484
  | .readCA_24990_8 =>
    ["For taxable years beginning on or after January 1, 2010, specific reference to Section 1223(4) to (16), inclusive, of the Internal Revenue Code in this part shall instead be treated as a reference to Section 1223(3) to (15), inclusive, of the Internal Revenue Code, respectively."]
  -- CA:24990.9@RTC24990.9.2025231119
  | .readCA_24990_9 =>
    ["The amendments made to Sections 1221(a)(3) and 1231(b)(1)(C) of the Internal Revenue Code by Section 13314 of Public Law 115-97, relating to certain self-created property not treated as a capital asset, shall not apply."]
  -- CA:24991@RTC24991.200318540
  | .readCA_24991 =>
    ["Section 1275(a)(3) of the Internal Revenue Code, relating to the definition of tax-exempt obligation, does not apply but instead the term “tax-exempt obligation” means an obligation the interest on which is exempt from tax under this part."]
  -- CA:24995@RTC24995.1988146556
  | .readCA_24995 =>
    ["The provisions of Part VI of Subchapter P of Chapter 1 of Subtitle A of the Internal Revenue Code, relating to treatment of certain passive foreign investment companies, shall not be applicable."]
  -- CA:24998@RTC24998.19881186
  | .readCA_24998 =>
    ["The provisions of Sections 1091 and 1092 of the Internal Revenue Code, relating to loss from wash sales of stock or securities, and straddles, respectively, shall be applicable for purposes of this part."]
  -- US:1013
  | .readUS_1013 =>
    ["If the property should have been included in the last inventory, the basis shall be the last inventory value thereof."]
  -- US:1019
  | .readUS_1019 =>
    ["Neither the basis nor the adjusted basis of any portion of real property shall, in the case of the lessor of such property, be increased or diminished on account of income derived by the lessor in respect of such property and excludable from gross income under section 109 (relating to improvements by lessee on lessor’s property)."]
  -- US:1021
  | .readUS_1021 =>
    ["In case of the sale of an annuity contract, the adjusted basis shall in no case be less than zero."]
  -- US:1053
  | .readUS_1053 =>
    ["In the case of property acquired before March 1, 1913 , if the basis otherwise determined under this subtitle, adjusted (for the period before March 1, 1913 ) as provided in section 1016, is less than the fair market value of the property as of March 1, 1913 , then the basis for determining gain shall be such fair market value. In determining the fair market value of stock in a corporation as of March 1, 1913 , due regard shall be given to the fair market value of the assets of the corporation as of that date."]
  -- US:1054
  | .readUS_1054 =>
    ["In the case of a share of stock issued pursuant to section 303(c) of the Federal National Mortgage Association Charter Act (12 U.S.C., sec. 1718), the basis of such share in the hands of the initial holder shall be an amount equal to the capital contributions evidenced by such share reduced by the amount (if any) required by section 162(d) to be treated (with respect to such share) as ordinary and necessary expenses paid or incurred in carrying on a trade or business."]
  -- US:6806
  | .readUS_6806 =>
    ["Every person engaged in any business, avocation, or employment, who is thereby made liable to a special tax (other than a special tax under subchapter B of chapter 35, under subchapter B of chapter 36, or under subtitle E) shall place and keep conspicuously in his establishment or place of business all stamps denoting payment of such special tax."]
  -- US:6807
  | .readUS_6807 =>
    ["If any article of manufacture or produce requiring brands, stamps, or marks of whatever kind to be placed thereon, is sold upon levy, forfeiture (except as provided in section 5688 with respect to distilled spirits), or other process provided by law, the same not having been branded, stamped, or marked, as required by law, the officer selling the same shall, upon sale thereof, fix or cause to be affixed the brands, stamps, or marks so required."]
  -- US:6872
  | .readUS_6872 =>
    ["If the regulations issued pursuant to section 6036 require the giving of notice by any fiduciary in any case under title 11 of the United States Code, or by a receiver in any other court proceeding, to the Secretary of his qualification as such, the running of the period of limitations on the making of assessments shall be suspended for the period from the date of the institution of the proceeding to a date 30 days after the date upon which the notice from the receiver or other fiduciary is received by the Secretary; but the suspension under this sentence shall in no case be for a period in excess of 2 years."]
  -- US:7102
  | .readUS_7102 =>
    ["In any case in which two or more bonds are required or authorized, the Secretary may provide for the acceptance of a single bond complying with the requirements for which the several bonds are required or authorized."]
end TaxLaw.SectionDecisionsEnactConformLaw
