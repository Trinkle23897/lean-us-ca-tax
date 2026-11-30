import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.StateProcedureAdvertisedAuctionLaw
open Lean

inductive Code where
  | ca11512
  | ca30356
  | ca32372
  | ca38552
  | ca43432
  | ca45552
  | ca46442
  | ca50129
  | ca55182
  | ca60462
  | ca60462x6
  | ca7892
  | ca9012
  | ca9012x6
  | ca6797
  | ca19262
  | ca11513
  | ca11514
  | ca30357
  | ca30358
  | ca32373
  | ca32374
  | ca38553
  | ca38554
  | ca43433
  | ca43434
  | ca45553
  | ca45554
  | ca46443
  | ca46444
  | ca50130
  | ca50131
  | ca55183
  | ca55184
  | ca60463
  | ca60464
  | ca7894
  | ca7893
  | ca7895
  | ca9013
  | ca9014
  | ca6798
  | ca6799
  | ca19263
  | ca7931
  | ca7932
  | ca7933
  | ca7934
  | ca7935
  | ca19265x5
  | ca30206
  | ca38416
  | ca40076
  | ca41075
  | ca46202
  | ca60311
  | ca7671
  | ca8781
  | ca6486
  | ca30365
  | ca32404
  | ca38605
  | ca40115
  | ca41104
  | ca43454
  | ca45654
  | ca46505
  | ca50142
  | ca55224
  | ca6906
  | ca32306
  | ca43307
  | ca45307
  | ca46357
  | ca50120
  | ca55087
  | ca7707
  | ca6515
  | ca6539
  | ca6566
  | ca30207
  | ca32272
  | ca38417
  | ca40077
  | ca41076
  | ca43202
  | ca45202
  | ca46203
  | ca50113x1
  | ca55062
  | ca60315
  | ca7675
  | ca8782
  | ca6487
  | ca30208
  | ca32273
  | ca38419
  | ca40079
  | ca41078
  | ca43204
  | ca45203
  | ca46205
  | ca50113x2
  | ca55064
  | ca60317
  | ca7676
  | ca8783
  | ca6488
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .ca11512 => "11512"
  | .ca30356 => "30356"
  | .ca32372 => "32372"
  | .ca38552 => "38552"
  | .ca43432 => "43432"
  | .ca45552 => "45552"
  | .ca46442 => "46442"
  | .ca50129 => "50129"
  | .ca55182 => "55182"
  | .ca60462 => "60462"
  | .ca60462x6 => "60462.6"
  | .ca7892 => "7892"
  | .ca9012 => "9012"
  | .ca9012x6 => "9012.6"
  | .ca6797 => "6797"
  | .ca19262 => "19262"
  | .ca11513 => "11513"
  | .ca11514 => "11514"
  | .ca30357 => "30357"
  | .ca30358 => "30358"
  | .ca32373 => "32373"
  | .ca32374 => "32374"
  | .ca38553 => "38553"
  | .ca38554 => "38554"
  | .ca43433 => "43433"
  | .ca43434 => "43434"
  | .ca45553 => "45553"
  | .ca45554 => "45554"
  | .ca46443 => "46443"
  | .ca46444 => "46444"
  | .ca50130 => "50130"
  | .ca50131 => "50131"
  | .ca55183 => "55183"
  | .ca55184 => "55184"
  | .ca60463 => "60463"
  | .ca60464 => "60464"
  | .ca7894 => "7894"
  | .ca7893 => "7893"
  | .ca7895 => "7895"
  | .ca9013 => "9013"
  | .ca9014 => "9014"
  | .ca6798 => "6798"
  | .ca6799 => "6799"
  | .ca19263 => "19263"
  | .ca7931 => "7931"
  | .ca7932 => "7932"
  | .ca7933 => "7933"
  | .ca7934 => "7934"
  | .ca7935 => "7935"
  | .ca19265x5 => "19265.5"
  | .ca30206 => "30206"
  | .ca38416 => "38416"
  | .ca40076 => "40076"
  | .ca41075 => "41075"
  | .ca46202 => "46202"
  | .ca60311 => "60311"
  | .ca7671 => "7671"
  | .ca8781 => "8781"
  | .ca6486 => "6486"
  | .ca30365 => "30365"
  | .ca32404 => "32404"
  | .ca38605 => "38605"
  | .ca40115 => "40115"
  | .ca41104 => "41104"
  | .ca43454 => "43454"
  | .ca45654 => "45654"
  | .ca46505 => "46505"
  | .ca50142 => "50142"
  | .ca55224 => "55224"
  | .ca6906 => "6906"
  | .ca32306 => "32306"
  | .ca43307 => "43307"
  | .ca45307 => "45307"
  | .ca46357 => "46357"
  | .ca50120 => "50120"
  | .ca55087 => "55087"
  | .ca7707 => "7707"
  | .ca6515 => "6515"
  | .ca6539 => "6539"
  | .ca6566 => "6566"
  | .ca30207 => "30207"
  | .ca32272 => "32272"
  | .ca38417 => "38417"
  | .ca40077 => "40077"
  | .ca41076 => "41076"
  | .ca43202 => "43202"
  | .ca45202 => "45202"
  | .ca46203 => "46203"
  | .ca50113x1 => "50113.1"
  | .ca55062 => "55062"
  | .ca60315 => "60315"
  | .ca7675 => "7675"
  | .ca8782 => "8782"
  | .ca6487 => "6487"
  | .ca30208 => "30208"
  | .ca32273 => "32273"
  | .ca38419 => "38419"
  | .ca40079 => "40079"
  | .ca41078 => "41078"
  | .ca43204 => "43204"
  | .ca45203 => "45203"
  | .ca46205 => "46205"
  | .ca50113x2 => "50113.2"
  | .ca55064 => "55064"
  | .ca60317 => "60317"
  | .ca7676 => "7676"
  | .ca8783 => "8783"
  | .ca6488 => "6488"

def Code.words : Code → List String
  -- CA:11512@RTC11512.1990152811
  | .ca11512 =>
    ["Notice of the sale and the time and place thereof shall be given to the delinquent person and to all persons who have an interest of record in writing at least 20 days before the date set for the sale in the following manner: The notice shall be personally served or enclosed in an envelope addressed to the taxpayer or other person at his or her last known address or place of business in this state. If not personally served, the notice shall be deposited in the United States mail, postage prepaid. The notice shall be published pursuant to Section 6063 of the Government Code, in a newspaper of general circulation published in the city in which the property or a part thereof is situated if any part thereof is situated in a city or, if not, in a newspaper of general circulation published in the county in which the property or a part thereof is located. Notice shall also be posted in both of the following manners:",
    "(a) One public place in the city in which the interest in property is to be sold if it is to be sold in a city or, if not to be sold in a city, one public place in the county in which the interest in the property is to be sold.",
    "(b) One conspicuous place on the property.",
    "The notice shall contain a description of the property to be sold, a statement of the amount due, including taxes, interest, penalties, and costs, the name of the delinquent, and the further statement that unless the amount due is paid on or before the time fixed in the notice for the sale, the property, or so much of it as may be necessary, will be sold in accordance with law and the notice."]
  -- CA:30356@RTC30356.200389011
  | .ca30356 =>
    ["Notice of the sale and the time and place thereof shall be given in writing at least 20 days before the date set for the sale to the delinquent person and to all persons who have an interest of record in the property seized. The notice shall be personally served or enclosed in an envelope addressed to the person at his or her last known residence or place of business in this state. If not personally served, the notice shall be deposited in the United States mail, postage prepaid. The notice shall be published pursuant to Section 6063 of the Government Code, in a newspaper of general circulation published in the city in which the property or a part thereof is situated if any part thereof is situated in a city or, if not, in a newspaper of general circulation published in the county in which the property or a part thereof is located. Notice shall also be posted in both of the following manners:",
    "(a) One public place in the city in which the interest in property is to be sold if it is to be sold in a city or, if not to be sold in a city, one public place in the county in which the interest in the property is to be sold.",
    "(b) One conspicuous place on the property. The notice shall contain a description of the property to be sold, a statement of the amount due, including tax, penalties, interest, and costs, the name of the person, and the further statement that unless the amount is paid on or before the time fixed in the notice of sale, the property, or so much of it as may be necessary, will be sold in accordance with law and the notice."]
  -- CA:32372@RTC32372.1990152812
  | .ca32372 =>
    ["Notice of the sale, and the time and place thereof, shall be given to the delinquent taxpayer and to all persons who have an interest of record in the property at least 20 days before the date set for the sale in the following manner: The notice shall be personally served or enclosed in an envelope addressed to the taxpayer or other person at his or her last known residence or place of business in this state. The notice shall be published pursuant to Section 6063 of the Government Code in a newspaper of general circulation published in the city in which the property or a part thereof is situated if any part thereof is situated in a city or, if not, in a newspaper of general circulation published in the county in which the property or a part thereof is located. Notice shall also be posted in both of the following manners:",
    "(a) One public place in the city in which the interest in property is to be sold if it is to be sold in a city or, if not to be sold in a city, one public place in the county in which the interest in the property is to be sold.",
    "(b) One conspicuous place on the property.",
    "The notice shall contain a description of the property to be sold, a statement of the amount due, including taxes, interest, penalties, and costs, the name of the taxpayer, and the further statement that unless the amount due is paid on or before the time fixed in the notice for the sale, the property, or so much thereof as may be necessary, will be sold in accordance with law and the notice."]
  -- CA:38552@RTC38552.1990152813
  | .ca38552 =>
    ["Notice of the sale and the time and place thereof shall be given to the delinquent person and to all persons who have an interest of record in the property in writing at least 20 days before the date set for the sale in the following manner: The notice shall be personally served or enclosed in an envelope addressed to the taxpayer or other person at his or her last known address or place of business in this state. If not personally served, the notice shall be deposited in the United States mail, postage prepaid. The notice shall be published pursuant to Section 6063 of the Government Code, in a newspaper of general circulation published in the city in which the property or a part thereof is situated if any part thereof is situated in a city or, if not, in a newspaper of general circulation published in the county in which the property or a part thereof is located. Notice shall also be posted in both of the following manners:",
    "(a) One public place in the city in which the interest in property is to be sold if it is to be sold in a city or, if not to be sold in a city, one public place in the county in which the interest in the property is to be sold.",
    "(b) One conspicuous place on the property.",
    "The notice shall contain a description of the property to be sold, a statement of the amount due, including taxes, interest, penalties, and costs, the name of the delinquent, and the further statement that unless the amount due is paid on or before the time fixed in the notice for the sale, the property, or so much of it as may be necessary, will be sold in accordance with law and the notice."]
  -- CA:43432@RTC43432.1990152814
  | .ca43432 =>
    ["Notice of the sale, and the time and place thereof, shall be given to the delinquent taxpayer and to all persons who have an interest of record in the property at least 20 days before the date set for the sale in the following manner: The notice shall be personally served or enclosed in an envelope addressed to the taxpayer or other person at his or her last known residence or place of business in this state as it appears upon the records of the board, if any, and depositing it in the United States registered mail, postage prepaid. The notice shall be published pursuant to Section 6063 of the Government Code in a newspaper of general circulation published in the city in which the property or a part thereof is situated if any part thereof is situated in a city or, if not, in a newspaper of general circulation published in the county in which the property or a part thereof is located. Notice shall also be posted in both of the following manners:",
    "(a) One public place in the city in which the interest in property is to be sold if it is to be sold in a city, or, if not to be sold in a city, one public place in the county in which the interest to the property is to be sold.",
    "(b) One conspicuous place on the property.",
    "The notice shall contain a description of the property to be sold, a statement of the amount due, including taxes, interest, penalties, and costs, the name of the taxpayer, and the further statement that unless the amount due is paid on or before the time fixed in the notice for the sale, the property, or so much thereof as may be necessary, will be sold in accordance with law and the notice."]
  -- CA:45552@RTC45552.1990152815
  | .ca45552 =>
    ["Notice of the sale, and the time and place thereof, shall be given to the delinquent fee payer and to all persons who have an interest of record in the property at least 20 days before the date set for the sale in the following manner: The notice shall be personally served or enclosed in an envelope addressed to the fee payer or other person at his or her last known residence or place of business in this state as it appears upon the records of the board, if any, and depositing it in the United States registered mail, postage prepaid. The notice shall be published pursuant to Section 6063 of the Government Code in a newspaper of general circulation published in the city in which the property or a part thereof is situated if any part thereof is situated in a city or, if not, in a newspaper of general circulation published in the county in which the property or a part thereof is located. Notice shall also be posted in both of the following manners:",
    "(a) One public place in the city in which the interest in property is to be sold if it is to be sold in a city or, if not to be sold in a city, one public place in the county in which the interest to the property is to be sold.",
    "(b) One conspicuous place on the property.",
    "The notice shall contain a description of the property to be sold, a statement of the amount due, including fees, interest, penalties, and costs, the name of the fee payer, and the further statement that unless the amount due is paid on or before the time fixed in the notice of the sale, the property, or so much thereof as may be necessary, will be sold in accordance with law and the notice."]
  -- CA:46442@RTC46442.2006538635
  | .ca46442 =>
    ["(a) Notice of the sale, and the time and place thereof, shall be given to the delinquent feepayer and to all persons who have an interest of record in the property at least 20 days before the date set for the sale in the following manner: The notice shall be personally served or enclosed in an envelope addressed to the feepayer or other person at his or her last known residence or place of business in this state as it appears upon the records of the board, if any, and deposited in the United States registered mail, postage prepaid. The notice shall be published pursuant to Section 6063 of the Government Code in a newspaper of general circulation published in the city in which the property or a part thereof is situated if any part hereof is situated in a city or, if not, in a newspaper of general circulation published in the county in which the property or a part thereof is located. Notice shall also be posted in both of the following manners:",
    "(1) One public place in the city in which the interest in property is to be sold if it is to be sold in a city or, if not to be sold in a city, one public place in the county in which the interest in the property is to be sold.",
    "(2) One conspicuous place on the property.",
    "(b) The notice shall contain a description of the property to be sold, a statement of the amount due, including fees, interest, penalties, and costs, the name of the feepayer, and the further statement that unless the amount due is paid on or before the time fixed in the notice of the sale, the property, or so much thereof as may be necessary, will be sold in accordance with law and the notice."]
  -- CA:50129@RTC50129.1990152816
  | .ca50129 =>
    ["Notice of the sale and the time and place thereof, shall be given to the delinquent fee payer and to all persons who have an interest of record in the property at least 20 days before the date set for the sale in the following manner: The notice shall be personally served or enclosed in an envelope addressed to the fee payer or other person at his or her last known residence or place of business in this state as it appears upon the records of the board, if any, and depositing it in the United States registered mail, postage prepaid. The notice shall be published pursuant to Section 6063 of the Government Code in a newspaper of general circulation published in the city in which the property or a part thereof is located if any part thereof is situated in a city or if not, in a newspaper of general circulation published in the county in which the property or a part thereof is located. Notice shall also be posted in both of the following manners:",
    "(a) One public place in the city in which the interest in property is to be sold if it is to be sold in a city or, if not to be sold in a city, one public place in the county in which the interest to the property is to be sold.",
    "(b) One conspicuous place on the property.",
    "The notice shall contain a description of the property to be sold, a statement of the amount of the fees, penalties, and costs, the name of the fee payer, and the further statement that unless the fees, penalties, and costs are paid on or before the time fixed in the notice of the sale, the property, or so much of the property as may be necessary, will be sold in accordance with law and the notice."]
  -- CA:55182@RTC55182.19924071
  | .ca55182 =>
    ["Notice of the sale, and the time and place thereof, shall be given to the delinquent feepayer and to all persons who have an interest of record in the property at least 20 days before the date set for the sale in the following manner:",
    "The notice shall be personally served or enclosed in an envelope addressed to the feepayer or other person at his or her last known residence or place of business in this state as it appears upon the records of the board, if any, and deposited in the United States registered mail, postage prepaid. The notice shall be published pursuant to Section 6063 of the Government Code in a newspaper of general circulation published in the city in which the property or a part thereof is situated if any part thereof is situated in a city or, if not, in a newspaper of general circulation published in the county in which the property thereof is located.",
    "Notice shall also be posted in both of the following manners:",
    "(a) One public place in the city in which the interest in property is to be sold if it is to be sold in a city or, if not to be sold in a city, one public place in the county in which the interest to the property is to be sold.",
    "(b) One conspicuous place on the property.",
    "The notice shall contain a description of the property to be sold, a statement of the amount due, including the fee, interest, penalties, and costs, the name of the feepayer, and the further statement that unless the amount due is paid on or before the time fixed in the notice of the sale, the property, or so much thereof as may be necessary, will be sold in accordance with law and notice."]
  -- CA:60462@RTC60462.199491217
  | .ca60462 =>
    ["Notice of the sale and the time and place thereof shall be given in writing at least 20 days before the date set for the sale to the delinquent person and to all persons who have an interest of record in the property seized. The notice shall be personally served or enclosed in an envelope addressed to the person at his or her last known residence or place of business in this state. If not personally served, the notice shall be deposited in the United States mail, postage prepaid. The notice shall be published pursuant to Section 6063 of the Government Code, in a newspaper of general circulation published in the city in which the property or a part thereof is situated if any part thereof is situated in a city or, if not, in a newspaper of general circulation published in the county in which the property or a part thereof is located. Notice shall also be posted in both of the following manners:",
    "(a) One public place in the city in which the interest in property is to be sold if it is to be sold in a city or, if not to be sold in a city, one public place in the county in which the interest in the property is to be sold.",
    "(b) One conspicuous place on the property.",
    "The notice shall contain a description of the property to be sold, a statement of the amount due, including tax, penalties, interest, and costs, the name of the person, and the further statement that unless the amount is paid on or before the time fixed in the notice of sale, the property, or so much of it as may be necessary, will be sold in accordance with law and the notice."]
  -- CA:60462.6@RTC60462.6.199491217
  | .ca60462x6 =>
    ["Notice of the sale shall be given in writing to the delinquent person and to all persons who have an interest of record in the qualified motor vehicle at least 10 days before the date set for the sale of the qualified motor vehicle. The notice shall be enclosed in an envelope addressed to the person at his or her last known residence or place of business and, in the case of any person who has an interest of record in the qualified motor vehicle, addressed to the person at his or her last known residence or place of business. It shall be deposited in the United States mail, postage prepaid. The notice shall contain a description of the qualified motor vehicle to be sold, a statement of the amount due, interest, penalties, and costs, the name of the person, and the further statement that unless the tax due, interest, penalties, and costs are paid within 10 days the qualified motor vehicle will be sold at private sale."]
  -- CA:7892@RTC7892.2000105319
  | .ca7892 =>
    ["Notice of the sale and the time and place thereof shall be given to the delinquent supplier and to all persons who have an interest of record in the property in writing at least 20 days before the date set for the sale in the following manner: The notice shall be personally served or enclosed in an envelope addressed to the supplier or other person at his or her last known residence or place of business in this state. If not personally served, the notice shall be deposited in the United States mail, postage prepaid. The notice shall be published pursuant to Section 6063 of the Government Code, in a newspaper of general circulation published in the city in which the property or a part thereof is situated if any part thereof is situated in a city or, if not, in a newspaper of general circulation published in the county in which the property or a part thereof is located. Notice shall also be posted in both of the following manners:",
    "(a) One public place in the city in which the interest in property is to be sold if it is to be sold in a city or, if not to be sold in a city, one public place in the county in which the interest in the property is to be sold.",
    "(b) One conspicuous place on the property.",
    "The notice shall contain a description of the property to be sold, a statement of the amount of the taxes, penalties, interest, and costs, the name of the supplier, and the further statement that unless the taxes, penalties, interest, and costs are paid on or before the time fixed in the notice for the sale, the property, or so much of it as may be necessary, will be sold in accordance with law and the notice."]
  -- CA:9012@RTC9012.1990152810
  | .ca9012 =>
    ["Notice of the sale and the time and place thereof shall be given in writing to the delinquent user and to all persons who have an interest of record in the property seized at least 20 days before the date set for the sale. The notice shall be personally served or enclosed in an envelope addressed to the user or other person at his or her last known residence or place of business in this state. If not personally served, the notice shall be deposited in the United States mail, postage prepaid. The notice shall be published pursuant to Section 6063 of the Government Code, in a newspaper of general circulation published in the city in which the property or a part thereof is situated if any part thereof is situated in a city or, if not, in a newspaper of general circulation published in the county in which the property or a part thereof is located. Notice shall also be posted in both of the following manners:",
    "(a) One public place in the city in which the interest in property is to be sold if it is to be sold in a city or, if not to be sold in a city, one public place in the county in which the interest in the property is to be sold.",
    "(b) One conspicuous place on the property.",
    "The notice shall contain a description of the property to be sold, a statement of the amount due, including tax, penalties, interest, and costs, the name of the user, and the further statement that unless the amount is paid on or before the time fixed in the notice of sale, the property, or so much of it as may be necessary, will be sold in accordance with law and the notice."]
  -- CA:9012.6@RTC9012.6.19572129
  | .ca9012x6 =>
    ["Notice of the sale shall be given in writing to the delinquent user and to all persons appearing of record to have an interest in the motor vehicle at least 10 days before the date set for the sale of the vehicle. The notice shall be enclosed in an envelope addressed to the user at his last known residence or place of business and, in the case of any person appearing of record to have an interest in the motor vehicle, addressed to the person at his last known residence or place of business. It shall be deposited in the United States mail, postage prepaid. The notice shall contain a description of the motor vehicle to be sold, a statement of the amount due, interest, penalties and costs, the name of the user, and the further statement that unless the tax due, interest, penalties and costs are paid within 10 days the motor vehicle will be sold at private sale."]
  -- CA:6797@RTC6797.199015284
  | .ca6797 =>
    ["Notice of the sale and the time and place thereof shall be given to the delinquent person and to all persons who have an interest of record in the property in writing at least 20 days before the date set for the sale in the following manner: The notice shall be personally served or enclosed in an envelope addressed to the person, in case of a sale for use taxes due, at his or her last known address or place of business, and, in case of a sale for sales taxes due, at his or her last known residence or place of business in this state. If not personally served, the notice shall be deposited in the United States mail, postage prepaid. The notice shall be published pursuant to Section 6063 of the Government Code, in a newspaper of general circulation published in the city in which the property or a part thereof is situated if any part thereof is situated in a city or, if not, in a newspaper of general circulation published in the county in which the property or a part thereof is located. Notice shall also be posted in both of the following manners:",
    "(a) One public place in the city in which the interest in property is to be sold if it is to be sold in a city or, if not to be sold in a city, one public place in the county in which the interest in the property is to be sold.",
    "(b) One conspicuous place on the property.",
    "The notice shall contain a description of the property to be sold, a statement of the amount due, including taxes, interest, penalties, and costs, the name of the delinquent, and the further statement that unless the amount due is paid on or before the time fixed in the notice for the sale, the property, or so much of it as may be necessary, will be sold in accordance with law and the notice."]
  -- CA:19262@RTC19262.19933126
  | .ca19262 =>
    ["(a) At any time within which an action can be brought to collect any delinquent amounts as provided in Article 2 (commencing with Section 19371) of Chapter 6, the Franchise Tax Board may collect the tax, together with penalties and interest, in the following manner: The Franchise Tax Board shall seize any personal property owned by the taxpayer against whom the tax is assessed, and thereafter sell at public auction the property so seized, or a sufficient portion thereof, to pay the tax due hereunder, together with any interest, and any penalty or penalties imposed hereby for that delinquency, and any and all costs that may have been incurred on account of the seizure and sale. Notice of the intended sale and the time and place thereof, shall be given to the delinquent taxpayer and to all persons appearing of record to have an interest in the property, in writing, at least 10 days before the date set for the sale by enclosing the notice in an envelope addressed to the taxpayer at its last known place of business in this state if any, and, in the case of any person appearing of record to have an interest in the property, addressed to that person at the last known place of residence, if any, and depositing the same in the United States mail, postage prepaid, and by publication for at least 10 days before the date set for the sale in a newspaper of general circulation published in the county in which the property seized is to be sold; provided, however, that if there be no newspaper of general circulation in that county then by the posting of the notice in three public places in the county for the 10-day period. The notice shall contain a description of the property to be sold, together with a statement of the amount of the taxes, interest, penalties, and costs, the name of the taxpayer, and the further statement that, unless the taxes, interest, penalties, and costs are paid on or before the time fixed in the notice for the sale, the property, or so much thereof as may be necessary, will be sold in accordance with law and the notice.",
    "(b) For purposes of this section, the term tax shall include any liability imposed pursuant to Article 7 (commencing with Section 19131) of Chapter 4, and any interest imposed thereon."]
  -- CA:11513@RTC11513.198749819
  | .ca11513 =>
    ["At the sale the board shall sell the property in accordance with law and the notice, and shall deliver to the purchaser a bill of sale for the personal property and a deed for any real property sold. The bill of sale or deed vests the interest or title of the person liable for the amount in the purchaser. The unsold portion of any property seized may be left at the place of sale at the risk of the person liable for the amount."]
  -- CA:11514@RTC11514.198749819
  | .ca11514 =>
    ["If upon the sale the moneys received exceed the total of all amounts, including interest, penalties, and costs due the state, the board shall return the excess to the person liable for the amounts and obtain that person’s receipt. If any person having an interest in or lien upon the property files with the board prior to the sale notice of his or her interest or lien, the board shall withhold any excess pending a determination of the rights of the respective parties thereto by a court of competent jurisdiction. If for any reason the receipt of the person liable for the amount is not available, the board shall deposit the excess moneys with the Treasurer, as trustee for the owner, subject to the order of the person liable for the amount, or that person’s heirs, successors, or assigns."]
  -- CA:30357@RTC30357.200389011
  | .ca30357 =>
    ["At any sale the board or its authorized agent shall sell the property in accordance with the law and the notice and shall deliver to the purchaser a bill of sale for the personal property and a deed for any real property sold. The bill of sale or deed vests title in the purchaser. The unsold portion of any property seized may be left at the place of sale at the risk of the taxpayer."]
  -- CA:30358@RTC30358.200389011
  | .ca30358 =>
    ["If upon any sale the moneys received exceed the amount due to the state from the taxpayer, the board shall return the excess to the taxpayer and obtain his or her receipt. If any person having an interest in or lien upon the property files with the board prior to the sale notice of his or her interest or lien, the board shall withhold payment of any excess pending a determination of the rights of the respective parties to the excess moneys by a court of competent jurisdiction. If for any reason the receipt of the taxpayer is not available, the board shall deposit the excess moneys with the Controller, as trustee for the taxpayer, his or her heirs, successors, or assigns."]
  -- CA:32373@RTC32373.1982497170
  | .ca32373 =>
    ["At the sale the property shall be sold by the board or by its authorized agent in accordance with law and the notice, and the board shall deliver to the purchaser a bill of sale for the personal property and a deed for any real property sold. The bill of sale or deed vests title in the purchaser. The unsold portion of any property seized may be left at the place of sale at the risk of the taxpayer."]
  -- CA:32374@RTC32374.199686017
  | .ca32374 =>
    ["If upon the sale the moneys received exceed the amount of all license taxes, penalties, and costs due the state from the taxpayer, the board shall return the excess to him or her and obtain his or her receipt. If any person having an interest in or lien upon the property files with the board prior to the sale notice of his or her interest, the board shall withhold any excess pending a determination of the rights of the respective parties to the property by a court of competent jurisdiction. If for any reason the receipt of the taxpayer is not available, the board shall deposit the excess moneys with the Controller, as trustee for the owner, subject to the order of the taxpayer, his or her heirs, successors, or assigns."]
  -- CA:38553@RTC38553.1976176
  | .ca38553 =>
    ["At the sale the board shall sell the property in accordance with law and the notice and shall deliver to the purchaser a bill of sale for the personal property and a deed for any real property sold. The bill of sale or deed vests the interest or title of the person liable for the amount in the purchaser. The unsold portion of any property seized may be left at the place of sale at the risk of the person liable for the amount."]
  -- CA:38554@RTC38554.199686018
  | .ca38554 =>
    ["If upon the sale the moneys received exceed the total of all amounts, including interest, penalties, and costs due the state, the board shall return the excess to the person liable for the amounts and obtain his or her receipt. If any person having an interest in or lien upon the property files with the board prior to the sale notice of his or her interest or lien, the board shall withhold any excess pending a determination of the rights of the respective parties to the excess moneys by a court of competent jurisdiction. If for any reason the receipt of the person liable for the amount is not available, the board shall deposit the excess moneys with the Controller, as trustee for the owner, subject to the order of the person liable for the amount, his or her heirs, successors, or assigns."]
  -- CA:43433@RTC43433.19886521
  | .ca43433 =>
    ["At the sale the property shall be sold by the board, or by its authorized agent, in accordance with law and the notice, and the board shall deliver to the purchaser a bill of sale for the personal property and a deed for any real property sold. The bill of sale or deed vests title in the purchaser. The unsold portion of any property seized may be left at the place of sale at the risk of the taxpayer."]
  -- CA:43434@RTC43434.199686019
  | .ca43434 =>
    ["If upon the sale the moneys received exceed the amount of all taxes, penalties, and costs due the state from the taxpayer, the board shall return the excess to him or her and obtain his or her receipt. If any person having an interest in or lien upon the property files with the board prior to the sale notice of his or her interest, the board shall withhold any excess pending a determination of the rights of the respective parties to the excess moneys by a court of competent jurisdiction. If for any reason the receipt of the taxpayer is not available, the board shall deposit the excess moneys with the Controller, as trustee for the owner, subject to the order of the taxpayer, his or her heirs, successors, or assigns."]
  -- CA:45553@RTC45553.19886522
  | .ca45553 =>
    ["At the sale the property shall be sold by the board, or by its authorized agent, in accordance with law and the notice, and the board shall deliver to the purchaser a bill of sale for the personal property and a deed for any real property sold. The bill of sale or deed vests title in the purchaser. The unsold portion of any property seized may be left at the place of sale at the risk of the fee payer."]
  -- CA:45554@RTC45554.199686020
  | .ca45554 =>
    ["If, after the sale, the money received exceeds the amount of all fees, penalties, and costs due the state from the fee payer, the board shall return the excess to him or her and obtain his or her receipt. If any persons having an interest in or lien upon the property files with the board prior to the sale notice of his or her interest, the board shall withhold any excess pending a determination of the rights of the respective parties to the excess moneys by a court of competent jurisdiction. If the receipt of the fee payer is not available, the board shall deposit the excess moneys with the Controller, as trustee for the owner, subject to the order of the fee payer, his or her heirs, successors, or assigns."]
  -- CA:46443@RTC46443.19913006
  | .ca46443 =>
    ["At the sale, the property shall be sold by the board, or by its authorized agent, in accordance with law and the notice, and the board shall deliver to the purchaser a bill of sale for the personal property and a deed for any real property sold. The bill of sale or deed vests title in the purchaser subject to a right of redemption as prescribed in the Code of Civil Procedure upon sales of real property on execution. The unsold portion of any property seized may be left at the place of sale at the risk of the feepayer."]
  -- CA:46444@RTC46444.199686021
  | .ca46444 =>
    ["If, upon the sale, the moneys received exceed the amount of all fees, penalties, and costs due the state from the feepayer, the board shall return the excess to him or her and obtain his or her receipt. If any person having an interest in or lien upon the property files with the board prior to the sale notice of his or her interest, the board shall withhold any excess pending a determination of the rights of the respective parties to the excess moneys by a court of competent jurisdiction. If for any reason the receipt of the feepayer is not available, the board shall deposit the excess moneys with the Controller, as trustee for the owner, subject to the order of the feepayer, his or her heirs, successors, or assigns."]
  -- CA:50130@RTC50130.198914426
  | .ca50130 =>
    ["At a sale conducted pursuant to this article the board, or its authorized agent, shall sell the property, in accordance with all applicable provisions of law and the notice specified in Section 50129, and the board shall deliver to the purchaser a bill of sale for the personal property and a deed for any real property sold. The bill of sale or deed vests title in the purchaser. The unsold portion of any property seized may be left at the place of sale at the risk of the fee payer."]
  -- CA:50131@RTC50131.199686022
  | .ca50131 =>
    ["If, after a sale conducted pursuant to this article, the money received exceeds the amount of all fees, interest, penalties, and costs due the state from the fee payer, the board shall return the excess to the fee payer and obtain the fee payer’s receipt. If any persons having an interest in or lien upon the property files with the board prior to the sale notice of the person’s interest, the board shall withhold any excess pending a determination of the rights of the respective parties to the excess moneys by a court of competent jurisdiction. If the receipt of the fee payer is not available, the board shall deposit the excess moneys with the Controller, as trustee for the owner, subject to the order of the fee payer, and the fee payer’s heirs, successors, or assigns."]
  -- CA:55183@RTC55183.19924071
  | .ca55183 =>
    ["At the sale, the property shall be sold by the board, or by its authorized agent, in accordance with law and notice, and the board shall deliver to the purchaser a bill of sale for the personal property and a deed for any real property sold. The bill of sale or deed vests title in the purchaser. The unsold portion of any property seized may be left at the place of sale at the risk of the feepayer."]
  -- CA:55184@RTC55184.199686023
  | .ca55184 =>
    ["If, after the sale, the money received exceeds the amount of all fees, penalties, and costs due the state from the feepayer, the board shall return the excess to him or her and obtain his or her receipt. If any persons having an interest in or lien upon the property files with the board prior to the sale notice of his or her interest, the board shall withhold any excess pending a determination of the rights of the respective parties to the excess moneys by a court of competent jurisdiction. If the receipt of the feepayer is not available, the board shall deposit the excess moneys with the Controller, as trustee for the owner, subject to the order of the feepayer, his or her heirs, successors, or assigns."]
  -- CA:60463@RTC60463.199491217
  | .ca60463 =>
    ["At any sale the board or its authorized agent shall sell the property in accordance with the law and the notice and shall deliver to the purchaser a bill of sale for the personal property and a deed for any real property sold. The bill of sale or deed vests title in the purchaser. The unsold portion of any property seized may be left at the place of sale at the risk of the taxpayer."]
  -- CA:60464@RTC60464.199686024
  | .ca60464 =>
    ["If upon any sale the moneys received exceed the amount due to the state from the taxpayer, the board shall return the excess to the taxpayer and obtain his or her receipt. If any person having an interest in or lien upon the property files with the board prior to the sale notice of his or her interest or lien, the board shall withhold payment of any excess pending a determination of the rights of the respective parties to the excess moneys by a court of competent jurisdiction. If for any reason the receipt of the taxpayer is not available, the board shall deposit the excess moneys with the Controller, as trustee for the taxpayer, his or her heirs, successors, or assigns."]
  -- CA:7894@RTC7894.194137
  | .ca7894 =>
    ["The Controller may bid at the sale."]
  -- CA:7893@RTC7893.2000105320
  | .ca7893 =>
    ["At the sale the Controller or his or her authorized agent shall sell the property in accordance with law and the notice and shall deliver to the purchaser a bill of sale for the personal property and a deed for any real property sold. The bill of sale or deed vests title in the purchaser. The unsold portion of any property seized may be left at the place of sale at the risk of the supplier."]
  -- CA:7895@RTC7895.2000105321
  | .ca7895 =>
    ["If upon the sale the moneys received exceed the amount of all taxes, penalties, interest, and costs due the state from the supplier, the Controller shall return the excess to the supplier and obtain a receipt. If for any reason the receipt of the supplier is not available, the Controller shall deposit the excess moneys in an unclaimed property account, in trust for the supplier, subject to the order of the supplier, the supplier’s heirs, successors, or assigns."]
  -- CA:9013@RTC9013.19572129
  | .ca9013 =>
    ["At any sale the board or its authorized agent shall sell the property in accordance with the law and the notice and shall deliver to the purchaser a bill of sale for the personal property and a deed for any real property sold. The bill of sale or deed vests title in the purchaser. The unsold portion of any property seized may be left at the place of sale at the risk of the user."]
  -- CA:9014@RTC9014.199686016
  | .ca9014 =>
    ["If upon any sale the moneys received exceed the amount due to the state from the user, the board shall return the excess to the user and obtain his or her receipt. If any person having an interest in or lien upon the property files with the board prior to the sale notice of his or her interest or lien, the board shall withhold payment of any excess pending a determination of the rights of the respective parties thereto by a court of competent jurisdiction. If for any reason the receipt of the user is not available, the board shall deposit the excess moneys with the Controller, as trustee for the user, subject to the order of the user, his or her heirs, successors, or assigns."]
  -- CA:6798@RTC6798.194136
  | .ca6798 =>
    ["At the sale the board shall sell the property in accordance with law and the notice and shall deliver to the purchaser a bill of sale for the personal property and a deed for any real property sold. The bill of sale or deed vests the interest or title of the person liable for the amount in the purchaser. The unsold portion of any property seized may be left at the place of sale at the risk of the person liable for the amount."]
  -- CA:6799@RTC6799.199686014
  | .ca6799 =>
    ["If upon the sale the moneys received exceed the total of all amounts, including interest, penalties, and costs due the state, the board shall return the excess to the person liable for the amounts and obtain his or her receipt. If any person having an interest in or lien upon the property files with the board prior to the sale notice of his or her interest or lien, the board shall withhold any excess pending a determination of the rights of the respective parties to the excess moneys by a court of competent jurisdiction. If for any reason the receipt of the person liable for the amount is not available, the board shall deposit the excess moneys with the Controller, as trustee for the owner, subject to the order of the person liable for the amount, his or her heirs, successors, or assigns."]
  -- CA:19263@RTC19263.199760531
  | .ca19263 =>
    ["At any sale authorized by Section 19262, the property shall be sold by the Franchise Tax Board or its duly authorized agent in accordance with law and the notice of sale, and the Franchise Tax Board shall deliver to the purchaser a bill of sale for the property so sold and the bill of sale shall vest title in the purchaser. The unsold portion of any property so seized may be left at the place of sale at the risk of the taxpayer. If, upon any sale, the moneys so received exceed the amount of all taxes, interest, penalties and costs due the state from the taxpayer, any excess shall be returned to the taxpayer and a receipt therefor obtained. However, if any person having an interest in or lien upon the property has filed with the Franchise Tax Board prior to any sale notice of the interest or lien, the Franchise Tax Board shall withhold any excess pending a determination of the rights of the respective parties thereto by a court of competent jurisdiction.",
    "If, for any reason, the receipt of the taxpayer is not available, the Franchise Tax Board shall deposit the excess moneys with the Treasurer, as trustee for the owner, subject to the order of the taxpayer or his or her trust or estate, or in the case of a corporation, its successor through reorganization, merger, or consolidation, or its stockholders upon dissolution."]
  -- CA:7931@RTC7931.2000105322
  | .ca7931 =>
    ["Whenever the state acquires any real or personal property seized and sold for delinquent taxes of the supplier, the Controller may, with the consent of the Department of General Services, sell the property or any part thereof at private sale or at public auction."]
  -- CA:7932@RTC7932.194137
  | .ca7932 =>
    ["He may advertise the sale by one publication, at least 10 days before the date set for the sale, in a newspaper of general circulation in the county in which the property to be sold is situated. If there is no newspaper of general circulation in the county, publication may be made by posting notice in three public places in the county 10 days prior to the date of sale."]
  -- CA:7933@RTC7933.194137
  | .ca7933 =>
    ["The Controller or his authorized representative shall conduct the sale, and he may reject any or all bids at the sale."]
  -- CA:7934@RTC7934.2000105323
  | .ca7934 =>
    ["The Controller shall distribute the proceeds of the sale in the following order:",
    "(a) The payment of all expenses of the sale.",
    "(b) The payment of all amounts due from the supplier under this part.",
    "(c) The remainder to the General Fund of the state."]
  -- CA:7935@RTC7935.1943874
  | .ca7935 =>
    ["At the sale the Controller shall deliver to the purchaser a bill of sale for any personal property and a deed for any real property sold. The bill of sale or deed vests title in the purchaser free from any existing lien for amounts due under this part."]
  -- CA:19265.5@RTC19265.5.2022513
  | .ca19265x5 =>
    ["(a) Notwithstanding Section 18670 or 18671, payments authorized pursuant to Section 8161 of the Welfare and Institutions Code shall not be subject to withholding or levy for liabilities due under Section 10878, Part 10 (commencing with Section 17001), Part 11 (commencing with Section 23001), or this part.",
    "(b) This section shall remain in effect only until January 1, 2027, and as of that date is repealed."]
  -- CA:30206@RTC30206.202449934
  | .ca30206 =>
    ["The department shall give the person written notice of its determination. The notice shall be served in one of the following manners:",
    "(a) By placing the notice in a sealed envelope, with postage paid, addressed to the person at their address as it appears in the records of the department. Service made pursuant to this subdivision shall be deemed complete at the time of deposit of the notice in the United States Post Office, or a mailbox, sub-post office, substation, or mail chute, or other facility regularly maintained or provided by the United States Postal Service, without extension of time for any reason.",
    "(b) By personally delivering the notice to the person to be served. Service made pursuant to this subdivision shall be deemed complete at the time of such delivery. Personal service to a corporation may be made by delivery of a notice to any person designated in the Code of Civil Procedure to be served for the corporation with summons and complaint in a civil action.",
    "(c) (1) By delivering the notice electronically via secure transmission when either of the following applies:",
    "(A) The taxpayer requests the notice of determination to be sent electronically via secure transmission.",
    "(B) The department has evidence that the taxpayer no longer receives mail at the address of record and has previously provided an address for electronic mail.",
    "(2) Service provided pursuant to paragraph (1) shall be deemed complete at the time the department electronically transmits the notice via the taxpayer’s secure web portal, without extension of time for any reason."]
  -- CA:38416@RTC38416.202449955
  | .ca38416 =>
    ["The department shall give to the person written notice of its determination. The notice shall be served in one of the following manners:",
    "(a) By placing the notice in a sealed envelope, with postage paid, addressed to the person at their address as it appears in the records of the department. Service made pursuant to this subdivision shall be deemed complete at the time of the deposit of the notice in the United States Post Office, or a mailbox, sub-post office, substation, or mail chute, or other facility regularly maintained or provided by the United States Postal Service, without extension of time for any reason.",
    "(b) By personally delivering the notice to the person to be served. Service made pursuant to this subdivision is complete at the time of delivery. Personal service to a corporation may be made by delivery of a notice to any person designated in the Code of Civil Procedure to be served for the corporation with summons and complaint in a civil action.",
    "(c) (1) By delivering the notice electronically via secure transmission when either of the following applies:",
    "(A) The taxpayer requests the notice of determination to be sent electronically via secure transmission.",
    "(B) The department has evidence that the taxpayer no longer receives mail at the address of record and has previously provided an address for electronic mail.",
    "(2) Service provided pursuant to paragraph (1) shall be deemed complete at the time the department electronically transmits the notice via the taxpayer’s secure web portal, without extension of time for any reason."]
  -- CA:40076@RTC40076.202449965
  | .ca40076 =>
    ["The department shall give to the electric utility or person consuming electrical energy written notice of its determination. The notice shall be served in one of the following manners:",
    "(a) By placing the notice in a sealed envelope with postage paid addressed to the electric utility or person consuming electrical energy at their address as it appears in the records of the department. Service made pursuant to this subdivision shall be deemed complete at the time of the deposit of the notice in the United States Post Office, or a mailbox, sub-post office, substation, or mail chute, or other facility regularly maintained or provided by the United States Postal Service, without extension of time for any reason.",
    "(b) By personally delivering the notice to the person to be served. Service made pursuant to this subdivision shall be deemed complete at the time of such delivery. Personal service to a corporation may be made by delivery of a notice to any person designated in the Code of Civil Procedure to be served for the corporation with summons and complaint in a civil action.",
    "(c) (1) By delivering the notice electronically via secure transmission when either of the following applies:",
    "(A) The feepayer requests the notice of determination to be sent electronically via secure transmission.",
    "(B) The department has evidence that the feepayer no longer receives mail at the address of record and has previously provided an address for electronic mail.",
    "(2) Service provided pursuant to paragraph (1) shall be deemed complete at the time the department electronically transmits the notice via the feepayer’s secure web portal, without extension of time for any reason."]
  -- CA:41075@RTC41075.202449971
  | .ca41075 =>
    ["The department shall give to the service supplier, seller, or service user written notice of its determination. The notice shall be served in one of the following manners:",
    "(a) By placing the notice in a sealed envelope with postage paid addressed to the service supplier, seller, or service user at the service supplier’s, seller’s, or service user’s address as it appears in the records of the department. Service made pursuant to this subdivision shall be deemed complete at the time of the deposit of the notice in the United States Post Office or facility regularly maintained or provided by the United States Postal Service, without extension of time for any reason.",
    "(b) By personally delivering the notice to the person to be served. Service made pursuant to this subdivision shall be deemed complete at the time of such delivery. Personal service to a corporation may be made by delivery of a notice to any person designated in the Code of Civil Procedure to be served for the corporation with summons and complaint in a civil action.",
    "(c) (1) By delivering the notice electronically via secure transmission when either of the following applies:",
    "(A) The feepayer requests the notice of determination to be sent electronically via secure transmission.",
    "(B) The department has evidence that the feepayer no longer receives mail at the address of record and has previously provided an address for electronic mail.",
    "(2) Service provided pursuant to paragraph (1) shall be deemed complete at the time the department electronically transmits the notice via the feepayer’s secure web portal, without extension of time for any reason."]
  -- CA:46202@RTC46202.202449996
  | .ca46202 =>
    ["The department shall give to the feepayer written notice of its determination. The notice shall be served in one of the following manners:",
    "(a) By placing the notice in a sealed envelope, with postage paid, addressed to the feepayer at their address as it appears in the records of the department. Service made pursuant to this subdivision shall be deemed complete at the time of the deposit of the notice in a United States Post Office, or a mailbox, sub-post office, substation, or mail chute, or other facility regularly maintained or provided by the United States Postal Service without extension of time for any reason.",
    "(b) By personally delivering the notice to the person to be served. Service made pursuant to this subdivision shall be deemed complete at the time of delivery. Personal service to a corporation may be made by delivery of a notice to any person designated in the Code of Civil Procedure to be served for the corporation with summons and complaint in a civil action.",
    "(c) (1) By delivering the notice electronically via secure transmission when either of the following applies:",
    "(A) The feepayer requests the notice of determination to be sent electronically via secure transmission.",
    "(B) The department has evidence that the feepayer no longer receives mail at the address of record and has previously provided an address for electronic mail.",
    "(2) Service provided pursuant to paragraph (1) shall be deemed complete at the time the department electronically transmits the notice via the feepayer’s secure web portal, without extension of time for any reason."]
  -- CA:60311@RTC60311.2024499119
  | .ca60311 =>
    ["The department shall give the person written notice of its determination. The notice shall be served in one of the following manners:",
    "(a) By placing the notice in a sealed envelope, with postage paid, addressed to the person at that person’s address as it appears in the records of the department. Service made pursuant to this subdivision shall be deemed complete at the time of the deposit of the notice in the United States Post Office, or a mailbox, sub-post office, substation, or mail chute, or other facility maintained or provided by the United States Postal Service, without extension of time for any reason.",
    "(b) By personally delivering the notice to the person to be served. Service made pursuant to this subdivision shall be deemed complete at the time of that delivery. Personal service to a corporation may be made by delivery of a notice to any person designated in the Code of Civil Procedure to be served for the corporation with summons and complaint in a civil action.",
    "(c) (1) By delivering the notice electronically via secure transmission when either of the following applies:",
    "(A) The taxpayer requests the notice of determination to be sent electronically via secure transmission.",
    "(B) The department has evidence that the taxpayer no longer receives mail at the address of record and has previously provided an address for electronic mail.",
    "(2) Service provided pursuant to paragraph (1) shall be deemed complete at the time the department electronically transmits the notice via the taxpayer’s secure web portal, without extension of time for any reason."]
  -- CA:7671@RTC7671.202449917
  | .ca7671 =>
    ["The department shall give the supplier written notice of its determination. The notice shall be served in one of the following manners:",
    "(a) By placing the notice in a sealed envelope, with postage paid, addressed to the supplier at the supplier’s address as it appears in the records of the department. Service made pursuant to this subdivision shall be deemed complete at the time of the deposit of the notice in the United States Post Office, or a mailbox, sub-post office, substation, or mail chute, or other facility maintained or provided by the United States Postal Service, without extension of time for any reason.",
    "(b) By personally delivering the notice to the person to be served. Service made pursuant to this subdivision shall be deemed complete at the time of that delivery. Personal service to a corporation may be made by delivery of a notice to any person designated in the Code of Civil Procedure to be served for the corporation with summons and complaint in a civil action.",
    "(c) (1) By delivering the notice electronically via secure transmission when either of the following applies:",
    "(A) The taxpayer requests the notice of determination to be sent electronically via secure transmission.",
    "(B) The department has evidence that the taxpayer no longer receives mail at the address of record and has previously provided an address for electronic mail.",
    "(2) Service provided pursuant to paragraph (1) shall be deemed complete at the time the department electronically transmits the notice via the taxpayer’s secure web portal, without extension of time for any reason."]
  -- CA:8781@RTC8781.202449922
  | .ca8781 =>
    ["The department shall give the user written notice of its determination. The notice shall be served in one of the following manners:",
    "(a) By placing the notice in a sealed envelope, with postage paid, addressed to the user at their address as it appears in the records of the department. Service made pursuant to this subdivision shall be deemed complete at the time of the deposit of the notice in the United States Post Office, or a mailbox, sub-post office, substation, or mail chute, or other facility maintained or provided by the United States Postal Service, without extension of time for any reason.",
    "(b) By personally delivering the notice to the person to be served. Service made pursuant to this subdivision shall be deemed complete at the time of such delivery. Personal service to a corporation may be made by delivery of a notice to any person designated in the Code of Civil Procedure to be served for the corporation with summons and complaint in a civil action.",
    "(c) (1) By delivering the notice electronically via secure transmission when either of the following applies:",
    "(A) The taxpayer requests the notice of determination to be sent electronically via secure transmission.",
    "(B) The department has evidence that the taxpayer no longer receives mail at the address of record and has previously provided an address for electronic mail.",
    "(2) Service provided pursuant to paragraph (1) shall be deemed complete at the time the department electronically transmits the notice via the taxpayer’s secure web portal, without extension of time for any reason."]
  -- CA:6486@RTC6486.20244992
  | .ca6486 =>
    ["The department shall give to the retailer or person storing, using, or consuming tangible personal property written notice of its determination. The notice shall be served in one of the following manners:",
    "(a) By placing the notice in a sealed envelope, with postage paid, addressed to the retailer or person storing, using, or consuming tangible personal property at their address as it appears in the records of the department. Service made pursuant to this subdivision shall be deemed complete at the time of the deposit of the notice in the United States Post Office, or a mailbox, sub-post office, substation, or mail chute, or other facility regularly maintained or provided by the United States Postal Service, without extension of time for any reason.",
    "(b) By personally delivering the notice to the person to be served. Service made pursuant to this subdivision is complete at the time of delivery. Personal service to a corporation may be made by delivery of a notice to any person designated in the Code of Civil Procedure to be served for the corporation with summons and complaint in a civil action.",
    "(c) (1) By delivering the notice electronically via secure transmission when either of the following applies:",
    "(A) The taxpayer requests the notice of determination to be sent electronically via secure transmission.",
    "(B) The department has evidence that the taxpayer no longer receives mail at the address of record and has previously provided an address for electronic mail.",
    "(2) Service provided pursuant to paragraph (1) shall be deemed complete at the time the department electronically transmits the notice via the taxpayer’s secure web portal, without extension of time for any reason."]
  -- CA:30365@RTC30365.19591040
  | .ca30365 =>
    ["Within 30 days after disallowing any claim in whole or in part, the board shall serve written notice of its action on the claimant in the manner prescribed for the service of a notice of a deficiency determination."]
  -- CA:32404@RTC32404.19551842
  | .ca32404 =>
    ["Within 30 days after disallowing any claim in whole or in part, the board shall serve written notice of its action on the claimant, such service to be made as provided by Section 32271."]
  -- CA:38605@RTC38605.1976176
  | .ca38605 =>
    ["Within 30 days after disallowing any claim in whole or in part the board shall serve notice of its action on the claimant in the manner prescribed for service of notice of a deficiency determination."]
  -- CA:40115@RTC40115.1974991
  | .ca40115 =>
    ["Within 30 days after disallowing any claim in whole or in part the board shall give notice of its action to the claimant in the manner prescribed for service of notice of a deficiency determination."]
  -- CA:41104@RTC41104.2021432104
  | .ca41104 =>
    ["Within 30 days after disallowing any claim in whole or in part the department shall give notice of its action to the claimant in the manner prescribed for service of notice of a deficiency determination."]
  -- CA:43454@RTC43454.19817563
  | .ca43454 =>
    ["Within 30 days after disallowing any claim, in whole or in part, the board shall serve written notice of its action on the claimant, such service to be made as provided by Section 43201."]
  -- CA:45654@RTC45654.198713196
  | .ca45654 =>
    ["Within 30 days after disallowing any claim, in whole or in part, the board shall serve written notice of its action on the claimant pursuant to Section 45201."]
  -- CA:46505@RTC46505.19913006
  | .ca46505 =>
    ["Within 30 days after disallowing any claim, in whole or in part, the board shall serve written notice of its action on the claimant, the service to be made as provided by Section 46202."]
  -- CA:50142@RTC50142.198914426
  | .ca50142 =>
    ["Within 30 days after disallowing any claim, in whole or in part, the board shall serve written notice of its action on the claimant pursuant to Section 50113."]
  -- CA:55224@RTC55224.19924071
  | .ca55224 =>
    ["Within 30 days after disallowing any claim, in whole or in part, the board shall serve written notice of its action on the claimant pursuant to Section 55061."]
  -- CA:6906@RTC6906.194136
  | .ca6906 =>
    ["Within 30 days after disallowing any claim in whole or in part the board shall serve notice of its action on the claimant in the manner prescribed for service of notice of a deficiency determination."]
  -- CA:32306@RTC32306.202449950
  | .ca32306 =>
    ["Any notice required by this section shall be served in the same manner as prescribed for service of notice by Section 32271."]
  -- CA:43307@RTC43307.202449984
  | .ca43307 =>
    ["Any notice required by this article shall be served in the same manner as prescribed for service of notice by Section 43201 or 43201.01."]
  -- CA:45307@RTC45307.202449992
  | .ca45307 =>
    ["Any notice required by this article shall be served in the same manner as prescribed for service of notice by Section 43201."]
  -- CA:46357@RTC46357.2024499102
  | .ca46357 =>
    ["Any notice required by this article shall be served in the same manner as prescribed for service of notice by Section 46202."]
  -- CA:50120@RTC50120.2024499108
  | .ca50120 =>
    ["Any notice required by this article shall be served in the same manner as prescribed for service of notice by Section 50113."]
  -- CA:55087@RTC55087.2024499115
  | .ca55087 =>
    ["Any notice required by this article shall be served in the same manner as prescribed for service of notice by subdivision (d) of Section 55061."]
  -- CA:7707@RTC7707.2000105312
  | .ca7707 =>
    ["Any notice required by this article shall be given in the manner prescribed in Section 7671 for giving notice of a deficiency determination."]
  -- CA:6515@RTC6515.202449910
  | .ca6515 =>
    ["Promptly after making its determination, the department shall give to the person written notice of the estimate, determination, and penalty, the notice to be served in the manner prescribed for service of notice of a deficiency determination."]
  -- CA:6539@RTC6539.202449911
  | .ca6539 =>
    ["Any notice required by this article shall be served in the manner prescribed for service of notice of a deficiency determination."]
  -- CA:6566@RTC6566.202449912
  | .ca6566 =>
    ["Any notice required by this article shall be served in the manner prescribed for service of notice of a deficiency determination."]
  -- CA:30207@RTC30207.202449935
  | .ca30207 =>
    ["Except in the case of fraud, intent to evade the tax, or failure to make a report or return, every notice of a deficiency determination shall be served within three years after the 25th day of the month following the month for which the amount should have been paid or the report or return was due, or within three years after the report or return was filed, whichever period expires later. In the case of failure to make a report or return, the notice of determination shall be served within eight years after the date the report or return was due."]
  -- CA:32272@RTC32272.202449946
  | .ca32272 =>
    ["Except in the case of a fraud, intent to evade this part or authorized rules and regulations, or failure to make a return, every notice of a determination of an additional amount due shall be served within three years after the date when the amount should have been paid or the return was due, or within three years after the return was filed, whichever period expires later. In the case of failure to make a return, the notice of determination shall be served within eight years after the date the return was due."]
  -- CA:38417@RTC38417.202449956
  | .ca38417 =>
    ["Except in the case of fraud, intent to evade this part or authorized rules and regulations, or failure to make a return, every notice of a deficiency determination shall be served within three years after the last day of the calendar month following the quarterly period for which the amount is proposed to be determined or within three years after the return is filed, whichever period expires the later. In the case of failure to make a return, every notice of determination shall be served within eight years after the last day of the calendar month following the quarterly period for which the amount is proposed to be determined."]
  -- CA:40077@RTC40077.202449966
  | .ca40077 =>
    ["Except in the case of fraud, intent to evade this part or authorized rules and regulations, or failure to make a return every notice of a deficiency determination shall be served within three years after the last day of the calendar month following the quarterly period for which the amount is proposed to be determined or within three years after the return is filed, whichever period expires the later. In the case of failure to make a return, every notice of determination shall be served within eight years after the last day of the calendar month following the quarterly period for which the amount is proposed to be determined."]
  -- CA:41076@RTC41076.202449972
  | .ca41076 =>
    ["Except in the case of fraud, intent to evade this part or authorized rules and regulations, or failure to make a return, every notice of a deficiency determination shall be served within three years after the last day of the second calendar month following the reporting period for which the amount is proposed to be determined or within three years after the return is filed, whichever period expires the later. In the case of failure to make a return, every notice of determination shall be served within eight years after the last day of the second calendar month following the reporting period for which the amount is proposed to be determined."]
  -- CA:43202@RTC43202.20266214
  | .ca43202 =>
    ["(a) Except in the case of fraud or intent to evade this part or authorized rules and regulations as set forth in subdivision (c) of Section 43201, willful or knowing provision of incorrect information or withholding of information as set forth in subdivision (c) of Section 43201.01, or failure to make a return, every notice of a determination of an additional amount due shall be served within three years after the date when the amount should have been paid or the return was due, or within three years after the return was filed, whichever period expires later. In the case of failure to make a return, the notice of determination shall be served within eight years after the date the report or return was due.",
    "(b) The limitation specified in subdivision (a) shall not apply to a liability for the fees described in subdivision (c) of Section 25205.25 of the Health and Safety Code that is proposed to be determined with respect to a taxpayer if a notice of determination for the fee imposed pursuant to Section 25205.2 of the Health and Safety Code has been given pursuant to Section 43201 or 43350 for the same period and site, or with respect to a taxpayer that has paid the fee imposed by Section 25205.2 of the Health and Safety Code for the same period and site. The notice of determination with respect to the fees described in subdivision (c) of Section 25205.25 of the Health and Safety Code shall be given within 90 days from the date of final action of the California Department of Tax and Fee Administration or final judicial action, whichever is later, concerning liability for the fee imposed pursuant to Section 25205.2 of the Health and Safety Code.",
    "(c) The limitation specified in subdivision (a) shall not apply to a liability for the fee imposed pursuant to Section 25205.2 of the Health and Safety Code that is proposed to be determined with respect to a taxpayer if a notice of determination for the fees described in subdivision (c) of Section 25205.25 of the Health and Safety Code has been given pursuant to Section 43201 or 43350 for the same period and site, or with respect to a taxpayer that has paid the fees described in subdivision (c) of Section 25205.25 of the Health and Safety Code for the same period and site. The notice of determination with respect to the fee imposed pursuant to Section 25205.2 of the Health and Safety Code shall be given within 90 days from the date of final action of the California Department of Tax and Fee Administration or final judicial action, whichever is later, concerning liability for the fees described in subdivision (c) of Section 25205.25 of the Health and Safety Code."]
  -- CA:45202@RTC45202.202449990
  | .ca45202 =>
    ["Except in the case of fraud, intent to evade this part or rules and regulations adopted under this part, or failure to make a report or return, every notice of a determination of an additional amount due shall be served within three years after the date when the amount was required to have been paid or the report or return was due, or within three years after the report or return was filed, whichever period expires later. In the case of failure to make a report or return, the notice of determination shall be served within eight years after the date the report or return was due."]
  -- CA:46203@RTC46203.202449997
  | .ca46203 =>
    ["Except in the case of fraud, intent to evade this part or regulations adopted pursuant thereto, or failure to make a return, every notice of deficiency determination shall be served within three years after the 25th day of the month following the period for which the return was due or within three years after the return was filed, whichever period expires later. In the case of failure to make a return, the notice of determination shall be served within eight years after the date the return was due."]
  -- CA:50113.1@RTC50113.1.2024499106
  | .ca50113x1 =>
    ["Except in the case of fraud, intent to evade this part, or rules and regulations adopted pursuant to this part, or failure to make a report or return, every notice of a determination of an additional amount due shall be served within three years after the date when the amount was required to have been paid or the report or return was due, or within three years after the report or return was filed, whichever period expires later. In the case of failure to make a report or return, the notice of determination shall be served within eight years after the date the report or return was due."]
  -- CA:55062@RTC55062.2024499112
  | .ca55062 =>
    ["Except in the case of fraud, intent to evade this part, authorized rules and regulations, or failure to make a return, every notice of a determination of an additional amount due shall be served within three years after the date when the amount should have been paid or the return was due, or within three years after the return was filed, whichever period expires later. In the case of failure to make a return, the notice of determination shall be served within eight years after the date the return was due."]
  -- CA:60315@RTC60315.2024499120
  | .ca60315 =>
    ["Except in the case of fraud, intent to evade this part or authorized rules and regulations, or failure to make a return, every notice of a deficiency determination shall be served to the person within three years after the last day of the calendar month following the reporting period for which the amount is proposed to be determined or within three years after the return is filed, whichever period expires later. In the case of a failure to make a return, the notice of determination shall be served within eight years after the date the return was due."]
  -- CA:7675@RTC7675.202449918
  | .ca7675 =>
    ["Except in the case of fraud, intent to evade this part or authorized rules and regulations, or failure to make a return, every notice of a deficiency determination shall be given to the supplier within three years after the last day of the month following the monthly period for which the amount is proposed to be determined or within three years after the return is filed, whichever period expires the later. In the case of a failure to make a return the notice of determination shall be served within eight years after the date the return was due."]
  -- CA:8782@RTC8782.202449923
  | .ca8782 =>
    ["Except in the case of fraud, intent to evade the tax, or failure to make a return, every notice of a deficiency determination shall be served within three years after the last day of the calendar month following the period for which the return was due or within three years after the return is filed, whichever period expires later. If the user fails to make a return, the notice of determination shall be served within eight years after the last day of the month following the period for which the return was due."]
  -- CA:6487@RTC6487.20244993
  | .ca6487 =>
    ["(a) For taxpayers filing returns, other than a return filed pursuant to Section 6452.1, on other than an annual basis, except in the case of fraud, intent to evade this part or authorized rules and regulations, or failure to make a return, every notice of a deficiency determination shall be served within three years after the last day of the calendar month following the quarterly period for which the amount is proposed to be determined or within three years after the return is filed, whichever period expires the later. In the case of failure to make a return, every notice of determination shall be served within eight years after the last day of the calendar month following the quarterly period for which the amount is proposed to be determined.",
    "(b) For taxpayers filing returns on an annual basis, except in the case of fraud, intent to evade this part or authorized rules and regulations, or failure to make a return, every notice of a deficiency determination shall be served within three years after the last day of the calendar month following the one-year period for which the amount is proposed to be determined or within three years after the return is filed, whichever period expires the later. In the case of failure to make a return, every notice of determination shall be served within eight years after the last day of the calendar month following the one-year period for which the amount is proposed to be determined.",
    "(c) The limitation specified in this section does not apply in case of a sales tax proposed to be determined with respect to sales of property for the storage, use, or other consumption of which notice of a deficiency determination has been or is served pursuant to subdivision (a) or (b) or pursuant to Section 6486, 6515, or 6536. The limitation specified in this section does not apply in case of an amount of use tax proposed to be determined with respect to storage, use, or other consumption of property for the sale of which notice of a deficiency determination has been or is served pursuant to subdivision (a) or (b) or pursuant to Section 6486, 6515, or 6536."]
  -- CA:30208@RTC30208.202449937
  | .ca30208 =>
    ["If before the expiration of the time prescribed in Section 30207 for serving a notice of deficiency determination the taxpayer has consented in writing to the service of the notice after such time, the notice may be served at any time prior to the expiration of the period agreed upon. The period so agreed upon may be extended by subsequent agreements in writing made before the expiration of the period previously agreed upon."]
  -- CA:32273@RTC32273.202449948
  | .ca32273 =>
    ["If before the expiration of the time prescribed in Section 32272 for the serving of a notice of deficiency determination the taxpayer has consented in writing to the serving of the notice after such time, the notice may be served at any time prior to the expiration of the period agreed upon. The period so agreed upon may be extended by subsequent agreements in writing made before the expiration of the period previously agreed upon."]
  -- CA:38419@RTC38419.202449958
  | .ca38419 =>
    ["If before the expiration of the time prescribed in Section 38417 for serving a notice of deficiency determination the taxpayer has consented in writing to the service of the notice after such time, the notice may be served at any time prior to the expiration of the period agreed upon. The period so agreed upon may be extended by subsequent agreements in writing made before the expiration of the period previously agreed upon."]
  -- CA:40079@RTC40079.202449968
  | .ca40079 =>
    ["If, before the expiration of the time prescribed in Section 40077 for serving a notice of deficiency determination, the taxpayer has consented in writing to the service of the notice after such time, the notice may be served at any time prior to the expiration of the period agreed upon. The period so agreed upon may be extended by subsequent agreements in writing made before the expiration of the period previously agreed upon."]
  -- CA:41078@RTC41078.202449974
  | .ca41078 =>
    ["If before the expiration of the time prescribed in Section 41076 for serving a notice of deficiency determination, the taxpayer has consented in writing to service of the notice after that time, the notice may be served at any time prior to the expiration of the period agreed upon. The period so agreed upon may be extended by subsequent agreements in writing made before the expiration of the period previously agreed upon."]
  -- CA:43204@RTC43204.202449983
  | .ca43204 =>
    ["If before the expiration of the time prescribed in Section 43202 for serving a notice of deficiency determination the taxpayer has consented in writing to service of the notice after such time, the notice may be served at any time prior to the expiration of the period agreed upon. The period so agreed upon may be extended by subsequent agreements in writing made before the expiration of the period previously agreed upon."]
  -- CA:45203@RTC45203.202449991
  | .ca45203 =>
    ["If, before the expiration of the time prescribed in Section 45202 for serving a notice of deficiency determination, the fee payer has consented in writing to the service of the notice after that time, the notice may be served at any time prior to the expiration of the period agreed upon. The period agreed upon may be extended by subsequent agreements in writing made before the expiration of the period previously agreed upon."]
  -- CA:46205@RTC46205.202449999
  | .ca46205 =>
    ["If before the expiration of the time prescribed in Section 46203 for serving a notice of deficiency determination the feepayer has consented in writing to service of the notice after that time, the notice may be served at any time prior to the expiration of the period agreed upon. The period so agreed upon may be extended by subsequent agreements in writing made before the expiration of the period previously agreed upon."]
  -- CA:50113.2@RTC50113.2.2024499107
  | .ca50113x2 =>
    ["If, before the expiration of the time prescribed in Section 50113.1 for serving a notice of deficiency determination, the fee payer has consented in writing to service of the notice after that time, the notice may be served at any time prior to the expiration of the period agreed upon. The period agreed upon may be extended by subsequent agreements in writing made before the expiration of the period previously agreed upon."]
  -- CA:55064@RTC55064.2024499114
  | .ca55064 =>
    ["If before the expiration of the time prescribed in Section 55062 for serving a notice of deficiency determination the feepayer has consented in writing to service of the notice after that time, the notice may be served at any time prior to the expiration of the period agreed upon. The period so agreed upon may be extended by subsequent agreements in writing made before the expiration of the period previously agreed upon."]
  -- CA:60317@RTC60317.2024499122
  | .ca60317 =>
    ["If before the expiration of the time prescribed in Section 60315 for serving a notice of deficiency determination the taxpayer has consented in writing to service of the notice after that time, the notice may be served at any time prior to the expiration of the period agreed upon. The period so agreed upon may be extended by subsequent agreements in writing made before the expiration of the period previously agreed upon."]
  -- CA:7676@RTC7676.202449920
  | .ca7676 =>
    ["If, before the expiration of the time prescribed in Section 7675 for serving a notice of deficiency determination, the taxpayer has consented in writing to service of the notice after that time, the notice may be served at any time prior to the expiration of the period agreed upon. The period so agreed upon may be extended by subsequent agreements in writing made before the expiration of the period previously agreed upon."]
  -- CA:8783@RTC8783.202449925
  | .ca8783 =>
    ["If before the expiration of the time prescribed in Section 8782 for serving a notice of deficiency determination the taxpayer has consented in writing to the service of the notice after such time, the notice may be served at any time prior to the expiration of the period agreed upon. The period so agreed upon may be extended by subsequent agreements in writing made before the expiration of the period previously agreed upon."]
  -- CA:6488@RTC6488.20244999
  | .ca6488 =>
    ["If before the expiration of the time prescribed in Section 6487 for serving a notice of deficiency determination the taxpayer has consented in writing to service of the notice after such time, the notice may be served at any time prior to the expiration of the period agreed upon. The period so agreed upon may be extended by subsequent agreements in writing made before the expiration of the period previously agreed upon."]
end TaxLaw.StateProcedureAdvertisedAuctionLaw
