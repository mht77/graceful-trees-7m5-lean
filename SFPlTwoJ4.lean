import SFPlTwoJ3
import SFPlRd000
import SFPlRd001
import SFPlRd002
import SFPlRd003
import SFPlRd004
import SFPlRd005
import SFPlRd006
import SFPlRd011
import SFPlRd012
import SFPlRd014
import SFPlRd016
import SFPlRd017
import SFPlRd019
import SFPlRd021
import SFPlRd022
import SFPlRd023
import SFPlRd031
import SFPlRd034
import SFPlRd035
import SFPlRd039
import SFPlRd043
import SFPlRd048
import SFPlRd049
import SFPlRd056
import SFPlRd057
import SFPlRd060
import SFPlRd067
import SFPlRd068
import SFPlRd076
import SFPlRd080
import SFPlRd088
import SFPlRd090
import SFPlRd092
import SFPlRd094
import SFPlRd098
import SFPlRd102
import SFPlRd117
import SFPlRd125
import SFPlRd131
import SFPlRd134
import SFPlRd143
import SFPlRd150
import SFPlRd151
import SFPlRd153
import SFPlRd155
import SFPlRd156
import SFPlRd158
import SFPlRd161
import SFPlRd163
import SFPlRd165
import SFPlRd168
import SFPlRd170
import SFPlRd171
import SFPlRd173
import SFPlRd174
import SFPlRd176
import SFPlRd178
import SFPlRd180
import SFPlRd183
import SFPlRd187
import SFPlRd190
import SFPlRd193
import SFPlRd195
import SFPlRd196
import SFPlRd198
import SFPlRd201
import SFPlRd203
import SFPlRd205
import SFPlRd206
import SFPlRd208
import SFPlRd213
import SFPlRd215
import SFPlRd216
import SFPlRd217
import SFPlRd218
import SFPlRd219
import SFPlRd222
import SFPlRd223
import SFPlRd224
import SFPlRd225
import SFPlRd226
import SFPlRd228
import SFPlRd229
import SFPlRd230
import SFPlRd233
import SFPlRd234
import SFPlRd235
import SFPlRd236
import SFPlRd237
import SFPlRd239
import SFPlRd240
import SFPlRd241
import SFPlRd243
import SFPlRd244
import SFPlRd246
import SFPlRd248
import SFPlRd250
import SFPlRd251
import SFPlRd253
import SFPlRd255
import SFPlRd259
import SFPlRd261
import SFPlRd264
import SFPlRd269
import SFPlRd271
import SFPlRd272
import SFPlRd273
import SFPlRd274
import SFPlRd275
import SFPlRd279
import SFPlRd281
import SFPlRd282
import SFPlRd283
import SFPlRd288
import SFPlRd290
import SFPlRd291
import SFPlRd292
import SFPlRd294
import SFPlRd295
import SFPlRd296
import SFPlRd297
import SFPlRd299
import SFPlRd300
import SFPlRd301
import SFPlRd304
import SFPlRd305
import SFPlRd306
import SFPlRd308
import SFPlRd309
import SFPlRd311
import SFPlRd313
import SFPlRd315
import SFPlRd317
import SFPlRd323
import SFPlRd324
import SFPlRd325
import SFPlRd326
import SFPlRd328
import SFPlRd330
import SFPlRd331
import SFPlRd332
import SFPlRd334
import SFPlRd335
import SFPlRd337
import SFPlRd339
import SFPlRd340
import SFPlRd341
import SFPlRd343
import SFPlRd345
import SFPlRd349
import SFPlRd356
import SFPlRd357
import SFPlRd358
import SFPlRd360
import SFPlRd361
import SFPlRd362
import SFPlRd364
import SFPlRd365
import SFPlRd367
import SFPlRd368
import SFPlRd370
import SFPlRd372
import SFPlRd374
import SFPlRd376
import SFPlRd379
import SFPlRd380
import SFPlRd382
import SFPlRd384
import SFPlRd386
import SFPlRd394
import SFPlRd398
import SFPlRd400
import SFPlRd404
import SFPlRd414
import SFPlRd417
import SFPlRd418
import SFPlRd419
import SFPlRd420
import SFPlRd421
import SFPlRd422
import SFPlRd423
import SFPlRd427
import SFPlRd428
import SFPlRd429
import SFPlRd434
import SFPlRd435
import SFPlRd436
import SFPlRd438
import SFPlRd439
import SFPlRd440
import SFPlRd442
import SFPlRd443
import SFPlRd445
import SFPlRd446
import SFPlRd448
import SFPlRd450
import SFPlRd452
import SFPlRd454
import SFPlRd457
import SFPlRd458
import SFPlRd459
import SFPlRd462
import SFPlRd463
import SFPlRd464
import SFPlRd466
import SFPlRd467
import SFPlRd469
import SFPlRd471
import SFPlRd473
import SFPlRd480
import SFPlRd481
import SFPlRd482
import SFPlRd484
import SFPlRd485
import SFPlRd487
import SFPlRd488
import SFPlRd491
import SFPlRd496
import SFPlRd497
import SFPlRd500
import SFPlRd503
import SFPlRd510
import SFPlRd511
import SFPlRd512
import SFPlRd517
import SFPlRd519
import SFPlRd520
import SFPlRd522
import SFPlRd525
import SFPlRd526
import SFPlRd529
import SFPlRd532
import SFPlRd533
import SFPlRd535
import SFPlRd536
import SFPlRd539
import SFPlRd544
import SFPlRd550
import SFPlRd557
import SFPlRd558
import SFPlRd560
import SFPlRd562
import SFPlRd567
import SFPlRd579
import SFPlRd582

namespace SevenFifths

def j2C4 : List (ℕ × ℕ × ZC) :=
  [(7, 22, .lift [0, 0, 2, 3, 4, 3, 6, 4, 1, 1, 5, 5, 6, 7, 8, 9, 7]),
  (7, 23, .lift [0, 0, 2, 3, 4, 3, 6, 4, 1, 1, 5, 5, 7, 6, 7, 9, 10]),
  (7, 24, .lift [0, 0, 2, 3, 4, 4, 1, 5, 8, 1, 5, 6, 6, 9, 11, 2, 3]),
  (7, 25, .lift [0, 0, 2, 3, 4, 4, 1, 5, 8, 1, 5, 6, 9, 7, 10, 6, 8, 13, 16, 3, 2]),
  (8, 8, .lift [0, 0, 2, 3, 3, 4, 10, 7, 8, 1, 4, 7, 2, 5, 6, 6, 11]),
  (8, 9, .lift [0, 0, 2, 3, 2, 4, 7, 6, 8, 1, 5, 3, 5, 7, 9, 8, 10]),
  (8, 10, .lift [0, 0, 2, 3, 3, 4, 7, 5, 10, 1, 4, 8, 2, 11, 6, 6, 12]),
  (8, 11, .lift [0, 0, 2, 3, 2, 4, 7, 6, 8, 1, 5, 3, 5, 10, 7, 6, 9]),
  (8, 12, .lift [0, 0, 2, 3, 2, 4, 7, 6, 6, 1, 5, 3, 1, 5, 8, 9, 10]),
  (8, 13, .lift [0, 0, 2, 3, 2, 4, 7, 6, 6, 1, 5, 3, 1, 10, 5, 9, 11]),
  (8, 14, .lift [0, 0, 2, 3, 3, 5, 7, 6, 8, 1, 4, 7, 10, 6, 4, 9]),
  (8, 15, .lift [0, 0, 2, 3, 2, 4, 7, 6, 8, 1, 5, 3, 1, 5, 10, 7, 6]),
  (8, 16, .lift [0, 0, 2, 3, 2, 4, 7, 6, 8, 1, 5, 3, 1, 5, 10, 7, 9, 8, 11, 12]),
  (8, 17, .lift [0, 0, 2, 3, 2, 4, 7, 6, 10, 1, 5, 3, 1, 5, 12, 7, 11, 8, 13, 9, 14, 10, 9]),
  (8, 18, .lift [0, 0, 2, 3, 3, 4, 8, 5, 6, 1, 4, 6, 7, 2]),
  (8, 19, .lift [0, 0, 2, 3, 3, 4, 5, 5, 8, 1, 4, 6, 7, 7, 10, 8, 2]),
  (8, 20, .lift [0, 0, 2, 3, 3, 4, 5, 5, 6, 1, 4, 6, 7, 8, 10, 7, 2]),
  (8, 21, .lift [0, 0, 2, 3, 3, 4, 5, 5, 6, 1, 4, 6, 7, 10, 7, 2, 8]),
  (8, 22, .lift [0, 0, 2, 3, 3, 4, 5, 5, 7, 1, 4, 6, 7, 8, 9, 10, 8]),
  (8, 23, .lift [0, 0, 2, 3, 3, 4, 5, 5, 6, 1, 4, 6, 7, 7, 8, 9, 10]),
  (8, 24, .lift [0, 0, 2, 3, 4, 5, 6, 6, 7, 1, 4, 5, 7, 8, 11, 2, 3]),
  (8, 25, .lift [0, 0, 2, 3, 4, 5, 8, 6, 9, 1, 4, 7, 10, 8, 11, 5, 9, 1, 14, 3, 2]),
  (9, 9, .lift [0, 0, 2, 2, 4, 6, 6, 8, 7, 1, 4, 3, 5, 7, 9, 9, 5]),
  (9, 10, .lift [0, 1, 5, 3, 5, 6, 11, 7, 8, 0, 2, 3, 2, 7, 4, 9, 10]),
  (9, 11, .lift [0, 0, 2, 2, 4, 6, 6, 8, 5, 1, 4, 3, 5, 9, 7, 8, 10]),
  (9, 12, .lift [0, 0, 2, 2, 3, 5, 6, 6, 4, 1, 5, 4, 9, 7, 7, 8, 10]),
  (9, 13, .lift [0, 0, 2, 2, 3, 5, 6, 6, 4, 1, 5, 4, 9, 10, 7, 8, 11]),
  (9, 14, .lift [0, 0, 2, 3, 4, 7, 4, 8, 8, 1, 3, 5, 9, 6, 6, 7]),
  (9, 15, .lift [0, 0, 2, 4, 6, 2, 1, 8, 5, 1, 4, 3, 9, 5, 10, 7, 7]),
  (9, 16, .lift [0, 0, 2, 2, 4, 6, 6, 8, 7, 1, 4, 3, 11, 5, 12, 7, 9, 9, 10, 13]),
  (9, 17, .lift [0, 0, 2, 2, 4, 6, 6, 8, 8, 1, 4, 3, 14, 5, 13, 7, 12, 9, 11, 10, 15, 11, 10]),
  (9, 18, .lift [0, 0, 2, 2, 4, 5, 7, 7, 6, 1, 4, 6, 5, 3]),
  (9, 19, .lift [0, 0, 2, 3, 4, 5, 7, 6, 8, 1, 3, 7, 8, 1, 9, 2, 9]),
  (9, 20, .lift [0, 0, 2, 3, 4, 5, 4, 6, 5, 1, 3, 7, 6, 7, 10, 8, 2]),
  (9, 21, .lift [0, 0, 2, 3, 4, 5, 4, 6, 6, 1, 3, 7, 7, 9, 8, 2, 9]),
  (9, 22, .lift [0, 0, 2, 3, 4, 5, 4, 6, 6, 1, 3, 7, 8, 7, 8, 9, 9]),
  (9, 23, .lift [0, 0, 2, 3, 4, 5, 4, 6, 5, 1, 3, 7, 6, 8, 9, 8, 9]),
  (9, 24, .lift [0, 1, 4, 5, 6, 7, 8, 8, 9, 0, 2, 3, 3, 5, 10, 2, 4]),
  (9, 25, .lift [0, 0, 2, 4, 5, 6, 7, 7, 9, 1, 3, 8, 10, 9, 1, 4, 10, 13, 14, 2, 3]),
  (10, 10, .lift [0, 0, 2, 3, 3, 1, 4, 6, 9, 1, 4, 7, 2, 12, 5, 10, 11]),
  (10, 11, .lift [0, 0, 2, 3, 2, 7, 4, 8, 9, 1, 5, 3, 5, 10, 6, 11, 12]),
  (10, 12, .lift [0, 0, 2, 3, 2, 7, 4, 8, 9, 1, 5, 3, 1, 5, 6, 10, 11]),
  (10, 13, .lift [0, 0, 2, 3, 2, 7, 4, 8, 9, 1, 5, 3, 1, 11, 5, 6, 10]),
  (10, 14, .lift [0, 0, 2, 3, 3, 1, 6, 7, 8, 1, 4, 4, 11, 6, 5, 5])]

theorem j2C4_ok : j2C4.all j2One = true := by decide +kernel

end SevenFifths
