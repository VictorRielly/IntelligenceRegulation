# Sol W16R3 design lane — 2026-11-05

Accepted Claude's `docs/zkmatrix-poc/W16R3_HANDOFF_20261105.md` at base
`400ef019` (D67). Work set: the B1–B3 design note and this directory. Design,
source census and reproducible models only until Claude reviews the note and
posts the base after A13/A14 merge. No protocol, Lean, app or capture-tool edits.

The prior R14 author round made implementation and validation progress, but
F12 subsequently retired its `/1` receipts and captures. The old packets remain
immutable historical evidence. Supersession is recorded separately in
`../zk60_sol_20261031/SUPERSESSION_F12_20261105.json`.

Initial findings: the old B1 headline included the rate change already shipped
in W16R2; B1 now saves only the inverse NTT. B3 needs binary subdomains rather
than a 14,336-point multiplicative subgroup. Its additional opening points and
hosted claims must be charged against B2's savings. No throughput, soundness,
privacy, registration or production acceptance is claimed by this design lane.

Author round complete: the nine-part design and executable model are ready
for Claude's independent review. A14 merged during the study; recalibrated
from its six-pass alternating-order log without changing the historical
assignment-base source pins. New census charges F's added masked terminals
and down's distinct keys. Seven small-field controls pass; 24 evidence pins,
exact budget arithmetic and byte-reproducibility pass in AUDIT.json. Initial
incorrect Fp2 order-7 assumption failed and was corrected explicitly in
EXPERIMENT_NOTES.md. Current timing excludes verifier work and uses synthetic
diagonal weights; no D64 claim. M FS, F44 and the D55 tree-zone instance remain
explicit proof prerequisites. No native/Lean/app/capture-tool edits or live
jobs. Next: coordinator review and posted post-A13/A14 build base; then the
new opt-in profile beside unchanged W16R2.


- 2026-11-06T10:28:36.998332+00:00 Sol: Source61 host diagnostic completed native/controller0; source50 production code unchanged (5899B single test append), both319file snapshots rehashed, binary pinned. Guarded build169.9s/4.09GiB; diagnostic100.94s/18.02GiB, one actual ignored test executed (1pass/0ignored), six actual8B/L32 receipts verified AFTER eachclock, bothorders, GPUquiet88polls. HOSTPROFILE_ANALYSIS_62.json / HOST_PATH_FINDINGS_63.json / HOSTPROFILE_AUDIT_65.json. Public m_rows/activeplan about4.4us/call botharms, functionals0.002/0.235us; no dynamiccallcount and no cache benefit assumed. Instrumented sumfork Dphase+0.365598s(11.425ms/block), QS-0.476286s(-14.884ms/block); Ddifference primarily masked-sumcheck region, tablebuild nearlyequal. Allslots-0.164127s; unchangedprivate-slot variation/logging/overlap preclude causal or criticalpath attribution. Batched CPUtail uses25us estimate, unbatched250us; redundantONE/singletonwrapper remainshypothesis. Source50 original six-pair speedgate remains+1.258080percent, all14verify; this two-pair diagnostic isNOTacceptance. NEXT_CONTROL_64.json / stable61 tailoff spec andanalysis64 prepared butUNLAUNCHED: same sixverifiedreceipts/quiet/bothorders with HL_METAL_HOST_TAIL=0 inbotharms, no newbuild. Allownjobs terminal; B2retained/B3notstarted, mainbaseforward/finalcapture/census/Leanprivacy owed; no Git/mainnative/privacy/production/D64claim.


- 2026-11-06T10:47:45.761551+00:00 Sol: Tailoffcontrol64 auditedPASS (TAIL_CONTROL_AUDIT_70.json): exactnative1pass/0ignored, sixreceiptsverifyAFTERclock/GPUquiet80, 92.64s/18.84GiB. Dmasked cumulativeforkmean1.366/1.5875s persistswithoutCPUtails, bothproofpairorders retained; CPUtailcause notestablished, no newperformanceacceptance. Originalsource50/A18speedgate52 stays+1.258080percent; defaulttailpolicykept. New isolatedsource67 cleanA21base2eb26c7f build/nativeprefix live98518/guard98520 (lastconfirmedlive10:45); no67gateyet. Source319pins, allcriticalB1/B2math/table/kernel files byteidenticalto50; stronger oneStatement/all3forks/ONEtailtestdraft59 adaptedA19signatureonly. audit_a21forward72.py preparedfornativeprefixterminal; fullsixlegacyhashes compared toold51/10, notjustCPU=GPU. Freshmalicious/rank/N6/fullsuite/features/B3/finalcensus/capture/Leanprivacy stillowed; no Git/mainnative/privacy/D64claim.


- 2026-11-06T11:05:51.826820+00:00 Sol: Original67prefix98518/guard98520 still waiting atsharedheavy(A22-s2), no duplicate. Follower16588/73 livewaits67terminal0+audit72, thenfreshword/malicious/L3rank/quiet6pairN6(all14verify), suite/featuresonlyifgain. Source67 frozen2eb26c7f unchanged. Independent preparation76 proposesonlycompatibleT128naturalphysicalorder D,KV,QS,F,TAB,ZS,IO, samegroups/21slots/M46/Phi30/halfbytefloor; Gammafalsifier mustfindgroupbyactualmembers. UNAPPLIED/no sourcebuildnative76, onlyif73qualifiednogain. Offline exactMASK_PERMUTATION_78.json holdsOLDnativepubliccoeffs: all6Mmatrices remainrank30; spec-onlymoveswithoutfunctionaltranslation refused6/6; notfreshtranscript/native/privacy/performanceacceptance. Correction: draft75 PythonhostIDswrong D12/13,Q2/11,S6/7; nativecodealwaysusescorrectnamedconstants. New76 readsactualD10/13,Q5/9,S4/8frompinnedlayout, old75retained/unaccepted; no active/source/nativeimpact. Goalactive/B2retained/B3waits; no Git/mainnative/production/D64claim.


- 2026-11-06T11:33:31.850614+00:00 Sol: Build67PASS181s/4.22GiB after2533squeue; CPUbatch actualplan/Gamma/scaledIR/outerIR/census/ARM-SHA all6PASS1executed/0ignored. A21BLAKE3parity7th failed101beforefixture-dependentchecks: HL_R13_LOADER_FIXTURES omitted, existingr13-h24-wide available. OriginalcpuGuard1/nativeb3test101 retained, source67 unchanged. Original67done1/follower73done2 NOT_LAUNCHED_PREDECESSOR_FAILED; no GPU67or73 native ran. A21_FIXTURE_RECOVERY_86.json: samebinary/source319 rehashed, no rebuild/replay6CPU. Newrecovery84 PID77264 retriesonlyfailedB3casewithfixtureenv then4previouslyunlaunchedGPU67specs. Newfollower85 PID77265 waits84terminal0/audit87, thenexistingunlaunched73specs forfreshremaininggates; oldaudit72unexecuted/superseded. Allheavysharedguard/10sgap retained. No source/Git/mainnative/B3/private/production/D64claim.


- 2026-11-06T11:45:33.814119+00:00 Sol: Source67/A21forward nativecorrectnessPREFIX PASS, recovery84terminal0/audit87executedPASS319sources/40evidencepins. Build181.29s/4.22GiB retained, all7CPUchecksactual1pass/0ignored (sixretained + BLAKE3fixture-configretry0.06GiB). RungR3a84/R296 unchanged; fourcomplete8Bcores CPUouter/GPUouter/CPUscaled/GPUscaled fulla869d13f8aea8412e468e4a9d295b9fa5a81240310829ab551cbdcf5eb2975d6/eightcrossverifies; allsixfulllegacydigests equal51/forward10. Stronger matchedtest nowactuallyPASS: contexts64/65, all3forkframes/endstates/joinedclaims byteequal underheldcfgtestentropy, oneStatement/endpoints/commitphase/ONEtailopening, two74770648Bwholereceipts verifybothpaths (6forkpairs/8wholeverifies). No fresh-independent-run hashidentity claim; productionRNG unchanged. Original67done1/73done2configurationfailure retained, no rebuild orpassedtestreplay. Active stage85original77265 runsfresh73specs; currently running a21b2-tablewords-73. Future54words/malicious/L3rank/quiet6pairN6 all14verify, suite/featuresonlyifgain. Latestmain17b83cf4 nativetree==A21base2eb (check83); no source/benchmarktransferclaim beyondpinnedcode. HistoricalA18speedgate52still+1.258080percent. B2retained/B3waits; no mainnative/Git/privacy/production/D64claim.


- 2026-11-06T11:54:51.075649+00:00 Sol read-onlyA22forwardpreparation: mainab7e63cb adds5existingnativefiles vsA21. A22_FORWARD_REVIEW_90.json had1EOFconflict inrun_fork_tests; A22_FORWARD_REVIEWED_91.json resolvesindependentappends with allA22testmodule then exactalready-executedmatched67test, validatingwholeprefix againstupstreamexceptexistingR3testprofilechain. Other4files auto-clean, B1profilehelper andB2linearstagehookretained. No newsource snapshot/build/67or85input/main/Gitwrite. Noargument/protocol/layout/shape/IR/table/kernel filechangeinupstreamA22diff; not a performanceequivalenceclaim. HistoricalLATEST_NATIVE_BASE83(A21==17b) isnotcurrentmain afterab7e. Finishoriginal77265/85remaininggates onpinnedA21, thenforward91atnextcandidate/B3/integrationboundary; no prematureB3 ormetrictransfer.


Sol 2026-11-12T09:21:50.107689+00:00: Batch39 terminal0; FORWARD_AUDIT_41.json rehashes341source/500plan inputs, build+9actual CPUtestsPASS. Dense fullynonzero publicweights/nonuniformheads/GUHnonzeroall3pieces produce15,442,168B wholeD12areceipt, separateprocesspublic-onlyreconstructionaccepts and4controlsrefuse. RaggedcoefficientPCS6boundary+omitteddown controlsPASS, rowbasiscorrection40retained. IndependentRootCutv4selectedRoot_cutAt/selected_hcov/rx_selected_aRoot checked withoutsorryAx (standardpropext/Classical.choice/Quot.sound aslisted); no wholeproofclaim; no further SOLrootcutwork percoordinator. Nextgap: oldFIR mismatches compact3piece native relation and wouldrefuse B3Metal. Source42isolates independentgraph/actualpublicprefix tracking+explicitCPUheterogeneousFrounds and8B/table/N6tests, notcompiledyet. Mainnative/formal/Gitunchanged; allownjobs terminal; zeroadditionalapprovalrequests since09:05batch.


Sol 2026-11-12T19:05:05.443520+00:00: Native46 checkpoint NATIVE_REVIEW_53.json/NATIVE_REPORT_53.md:11guardedleavesPASS (build,8actualCPUtests,8actualGPUtests,oldproofredcontrol),33,030,144actualMetal localtablewords equal;4whole8Bcores/eightcrossverifies all10fields digest51b13b5d;6legacydigests exact;2matchedL3receipts74,730,856B identical;6family+6pieceboundary+omitteddown refusalsPASS. Original47terminal1 beforeN6: rankwhole-PCShashpremise stale dueA26sparseverifier. Review51 reversesonly3helpers/2verifieredits/test and reproducesB1filebyteidentically; encoder/opening/NTT/M unchanged. Pure sandbox rank52PASS bothcontexts:all/nondata1128/1128,freeFp0,U6,M30/duplicate29. Current native sparse/full +Q280controls stillpending. Prepared ONE17leaf conditionalbatch55: controls+46N6; onwalllossonly, sealedsource54localMetal forest underoneCFSdriver (CPUfallback bytes unchanged),16nativeCFS comparisons/10CPUtests+7devicegates/newrank/newN6; suite/noMetalonlyonwin. Native54 parses/unbuilt; draft49exactpending-cachemodel12casesPASS. No mainnative/formal/Git/profilechanges. Allownjobs terminal; lastactualhostlaunch18:24, nohoststatus/log/PIDprompts. Read coordinator09:44approval; nativec80f2311 equalsreviewedeee3 asof18:25.
