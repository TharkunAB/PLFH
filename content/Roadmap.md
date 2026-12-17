---
title: "Roadmap Status"
description: "Status of all 56 cards from Serokell's Dependent Haskell roadmap in TharkunAB/dependent-ghc: closed items, resolved specification ambiguities with options and decisions, upstream GHC issues and proposals, and remaining open work."
prev: /overview/
next: /ambiguities/
src: content/Roadmap.md
---

<div class="roadmap-credit">
  <strong>Roadmap credit:</strong> This tracker is based on the
  <a href="https://ghc.serokell.io/dh"><strong>Dependent Haskell Roadmap</strong></a>
  created and maintained by <a href="https://serokell.io/">Serokell</a>, which catalogs
  the work items on the path to full-spectrum Dependent Haskell in GHC.
  Every card title below links directly to its entry on
  <a href="https://ghc.serokell.io/dh"><code>ghc.serokell.io/dh</code></a>,
  alongside the upstream GHC GitLab issues and GHC Proposals tracking it.
</div>

This page tracks the status of
[`TharkunAB/dependent-ghc`](https://github.com/TharkunAB/dependent-ghc/tree/dependent-haskell)
(branch `dependent-haskell`, snapshot `1c05063e19`) against
the **56 cards** tracked in
[`docs/dependent-haskell/ROADMAP.md`](https://github.com/TharkunAB/dependent-ghc/blob/1c05063e19c8c226d3cdc0df62a80ebe7e111feb/docs/dependent-haskell/ROADMAP.md)
from Serokell's [Dependent Haskell roadmap](https://ghc.serokell.io/dh).
It stays synced with
[`PROPOSAL-378.md`](https://github.com/TharkunAB/dependent-ghc/blob/dependent-haskell/docs/dependent-haskell/PROPOSAL-378.md)
and [`LIMITATIONS.md`](https://github.com/TharkunAB/dependent-ghc/blob/dependent-haskell/docs/dependent-haskell/LIMITATIONS.md),
and pairs directly with
[Implementation Notes, Ambiguities, and Errata](/ambiguities/), which provides
live WebAssembly GHCi demonstrations for every resolved ambiguity and limitation.
Capabilities added in `TharkunAB/dependent-ghc` **beyond Proposal #378 and the
56 roadmap cards** (`ExprHoleFit`/`tcCheckExprHoleFit`, `typeEvalPlugin`,
`totalityCheckPlugin`, `U:<name>` `TcPlugin` interop, opt-in totality,
`-ferase-total-proofs`, verified user `RULES`, experimental `-XLogicalTypes`,
and experimental `-XSizedTypes` / `{-# COINDUCTIVE #-}`) are documented separately in
[Fork extensions beyond Proposal #378](/ambiguities/#extensions).
The hi98 release also includes `GAcoDTs`. Its codata declarations and
copattern equations are outside these roadmap counts.

Four [design drafts](https://github.com/TharkunAB/dependent-ghc/tree/1c05063e19c8c226d3cdc0df62a80ebe7e111feb/docs/dependent-haskell/specs)
remain outside the card counts. GHC does not implement these extensions.
Each draft identifies an open question.

| Draft | Open question |
| --- | --- |
| [`PropTypes`](https://github.com/TharkunAB/dependent-ghc/blob/1c05063e19c8c226d3cdc0df62a80ebe7e111feb/docs/dependent-haskell/specs/prop-types.rst) | When can a type family inspect a proof index without distinguishing proofs? |
| [`StratifiedTypes`](https://github.com/TharkunAB/dependent-ghc/blob/1c05063e19c8c226d3cdc0df62a80ebe7e111feb/docs/dependent-haskell/specs/stratified-types.rst) | Which level inequalities follow from arbitrary given constraints? |
| [`NonComputableTypes`](https://github.com/TharkunAB/dependent-ghc/blob/1c05063e19c8c226d3cdc0df62a80ebe7e111feb/docs/dependent-haskell/specs/noncomputable-types.rst) | Does changing a boxed witness preserve the result of extracted code under nested cases? |
| [`CubicalTypes`](https://github.com/TharkunAB/dependent-ghc/blob/1c05063e19c8c226d3cdc0df62a80ebe7e111feb/docs/dependent-haskell/specs/cubical-types.rst) | How can Core check that a type line is constant under a face assumption? |

The open term evaluator can also use local functions that capture several
logical indices. It can reduce a callback applied to an unknown argument
when no step needs to inspect that argument.
[Try the two examples](/ambiguities/#local-equations).

[GAcoDTs guide](https://github.com/TharkunAB/dependent-ghc/blob/1c05063e19c8c226d3cdc0df62a80ebe7e111feb/docs/users_guide/exts/gacodts.rst)

<div class="roadmap-stats">
  <div class="roadmap-stat roadmap-stat--closed">
    <div class="roadmap-stat-num">51 / 56</div>
    <div class="roadmap-stat-label">Closed</div>
    <div class="roadmap-stat-sub">25 upstream completed + 26 implemented in fork</div>
  </div>
  <div class="roadmap-stat roadmap-stat--partial">
    <div class="roadmap-stat-num">5 / 56</div>
    <div class="roadmap-stat-label">Partial</div>
    <div class="roadmap-stat-sub">2 leaf cards + 3 aggregates</div>
  </div>
  <div class="roadmap-stat roadmap-stat--open">
    <div class="roadmap-stat-num">0 / 56</div>
    <div class="roadmap-stat-label">Open (Not implemented)</div>
    <div class="roadmap-stat-sub">All 56 Serokell roadmap cards implemented or partial</div>
  </div>
  <div class="roadmap-stat roadmap-stat--decisions">
    <div class="roadmap-stat-num">12</div>
    <div class="roadmap-stat-label">Ambiguities Decided</div>
    <div class="roadmap-stat-sub">Spec conflicts and language boundaries resolved with live Wasm demos</div>
  </div>
</div>

Jump to: [1. Ambiguities decided (options and decisions)](#ambiguities-decided) &middot;
[2. Closed cards (51)](#closed-cards) &middot;
[3. Partial cards (5)](#partial-cards) &middot;
[4. Open cards (0)](#open-cards) &middot;
[5. Remaining open gaps](#open-gaps)

## Specification precedence

When design sources conflict or omit a detail, `TharkunAB/dependent-ghc` applies
this precedence order:

1. [GHC Proposal #378](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0378-dependent-type-design.rst)
   (*Design for Dependent Types*).
2. Other accepted GHC proposals (`#99`, `#155`, `#242`, `#281`, `#370`, `#402`,
   `#425`, `#448`, `#475`, `#547`, `#765`, and others).
3. Richard A. Eisenberg's PhD thesis (2016) and the ICFP 2017 specification paper.
4. Established practice in other dependently typed languages (Idris 2, Lean 4, and
   Agda).

---

## 1. Closed with ambiguities decided {#ambiguities-decided}

Several roadmap cards had a contradiction in the proposals, an unspecified
interaction with existing Haskell code, or a genuine design trade-off. Below are
all 12 ambiguities and explicit language boundaries we resolved, the options we
weighed, the decision shipped in `TharkunAB/dependent-ghc`, the upstream GHC
proposals and GitLab issues, and links to the live WebAssembly GHCi checks on
[Notes & Errata](/ambiguities/).

<div class="roadmap-decisions">

<div class="roadmap-decision-card" id="dec-e1">
  <div class="roadmap-decision-head">
    <h4><a href="https://ghc.serokell.io/dh#no-list-or-tuple-puns">No list or tuple puns</a></h4>
    <span class="ambig-status ambig-status--deviation">Closed &middot; Decision E1</span>
  </div>
  <p><strong>Ambiguity:</strong> Proposal #378 says dependent programmers may find it convenient to avoid punning, but does not state whether <code>-XDependentTypes</code> implies <code>NoListTuplePuns</code> (Proposal #475).</p>
  <p><strong>Options considered:</strong></p>
  <ul>
    <li><strong>Option A:</strong> Have <code>-XDependentTypes</code> imply <code>NoListTuplePuns</code> so <code>[]</code> and <code>(a, b)</code> in types always denote promoted values.</li>
    <li><strong>Option B:</strong> Keep <code>NoListTuplePuns</code> opt-in and allow ticked promoted forms <code>'[]</code> / <code>'(a, b)</code> when puns remain enabled.</li>
  </ul>
  <p><strong>Decision:</strong> Option B. <code>-XDependentTypes</code> does not imply <code>NoListTuplePuns</code>. Existing signatures such as <code>main :: IO ()</code>, <code>[a]</code>, and <code>(a, b)</code> keep compiling when a module enables <code>DependentTypes</code>.</p>
  <p class="roadmap-decision-links"><strong>Links:</strong> <a href="/ambiguities/#e1">Ambiguities E1 (live Wasm demo)</a> &middot; <a href="https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0475-tuple-syntax.rst">Proposal #475</a> &middot; <a href="https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0378-dependent-type-design.rst">Proposal #378</a> &middot; <a href="https://gitlab.haskell.org/ghc/ghc/-/issues/27180">GHC #27180</a>, <a href="https://gitlab.haskell.org/ghc/ghc/-/issues/27181">GHC #27181</a></p>
</div>

<div class="roadmap-decision-card" id="dec-m1">
  <div class="roadmap-decision-head">
    <h4><a href="https://ghc.serokell.io/dh#visibility-coercions">Visibility coercions</a></h4>
    <span class="ambig-status ambig-status--deviation">Closed &middot; Decision M1</span>
  </div>
  <p><strong>Ambiguity:</strong> Upstream test <code>CoerceToVDQ</code> coerces an ordinary unmatchable function (<code>@U</code>) to a data-family kind with visible <code>forall</code> and matchable arrow (<code>@M</code>). Proposal #242 makes matchability nominal.</p>
  <p><strong>Options considered:</strong></p>
  <ul>
    <li><strong>Option A:</strong> Relax matchability equality to representational under <code>Coercible</code> so <code>@U</code> coerces to <code>@M</code>.</li>
    <li><strong>Option B:</strong> Keep matchability equality nominal in <code>ForAllCo</code> and <code>FunCo</code> (matching multiplicity), so visibility coercion requires matching matchability on both sides.</li>
  </ul>
  <p><strong>Decision:</strong> Option B. Coercing between <code>@U</code> and <code>@M</code> is rejected, while coercing invisible <code>forall t.</code> to visible <code>forall k -&gt;</code> succeeds when both sides share <code>@U</code>.</p>
  <p class="roadmap-decision-links"><strong>Links:</strong> <a href="/ambiguities/#m1">Ambiguities M1 (live Wasm demo)</a> &middot; <a href="https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0242-unsaturated-type-families.rst">Proposal #242</a> &middot; <a href="https://github.com/ghc-proposals/ghc-proposals/issues/558">Proposal #558</a> &middot; <a href="https://gitlab.haskell.org/ghc/ghc/-/issues/18863">GHC #18863</a>, <a href="https://gitlab.haskell.org/ghc/ghc/-/issues/22762">GHC #22762</a></p>
</div>

<div class="roadmap-decision-card" id="dec-242">
  <div class="roadmap-decision-head">
    <h4><a href="https://ghc.serokell.io/dh#type-level-lambdas">Type-level lambdas</a> &amp; <a href="https://ghc.serokell.io/dh#unsaturated-type-families">Unsaturated type families</a></h4>
    <span class="ambig-status ambig-status--deviation">Closed &middot; Proposal #242, B7 &amp; R1</span>
  </div>
  <p><strong>Ambiguity:</strong> Two questions arise when matchable and unmatchable arrows coexist: what matchability an unannotated higher-order arrow in a kind signature gets, and how <code>Type.Reflection.Fun</code> matches arrows at runtime.</p>
  <p><strong>Options considered:</strong></p>
  <ul>
    <li><strong>Option A (default arrow):</strong> Default unannotated higher-order arrows in kind signatures to unmatchable (<code>%U</code>), or default them to matchable (<code>%M</code>) as specified in Proposal #242.</li>
    <li><strong>Option B (reflection):</strong> Broaden <code>Type.Reflection.Fun</code> to match any matchability <code>@ma</code> existentially (breaking stock dynamic function application and unannotated <code>Fun</code> builders), or keep <code>Fun</code> narrow (<code>U</code>-only, matching stock <code>base</code>) and provide <code>Fun'</code> for arbitrary matchability <code>ma</code>.</li>
  </ul>
  <p><strong>Decision:</strong> Follow Proposal #242 and #370: unannotated higher-order arrows in kind signatures default to <code>%M</code>, with explicit modifier syntax (<code>%M</code>, <code>%U</code>, <code>%m</code>) for unsaturated type lambdas and families. In <code>Type.Reflection</code>, <code>Fun</code> keeps its stock <code>U</code>/<code>Many</code> contract (<code>fun ~~ (arg -&gt; res)</code>) while <code>Fun'</code> matches any matchability <code>ma</code> and exposes <code>TypeRep ma</code> (see <a href="/ambiguities/#b7">B7</a>, <a href="/ambiguities/#r1">R1</a>, and <a href="/ambiguities/#r2">R2</a>).</p>
  <p class="roadmap-decision-links"><strong>Links:</strong> <a href="/ambiguities/#b7">Ambiguities B7, R1 &amp; R2 (live Wasm demo)</a> &middot; <a href="https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0242-unsaturated-type-families.rst">Proposal #242</a> &middot; <a href="https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0370-modifiers.rst">Proposal #370</a> &middot; <a href="https://gitlab.haskell.org/ghc/ghc/-/issues/23193">GHC #23193</a></p>
</div>

<div class="roadmap-decision-card" id="dec-c1c3">
  <div class="roadmap-decision-head">
    <h4><a href="https://ghc.serokell.io/dh#nested-quantification-in-gadts">Nested quantification in GADTs</a></h4>
    <span class="ambig-status ambig-status--deviation">Closed &middot; Decisions C1, C2, C3</span>
  </div>
  <p><strong>Ambiguity:</strong> Constructors with retained <code>foreach</code> fields often need equality constraints or type binders that mention earlier fields (as in Eisenberg's thesis &sect;3.1), and users may try to promote those constructors under Proposal #547 (which forbids constraints in kinds).</p>
  <p><strong>Options considered:</strong></p>
  <ul>
    <li><strong>Option A (telescopes):</strong> Allow quantifiers and equalities only before the first <code>foreach</code> field, or allow equality contexts and <code>forall</code> / <code>forall -&gt;</code> binders after <code>foreach</code> fields plus computed result indices and strictness bangs (<code>!</code> / <code>StrictData</code>).</li>
    <li><strong>Option B (promotion under #547):</strong> Erase equality coercions from promoted constructor kinds, or reject promoting constructors that carry an equality context after fields.</li>
  </ul>
  <p><strong>Decision:</strong> Support equality contexts, post-field class constraints, prefix contexts/existentials, invisible/required <code>forall</code> binders after <code>foreach</code> fields, multi-index GADT branches, kind-signature retained indices, and <code>!</code> / <code>StrictData</code> / ordinary <code>UNPACK</code> (C1) plus computed result indices (C2). Promote retained constructors with post-field equality/type telescopes via inferred phantom <code>CoVar</code> binders (C3/L1); constructors with prefix contexts or post-field class constraints stay unpromotable under Proposal #547.</p>
  <p class="roadmap-decision-links"><strong>Links:</strong> <a href="/ambiguities/#c1">Ambiguities C1-C3 &amp; L1 (live Wasm demos)</a> &middot; <a href="https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0402-gadt-syntax.rst">Proposal #402</a> &middot; <a href="https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0547-no-constraints-in-kinds.rst">Proposal #547</a> &middot; <a href="https://gitlab.haskell.org/ghc/ghc/-/issues/18389">GHC #18389</a>, <a href="https://gitlab.haskell.org/ghc/ghc/-/issues/27425">GHC #27425</a>, <a href="https://gitlab.haskell.org/ghc/ghc/-/issues/27426">GHC #27426</a></p>
</div>

<div class="roadmap-decision-card" id="dec-c4">
  <div class="roadmap-decision-head">
    <h4><a href="https://ghc.serokell.io/dh#dependent-sums">Dependent sums</a>: record dot projections &amp; multi-constructor sums</h4>
    <span class="ambig-status ambig-status--deviation">Closed &middot; Decision C4</span>
  </div>
  <p><strong>Ambiguity:</strong> Dependent record projections (<code>r.letters</code>, <code>let i = b.inner in i.letters</code>, <code>b.inner.letters</code>) interact with user-defined <code>HasField</code> instances, cyclic local <code>let</code> bindings, and unpacked fields.</p>
  <p><strong>Options considered:</strong></p>
  <ul>
    <li><strong>Option A:</strong> Override <code>HasField</code> globally for dependent records, or let custom user <code>HasField</code> instances keep precedence.</li>
    <li><strong>Option B:</strong> Restrict dot projection to direct variables only, or resolve non-cyclic <code>let</code> receivers, nested projections (<code>b.inner.letters</code>), and multi-constructor dependent records while deferring <code>UNPACK</code> on retained fields.</li>
  </ul>
  <p><strong>Decision:</strong> Support single, <code>let</code>-bound (non-cyclic), and nested dot projections (<code>b.inner.letters</code>), multi-constructor dependent records and updates, and <code>UNPACK</code> on ordinary strict fields of retained constructors, while keeping custom user <code>HasField</code> instances higher precedence and supporting <code>!</code> / <code>StrictData</code> on retained fields (<code>UNPACK</code> on retained <code>foreach</code> fields remains open).</p>
  <p class="roadmap-decision-links"><strong>Links:</strong> <a href="/ambiguities/#c4">Ambiguities C4 (live Wasm demo)</a> &middot; <a href="https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0282-record-dot-syntax.rst">Proposal #282</a> &middot; <a href="https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0583-hasfield-redesign.rst">Proposal #583</a></p>
</div>

<div class="roadmap-decision-card" id="dec-l6">
  <div class="roadmap-decision-head">
    <h4><a href="https://ghc.serokell.io/dh#closed-term-evaluator">Closed term evaluator</a>: numeric types &amp; certified <code>Num</code> instances</h4>
    <span class="ambig-status ambig-status--deviation">Closed &middot; Decision L6</span>
  </div>
  <p><strong>Ambiguity:</strong> Closed type-level calls operate over Haskell numeric types (<code>Natural</code>, <code>Int</code>, <code>Word</code>, <code>Integer</code>) and user <code>Num</code> instances, including arbitrary-precision big integers (<code>IP</code>/<code>IN</code>) and arbitrary user <code>fromInteger</code> code.</p>
  <p><strong>Options considered:</strong></p>
  <ul>
    <li><strong>Option A:</strong> Evaluate arbitrary-precision <code>Integer</code> representations (<code>IP</code>/<code>IN</code>) and uncertified <code>Num</code> instances inside the typechecker.</li>
    <li><strong>Option B:</strong> Evaluate <code>Natural</code>, <code>Char</code>, <code>Bool</code>, <code>Int</code>, <code>Word</code>, small <code>Integer</code> (<code>'IS n#</code>), <code>fromIntegral</code>, numeral-first <code>List Int</code> equalities, lists, boxed data, and certified guard/<code>if</code> <code>Num</code> instances, while keeping big <code>Integer</code> (<code>IP</code>/<code>IN</code>) and uncertified <code>Num</code> outside closed evaluation.</li>
  </ul>
  <p><strong>Decision:</strong> Option B. Closed evaluation covers <code>Natural</code>, <code>Char</code>, <code>Bool</code>, <code>Int</code>, <code>Word</code>, <code>Integer</code> (small <code>'IS</code> and large <code>'IP</code>/<code>'IN</code>), <code>Double</code>, <code>Float</code>, <code>fromIntegral</code>, certified guard/<code>if</code> <code>Num</code> instances, bare and <code>-O1</code> imported 0-ary constant unfolding, and dependent-pair calls in types; arbitrary uncertified <code>Num</code> instances remain outside this boundary.</p>
  <p class="roadmap-decision-links"><strong>Links:</strong> <a href="/ambiguities/#l6">Ambiguities L6 (live Wasm demo)</a> &middot; <a href="https://github.com/ghc-proposals/ghc-proposals/pull/509">Proposal #509</a></p>
</div>

<div class="roadmap-decision-card" id="dec-l4">
  <div class="roadmap-decision-head">
    <h4><a href="https://ghc.serokell.io/dh#open-term-evaluator">Open term evaluator</a>: rewrite rules under <code>-O1</code> / <code>-O2</code></h4>
    <span class="ambig-status ambig-status--deviation">Closed &middot; Decision L4</span>
  </div>
  <p><strong>Ambiguity:</strong> Rewrite rules (such as list fusion on <code>Prelude.map</code> and <code>(++)</code>) can change how a function evaluates at <code>-O1</code> and <code>-O2</code>.</p>
  <p><strong>Options considered:</strong></p>
  <ul>
    <li><strong>Option A:</strong> Refuse equations for any function reachable from an active rewrite rule (breaks <code>Prelude</code> proofs at <code>-O1</code>/<code>-O2</code>).</li>
    <li><strong>Option B:</strong> Trust all <code>RULES</code> pragmas indiscriminately (allows arbitrary user rules to break soundness).</li>
    <li><strong>Option C:</strong> Trust GHC boot-library rewrite rules (sound up to divergence) while refusing altering user <code>RULES</code>.</li>
  </ul>
  <p><strong>Decision:</strong> Option C (extended with equational rule verification). Open evaluation handles structural functions (including mutual indexed SCCs and sub-pattern recursion), term-only imported callees, imported instance methods, bare and imported 0-ary constants, boot-library rules, and equationally verified user <code>RULES</code> at <code>-O0</code>, <code>-O1</code>, and <code>-O2</code>. Unverified user rules that can alter a call remain refused (L4), and uncertified bindings stay opaque (T1/T2).</p>
  <p class="roadmap-decision-links"><strong>Links:</strong> <a href="/ambiguities/#l4">Ambiguities L4 (live Wasm demo)</a> &middot; <a href="https://gitlab.haskell.org/ghc/ghc/-/issues/27413">GHC #27413 (Open Term Evaluator)</a></p>
</div>

<div class="roadmap-decision-card" id="dec-cusks">
  <div class="roadmap-decision-head">
    <h4><a href="https://ghc.serokell.io/dh#deprecate-cusks">Deprecate CUSKs</a>: warning deprecation &amp; legacy editions</h4>
    <span class="ambig-status ambig-status--deviation">Closed &middot; Decision E2</span>
  </div>
  <p><strong>Ambiguity:</strong> Whether deprecating Complete User-Supplied Kind Signatures (Proposal #54 / #425) should remove CUSKs from legacy Haskell editions or deprecate them by warning.</p>
  <p><strong>Options considered:</strong></p>
  <ul>
    <li><strong>Option A:</strong> Remove CUSKs globally across all language editions.</li>
    <li><strong>Option B:</strong> Emit a deprecation warning on <code>-XCUSKs</code> pointing to <code>-XStandaloneKindSignatures</code> (keeping <code>-XNoCUSKs</code> silent and <code>-Wcusks</code> in <code>-Wcompat</code>), disable CUSKs in modern editions, and keep <code>Haskell98</code> / <code>Haskell2010</code> compatible.</li>
  </ul>
  <p><strong>Decision:</strong> Option B. <code>-XCUSKs</code> warns with a pointer to <code>-XStandaloneKindSignatures</code>, CUSKs are off in <code>GHC2021</code>, <code>GHC2024</code>, and <code>DependentTypes</code>, and CUSKs stay enabled in <code>Haskell98</code> and <code>Haskell2010</code> so existing Hackage packages compile unchanged.</p>
  <p class="roadmap-decision-links"><strong>Links:</strong> <a href="/ambiguities/#e2">Ambiguities E2 (live Wasm demo)</a> &middot; <a href="https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0054-kind-signatures.rst">Proposal #54</a> &middot; <a href="https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0425-decl-invis-binders.rst">Proposal #425</a> &middot; <a href="https://gitlab.haskell.org/ghc/ghc/-/issues/12928">GHC #12928</a></p>
</div>

<div class="roadmap-decision-card" id="dec-ast">
  <div class="roadmap-decision-head">
    <h4><a href="https://ghc.serokell.io/dh#syntactic-unification">Syntactic unification</a>: heralds, grammar, &amp; internal AST</h4>
    <span class="ambig-status ambig-status--deviation">Closed &middot; Decision E3</span>
  </div>
  <p><strong>Ambiguity:</strong> How far surface syntactic unification goes regarding <code>exists</code>/<code>some</code> in terms (where <code>Control.Applicative.some</code> exists), types outside argument positions (#24159), merging internal <code>HsExpr</code>/<code>HsType</code> (#25121), and higher-order index unification.</p>
  <p><strong>Options considered:</strong></p>
  <ul>
    <li><strong>Option A:</strong> Reserve <code>exists</code> and <code>some</code> as term keywords, merge <code>HsExpr</code> and <code>HsType</code> internally, and add higher-order Miller unification.</li>
    <li><strong>Option B:</strong> Support unadorned <code>Int -&gt; Bool</code>, <code>foreach</code>, and <code>&#8719;</code> via <code>T2T</code> plus first-order structural index unification across retained indices and opaque constants, while keeping <code>exists</code>/<code>some</code> as ordinary term identifiers (requiring the <code>type</code> herald), keeping types outside argument positions as parse errors (#24159), and keeping internal <code>HsExpr</code>/<code>HsType</code> distinct (#25121).</li>
  </ul>
  <p><strong>Decision:</strong> Option B. Preserves <code>Control.Applicative.some</code> and upstream grammar design while delivering full surface <code>T2T</code> and first-order structural index unification.</p>
  <p class="roadmap-decision-links"><strong>Links:</strong> <a href="/ambiguities/#e3">Ambiguities E3</a> &middot; <a href="https://gitlab.haskell.org/ghc/ghc/-/issues/25121">GHC #25121 (Unify HsExpr and HsType)</a> &middot; <a href="https://gitlab.haskell.org/ghc/ghc/-/issues/24159">GHC #24159</a> &middot; <a href="https://gitlab.haskell.org/ghc/ghc/-/issues/18758">GHC #18758</a></p>
</div>

<div class="roadmap-decision-card" id="dec-b1b6">
  <div class="roadmap-decision-head">
    <h4><a href="https://ghc.serokell.io/dh#function-promotion">Function promotion</a>: module boundaries &amp; body visibility</h4>
    <span class="ambig-status ambig-status--deviation">Closed &middot; Decisions B1-B6</span>
  </div>
  <p><strong>Ambiguity:</strong> Proposal #378 does not specify how function bodies cross module boundaries. Eisenberg's thesis (&sect;4.4.6) lets both export and import lists choose <code>f</code> (type only) vs <code>f (..)</code> (type and body), and does not cover withheld helpers, instance methods, or modules compiled without <code>-XDependentTypes</code>.</p>
  <p><strong>Options considered:</strong></p>
  <ul>
    <li><strong>Option A (Agda model):</strong> Export all function bodies unless marked <code>abstract</code>/<code>opaque</code>.</li>
    <li><strong>Option B (strict thesis model):</strong> Gate body reduction on every importer's import list (measured +2.0% allocation on the 43-module PLFH corpus).</li>
    <li><strong>Option C (Idris 2 / Lean 4 model + warnings):</strong> Control body publication at the defining module's export list (<code>f</code> vs <code>f (..)</code>), emit default-on warnings for missing body imports and withheld helper uses, block closed evaluation of withheld bodies, and keep non-<code>DependentTypes</code> interfaces stock by certifying imported Core (functions and instance methods) on demand.</li>
  </ul>
  <p><strong>Decision:</strong> Option C. Export lists control publication (<code>B1</code>), instance methods publish bodies like <code>f (..)</code> (<code>B4</code>), withheld bodies stay opaque in both open and closed evaluation via <code>WithheldBodyId</code> (<code>B5</code>), <code>-Wmissing-body-imports</code> (<code>B2</code>) and <code>-Wexported-body-uses-withheld</code> (<code>B3</code>) warn by default (upgradeable with <code>-Werror=...</code>), and modules without <code>-XDependentTypes</code> write stock <code>.hi</code> files whose function and instance-method Core is certified on the importer side (<code>B6</code>).</p>
  <p class="roadmap-decision-links"><strong>Links:</strong> <a href="/ambiguities/#b1">Ambiguities B1-B6 (live Wasm demos)</a> &middot; <a href="https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0378-dependent-type-design.rst">Proposal #378</a> &middot; <a href="https://gitlab.haskell.org/ghc/ghc/-/issues/21605">GHC #21605</a></p>
</div>

<div class="roadmap-decision-card" id="dec-t1t2">
  <div class="roadmap-decision-head">
    <h4><a href="https://ghc.serokell.io/dh#function-promotion">Function promotion</a>: termination of functions in types</h4>
    <span class="ambig-status ambig-status--deviation">Closed &middot; Decisions T1-T2</span>
  </div>
  <p><strong>Ambiguity:</strong> Haskell permits general recursion, so GHC must decide how to treat a function whose termination cannot be proved by size-change analysis.</p>
  <p><strong>Options considered:</strong></p>
  <ul>
    <li><strong>Option A (Agda default):</strong> Reject definitions that fail the termination checker unless annotated.</li>
    <li><strong>Option B (Eisenberg thesis &sect;4.4.7):</strong> Always unfold functions in types and rely solely on a reduction-depth counter.</li>
    <li><strong>Option C (Lean 4 <code>partial</code> + opt-in pragma):</strong> Accept unproved functions at runtime while keeping them opaque in types, and offer an explicit opt-in pragma backed by <code>-freduction-depth</code>.</li>
  </ul>
  <p><strong>Decision:</strong> Option C. Unproved functions remain valid at runtime and opaque in types (<code>T1</code>). Users can assert termination with <code>{-# TERMINATING f #-}</code> (<code>T2</code>), which publishes checked equations bounded by <code>-freduction-depth</code>, reports <code>total assuming TERMINATING</code>, and warns under <code>-Wterminating-pragmas</code> (<code>GHC-92843</code>; <code>{-# TOTAL f #-}</code> requires pragma-free totality, and <code>{-# PARTIAL f #-}</code> suppresses <code>-Wnon-total-bindings</code>).</p>
  <p class="roadmap-decision-links"><strong>Links:</strong> <a href="/ambiguities/#t1">Ambiguities T1-T2 (live Wasm demos)</a> &middot; <a href="https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0378-dependent-type-design.rst">Proposal #378</a></p>
</div>

<div class="roadmap-decision-card" id="dec-a1">
  <div class="roadmap-decision-head">
    <h4><a href="https://ghc.serokell.io/dh#dependent-products">Dependent products</a>: implicit quantification under <code>foreach .</code></h4>
    <span class="ambig-status ambig-status--deviation">Closed &middot; Decision A1</span>
  </div>
  <p><strong>Ambiguity:</strong> Proposal #378 contradicts itself. Section 4.8 writes <code>vReplicateImplicit :: foreach (n :: Nat). a -&gt; Vec n a</code> and expects <code>@Zero</code> to skip implicit <code>a</code>. Section 4.14 states that the forall-or-nothing rule requires an explicit <code>forall a.</code> when a signature begins with an explicit invisible quantifier.</p>
  <p><strong>Options considered:</strong></p>
  <ul>
    <li><strong>Option A:</strong> Follow &sect;4.8 and implicitly bind <code>a</code> as inferred so <code>@Zero</code> skips it.</li>
    <li><strong>Option B:</strong> Follow &sect;4.14 and accepted proposals #99, #155, and #448: an outermost invisible <code>foreach .</code> binds no variables implicitly, while outermost visible <code>foreach -&gt;</code> keeps implicit variables first and specified (matching stock <code>forall -&gt;</code>).</li>
  </ul>
  <p><strong>Decision:</strong> Option B. GHC rejects unbound <code>a</code> under outermost invisible <code>foreach .</code> with an explicit hint to write <code>forall {a}. foreach (n :: Nat). ...</code>.</p>
  <p class="roadmap-decision-links"><strong>Links:</strong> <a href="/ambiguities/#erratum-378-foreach">Ambiguities A1 (live Wasm demo)</a> &middot; <a href="https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0378-dependent-type-design.rst">Proposal #378</a> &middot; <a href="https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0099-explicitspecificity.rst">Proposal #99</a> &middot; <a href="https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0155-type-lambda.rst">Proposal #155</a> &middot; <a href="https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0448-type-variable-scoping.rst">Proposal #448</a></p>
</div>

</div>

---

## 2. Closed cards (51 of 56) {#closed-cards}

An aggregate card is marked closed only when all of its subtasks are closed.
Of the 51 closed cards, 26 were implemented in `TharkunAB/dependent-ghc` and 25
were completed in upstream GHC and verified against regressions in the fork.

### 2.1 Implemented in `TharkunAB/dependent-ghc` (26 cards)

| Card | Upstream tracking | Status | Notes &amp; decisions | Evidence |
| :--- | :--- | :--- | :--- | :--- |
| [Dependent retained quantifiers](https://ghc.serokell.io/dh#dependent-retained-quantifiers) | Pending ([Proposal #378](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0378-dependent-type-design.rst)) | <span class="ambig-status ambig-status--implemented">Implemented (Aggregate)</span> | Aggregate of `Dependent products` and `Dependent sums` (both implemented). | See subtasks |
| [Dependent products](https://ghc.serokell.io/dh#dependent-products) | Pending ([Proposal #378](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0378-dependent-type-design.rst)) | <span class="ambig-status ambig-status--deviation">Implemented &middot; Decisions A1, C1, C4, L3</span> | `foreach` arguments, dependent matches (multi-index GADT branches and strict fields), `foreach` callbacks, uncertified calls (`U:f`), TH `ForEachT` multiplicity/specificity, ordinary/equality/indexed-product `UNPACK`, and strict-field unpacking of independent retained witnesses in positional constructors without result equalities or post-field telescopes ([A1](#dec-a1), [C1](/ambiguities/#c1), [C4](/ambiguities/#c4), [L3](/ambiguities/#l3)). | `NativeAbsurdForEachCoverage`, `NativeTHForEach`, `UnpackEqRetained`, `UnpackRetainedTelescope`, `UnpackRetainedWitness` |
| [Dependent sums](https://ghc.serokell.io/dh#dependent-sums) | Pending ([Proposal #282](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0282-record-dot-syntax.rst), [#583](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0583-hasfield-redesign.rst)) | <span class="ambig-status ambig-status--deviation">Implemented &middot; Decision C4</span> | `some` types, `Pair`, match refinement, dependent records, `let`-bound dot receivers, nested dot projections (`b.inner.letters`), multi-constructor dependent records, and `UNPACK` on ordinary fields (including equality evidence) work ([decision](#dec-c4), [C4](/ambiguities/#c4)). | `NativeScopedSumMatch`, `UnpackRetainedCon`, `UnpackRetainedRecord`, `UnpackEqRetained`, `RoadmapDependentSumsMultiCon` |
| [Universal promotion](https://ghc.serokell.io/dh#universal-promotion) | Pending | <span class="ambig-status ambig-status--implemented">Implemented (Aggregate)</span> | Aggregate of function promotion, syntactic sugar, data family promotion, literals, unboxed types, and classes (all six subtasks implemented). | See subtasks |
| [Function promotion](https://ghc.serokell.io/dh#function-promotion) | Pending ([Proposal #378](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0378-dependent-type-design.rst), [GHC #21605](https://gitlab.haskell.org/ghc/ghc/-/issues/21605)) | <span class="ambig-status ambig-status--deviation">Implemented &middot; Decisions B1-B6, T1-T2</span> | Structural functions (including mutual indexed SCCs and sub-pattern recursion), Prelude list functions, lambdas, imported instance methods, bare and imported 0-ary top-level constants (published at `-O0` via `ghc.type-eval-bodies.v1`), functions returning dependent pairs, and closed calls over `Int`, `Word`, and `Integer` reduce in types ([B1-B6](#dec-b1b6), [T1-T2](#dec-t1t2), [L2](/ambiguities/#l2), [L4](/ambiguities/#l4), [L6](/ambiguities/#l6)). | `NativeSourceTable`, `DepPairInType`, `BareTopLevelConstant`, `OpenTypeEvalO0` |
| [Promote literals](https://ghc.serokell.io/dh#promote-literals) | Pending ([Proposal #154](https://github.com/ghc-proposals/ghc-proposals/pull/154), [GHC #10776](https://gitlab.haskell.org/ghc/ghc/-/issues/10776), [#24763](https://gitlab.haskell.org/ghc/ghc/-/issues/24763)) | <span class="ambig-status ambig-status--deviation">Implemented &middot; Decision L6</span> | `Natural`, `Char`, `Symbol`, `Int`, `Word`, small/large `Integer`, `Double`, `Float`, `String`, polymorphic/negative numerals (reducing at `Int`/`Word`/`Integer`/`Float`/`Double`), ground `Num.fromInteger` closed evaluation, open `Char` readback, and closed/standalone ground `IsString` (`Text`) literals promote ([L6](/ambiguities/#l6)). | `NativeNegativeNumeral`, `NativePolymorphicNegativeNumeral`, `NativeOpenCharReadback`, `NativeClosedOverloadedString`, `DependentPromotedLiterals` |
| [Promote unboxed types](https://ghc.serokell.io/dh#promote-unboxed-types) | Pending ([GHC #14180](https://gitlab.haskell.org/ghc/ghc/-/issues/14180), [#18624](https://gitlab.haskell.org/ghc/ghc/-/issues/18624), [#22539](https://gitlab.haskell.org/ghc/ghc/-/issues/22539)) | <span class="ambig-status ambig-status--deviation">Implemented &middot; E4, L8</span> | Constructors with `Int`/`Integer` fields promote; closed families infer unlifted parameter/result kinds over unboxed tuples/sums and unlifted datatypes/newtypes; open calls read back `Int#`/`Word#`/`Char#`/`Double#`/`Float#` and boxed `Float`/`Double`; with `ExtendedLiterals`, fixed-width sized primitive type literals (`Int8#`..`Word64#`) promote with wrapping overflow semantics and read back across interfaces; promoted unboxed sums `(# x \| #)` work in source, TH, and interfaces ([E4](/ambiguities/#e4), [L8](/ambiguities/#l8)). | `RoadmapInferPromotedUnboxedKinds`, `NativeOpenPrimitiveReadback`, `NativePromotedUnboxedSumIface`, `TypePromotedUnboxedSumPrint`, `SizedPrimTyLit`, `SizedPrimTyLitO2` |
| [Promote classes](https://ghc.serokell.io/dh#promote-classes) | Pending | <span class="ambig-status ambig-status--deviation">Implemented &middot; Decision L5</span> | Certified ground, polymorphic, constrained, and multi-parameter instances reduce in types; unary methods return boxed machine `Int` literals through direct or superclass dictionaries; ground/scoped calls mix required/reordered specified params and refine scoped args via GADT equalities ([L5](/ambiguities/#l5)). | `NativeMultiParamMethodOpenEq`, `NativePromotedClassHeader`, `NativeScopedBinary`, `NativeScopedHigher`, `RoadmapPromoteClasses` |
| [Data family promotion](https://ghc.serokell.io/dh#data-family-promotion) | Pending ([Proposal #456](https://github.com/ghc-proposals/ghc-proposals/discussions/456), [GHC #15245](https://gitlab.haskell.org/ghc/ghc/-/issues/15245)) | <span class="ambig-status ambig-status--deviation">Implemented &middot; Decision C5</span> | Constructors of checked instances promote (including poly-kinded, unlifted, and representation-polymorphic newtypes); retained instance constructors support existential/late binders, post-field nominal equalities, and refined results ([C5](/ambiguities/#c5)). | `NativeDataFamilyPromotion`, `NativeDataFamilyPrimitiveFields`, `NativeRetainedFamilyField`, `NativeRetainedFamilyResult`, `DataFamilyDepMatch` |
| [Homogeneous equality](https://ghc.serokell.io/dh#homogeneous-equality) | Pending ([GHC #17368](https://gitlab.haskell.org/ghc/ghc/-/issues/17368)) | <span class="ambig-status ambig-status--implemented">Implemented</span> | Core primitive equalities `~#`, `~R#`, and `~P#` each bind one shared kind (`forall k. k -> k -> CONSTRAINT ZeroBitRep`). Heterogeneous intermediate solver equalities retain both endpoints during typechecking ([Dependent Core](/core/), [L7](/ambiguities/#l7)). | `RoadmapHomogeneousEquality`, `HomEqUnliftedKindDeferred` |
| [Visible class variables](https://ghc.serokell.io/dh#visible-class-variables) | Pending ([Proposal #267](https://github.com/ghc-proposals/ghc-proposals/pull/267), [GHC #25352](https://gitlab.haskell.org/ghc/ghc/-/issues/25352), [#26247](https://gitlab.haskell.org/ghc/ghc/-/issues/26247)) | <span class="ambig-status ambig-status--implemented">Implemented</span> | `-XClassMethodHeaders` (provisional Proposal #267; implies `-XRequiredTypeArguments`) supports visible method headers such as `bitSize b :: Int`, polymorphic and wildcard type patterns, `DeriveAnyClass`, `GeneralizedNewtypeDeriving`, and `hs-boot` interfaces. | `VisibleClassVariables`, `VisibleClassVarsWildcards`, `VisibleClassVarsGndClient`, `VisibleClassVarsBootOk` |
| [Visible forall in pattern synonyms](https://ghc.serokell.io/dh#visible-forall-in-pattern-synonyms) | Pending ([GHC #23704](https://gitlab.haskell.org/ghc/ghc/-/issues/23704)) | <span class="ambig-status ambig-status--implemented">Implemented</span> | Visible `forall` binders in pattern synonyms work across declarations, matching, Template Haskell, and interfaces, including interleaved late universals, late existentials, and late provided contexts (`PatSynLateStep`, `hiVersion 86`, [L20](/ambiguities/#l20)). | `PatSynVisForAll`, `PatSynInterleaved`, `PatSynLateSteps`, `PatSynLateStepsO2`, `PatSynVisForAllTh` |
| [Existential quantification](https://ghc.serokell.io/dh#existential-quantification) | Pending ([Proposal #473](https://github.com/ghc-proposals/ghc-proposals/pull/473)) | <span class="ambig-status ambig-status--implemented">Implemented</span> | `exists` types (including multi-binder and interleaved `exists`/`/\`), implicit packing, `Pack`, `withEvidence`, and lazy implicit opening of qualified pairs `C /\ t` across applications, tuples, lists, `if`, `case`, singleton `let`, equations, and lambdas work. | `NativeExistsQualifiedPack`, `NativeExistsQualifiedOpen`, `NativeExistsTierB`, `RoadmapExistentialQuantification` |
| [Closed term evaluator](https://ghc.serokell.io/dh#closed-term-evaluator) | Pending ([Proposal #509](https://github.com/ghc-proposals/ghc-proposals/pull/509)) | <span class="ambig-status ambig-status--deviation">Implemented &middot; Decision L6</span> | Card example works; closed calls over `Natural`, `Char`, `Bool`, `Int`, `Word`, `Integer` (`'IS`, `'IP`, `'IN`), `Double`, `Float`, `fromIntegral`, numeral-first `List Int` equalities, lists, boxed data, and certified guard/`if` `Num` instances evaluate ([decision](#dec-l6), [L6](/ambiguities/#l6)). | `RoadmapClosedTermEvaluator`, `RoadmapClosedTermEvaluatorWord`, `RoadmapClosedTermEvaluatorInteger`, `DependentPromotedLiterals` |
| [Open term evaluator](https://ghc.serokell.io/dh#open-term-evaluator) | Pending ([GHC #27413](https://gitlab.haskell.org/ghc/ghc/-/issues/27413)) | <span class="ambig-status ambig-status--deviation">Implemented &middot; Decision L4</span> | Card example `id a`, open list equations, mutual indexed SCCs, term-only imported callees, imported instance methods (`bimap`/`fmap`/`foldr`), bare and imported 0-ary constants (at `-O0` via `ghc.type-eval-bodies.v1`), and sub-pattern recursion reduce; boot-library rules and equationally verified user rules trusted at `-O1`/`-O2` ([decision](#dec-l4), [L4](/ambiguities/#l4), [T1](/ambiguities/#t1)). | `NativeOpenIdentity`, `NativeOpenMap`, `OpenTypeEvalO0`, `VerifiedUserRulesLocal`, `VerifiedUserRulesImported` |
| [Type-level lambdas](https://ghc.serokell.io/dh#type-level-lambdas) | Pending | <span class="ambig-status ambig-status--deviation">Implemented &middot; Decision</span> | Card example needs `Map :: (a %U -> b) -> ...` or no kind signature; Proposal `#242` makes unannotated higher-order kind arrows matchable ([decision](#dec-242)). | `NativeTypeLambda`, `NativeTypeLambdaEta`, `NativeTypeLambdaCaptureU` |
| [Type-level let-bindings](https://ghc.serokell.io/dh#type-level-let-bindings) | Pending ([Proposal #523](https://github.com/ghc-proposals/ghc-proposals/pull/523)) | <span class="ambig-status ambig-status--implemented">Implemented</span> | Type-level `let ... in ...` and local nonrecursive `type` synonyms in term `let`/`where` blocks. | `NativeTypeLet`, `NativeTypeLetParamSynonym` |
| [Type-level case-expressions](https://ghc.serokell.io/dh#type-level-case-expressions) | Pending | <span class="ambig-status ambig-status--implemented">Implemented</span> | Evaluates scrutinised constructors in types; a `case` on a rigid variable stays stuck. | `NativeTypeCase`, `NativeTypeCaseScopedResult` |
| [Dependency analysis](https://ghc.serokell.io/dh#dependency-analysis) | Accepted ([GHC #25656](https://gitlab.haskell.org/ghc/ghc/-/issues/25656), [#25660](https://gitlab.haskell.org/ghc/ghc/-/issues/25660)) | <span class="ambig-status ambig-status--implemented">Implemented</span> | A type declaration can use a term function that the module defines later. Boundary: full joint term/type dependency groups and declaration-splice boundaries remain limited. | `NativeSourceTable`, `NativeStagedCalleeTable`, `T12088a` |
| [Unsaturated type families](https://ghc.serokell.io/dh#unsaturated-type-families) | Accepted ([Proposal #242](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0242-unsaturated-type-families.rst), [GHC #23193](https://gitlab.haskell.org/ghc/ghc/-/issues/23193)) | <span class="ambig-status ambig-status--deviation">Implemented &middot; Decisions B7, R1</span> | Matchability uses modifier syntax (`%M`, `%U`, `%m`); unannotated higher-order kind arrows are matchable per Proposal `#242`, and `Type.Reflection.Fun` stays `U`-only with `Fun'` exposing `ma` ([decision](#dec-242), [B7](/ambiguities/#b7), [R1](/ambiguities/#r1)). | `NativeUnsaturatedFamily`, `NativeLaterMatchability`, `TypeReflectionFunMatchability` |
| [Constrained type families](https://ghc.serokell.io/dh#constrained-type-families) | Pending ([Proposal #177](https://github.com/ghc-proposals/ghc-proposals/pull/177)) | <span class="ambig-status ambig-status--implemented">Implemented</span> | An associated or standalone constrained family at a type without a class instance is rejected. | `NativeConstrainedFamily`, `NativeStandaloneConstrainedFamily`, `NativeConstrainedFamOmitPremise` |
| [Deprecate CUSKs](https://ghc.serokell.io/dh#deprecate-cusks) | Accepted ([Proposal #54](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0054-kind-signatures.rst), [GHC #12928](https://gitlab.haskell.org/ghc/ghc/-/issues/12928)) | <span class="ambig-status ambig-status--deviation">Implemented &middot; Decision E2</span> | `-XCUSKs` emits a deprecation warning pointing to `-XStandaloneKindSignatures`, `-XNoCUSKs` stays silent, and `-Wcusks` is in `-Wcompat`; legacy editions keep compatibility ([decision](#dec-cusks), [E2](/ambiguities/#e2)). | `CuskWarning`, `RoadmapDeprecateCusksCompat`, `RoadmapDeprecateCusksFlag`, `RoadmapDeprecateNoCusksFlag` |
| [Namespace management](https://ghc.serokell.io/dh#namespace-management) | Accepted ([Proposal #65](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0065-type-infix.rst), [GHC #14032](https://gitlab.haskell.org/ghc/ghc/-/issues/14032), [#24396](https://gitlab.haskell.org/ghc/ghc/-/issues/24396)) | <span class="ambig-status ambig-status--implemented">Implemented</span> | Namespaced fixity declarations, namespaced `WARNING` pragmas, and the `data` herald in types work. | `T14032a`, `T24396`, `NativeDataHeraldInTypes` |
| [Pun warnings](https://ghc.serokell.io/dh#pun-warnings) | Accepted ([Proposal #765](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0765-pun-warnings.rst), [GHC #27774](https://gitlab.haskell.org/ghc/ghc/-/issues/27774)) | <span class="ambig-status ambig-status--implemented">Implemented</span> | `-Wpun-bindings` and `-Wpun-uses`. | `ToplevelPunBindings`, `PunUses` |
| [Nested quantification in GADTs](https://ghc.serokell.io/dh#nested-quantification-in-gadts) | Accepted ([Proposal #402](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0402-gadt-syntax.rst), [GHC #18389](https://gitlab.haskell.org/ghc/ghc/-/issues/18389), [#27425](https://gitlab.haskell.org/ghc/ghc/-/issues/27425), [#27426](https://gitlab.haskell.org/ghc/ghc/-/issues/27426)) | <span class="ambig-status ambig-status--deviation">Implemented &middot; Decision</span> | `forall`, `forall ->`, and contexts can follow fields in prefix constructors; prefix contexts/existentials and post-field existential/required `forall`, `(~)` equalities, and class constraints work in eligible retained telescopes. A late type variable can index the result when the resulting equality preserves its kind; promotion accepts the nominal equality subset and excludes class constraints ([decision](#dec-c1c3); [C1](/ambiguities/#c1), [C2](/ambiguities/#c2), [C3](/ambiguities/#c3)). | `NativeAlternatingBinders`, `NativeInterleavedForEachForall`, `GadtNestedContextStockOk`, `RetainedFieldExistential`, `LateConstructorResult`, `HasochismOrderedMerge` |
| [Promote syntactic sugar](https://ghc.serokell.io/dh#promote-syntactic-sugar) | Pending | <span class="ambig-status ambig-status--implemented">Implemented</span> | Direct type-level `if`, left and right operator sections, `\case` and `\cases` (with `-XLambdaCase`), ranges with an end expression, and list comprehensions with generators and Boolean guards (`type Selected = [b | b <- [False .. True], b]`). | `RoadmapPromoteSyntacticSugar`, `NativePromotedSugar`, `NativePromotedSugarOpen`, `NativePromotedSugarQuote`, `NativePromotedRanges`, `NativePromotedComprehensions` |

### 2.2 Completed upstream and preserved in fork (25 cards)

| Card | Upstream tracking | Status | Notes &amp; decisions | Evidence |
| :--- | :--- | :--- | :--- | :--- |
| [Promote Char](https://ghc.serokell.io/dh#promote-char) | Completed ([Proposal #387](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0387-char-kind.rst), [GHC #11342](https://gitlab.haskell.org/ghc/ghc/-/issues/11342)) | <span class="ambig-status ambig-status--implemented">Upstream completed</span> | Preserved without regression. | `T11342a` |
| [Promote Natural](https://ghc.serokell.io/dh#promote-natural) | Completed ([Proposal #364](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0364-unify-natural.rst), [GHC #10776](https://gitlab.haskell.org/ghc/ghc/-/issues/10776)) | <span class="ambig-status ambig-status--implemented">Upstream completed</span> | Preserved without regression. | `T10776` |
| [Modifiers syntax](https://ghc.serokell.io/dh#modifiers-syntax) | Completed ([Proposal #370](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0370-modifiers.rst), [GHC #27438](https://gitlab.haskell.org/ghc/ghc/-/issues/27438)) | <span class="ambig-status ambig-status--implemented">Upstream completed</span> | Preserved and used for `%M`, `%U`, `%m`, and `%1`. | `Modifiers` |
| [Standalone kind signatures](https://ghc.serokell.io/dh#standalone-kind-signatures) | Completed ([Proposal #54](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0054-kind-signatures.rst), [GHC #16754](https://gitlab.haskell.org/ghc/ghc/-/issues/16754)) | <span class="ambig-status ambig-status--implemented">Upstream completed</span> | Implied by `-XDependentTypes`. | `saks001` |
| [Invisible type arguments](https://ghc.serokell.io/dh#invisible-type-arguments) | Completed ([GHC #23510](https://gitlab.haskell.org/ghc/ghc/-/issues/23510)) | <span class="ambig-status ambig-status--implemented">Upstream completed</span> | Preserved without regression. | `Vta1`, `T17594a` |
| [Invisible binders in types](https://ghc.serokell.io/dh#invisible-binders-in-types) | Completed ([Proposal #425](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0425-decl-invis-binders.rst), [GHC #23500](https://gitlab.haskell.org/ghc/ghc/-/issues/23500)) | <span class="ambig-status ambig-status--implemented">Upstream completed</span> | Preserved without regression. | `T22560a` |
| [Invisible binders in functions](https://ghc.serokell.io/dh#invisible-binders-in-functions) | Completed ([Proposal #155](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0155-type-lambda.rst), [#448](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0448-type-variable-scoping.rst), [GHC #23291](https://gitlab.haskell.org/ghc/ghc/-/issues/23291)) | <span class="ambig-status ambig-status--implemented">Upstream completed</span> | Extended to `@pat` on invisible `foreach .`. | `T17594a` |
| [Invisible binders in constructors](https://ghc.serokell.io/dh#invisible-binders-in-constructors) | Completed ([Proposal #126](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0126-type-applications-in-patterns.rst), [#448](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0448-type-variable-scoping.rst), [GHC #27642](https://gitlab.haskell.org/ghc/ghc/-/issues/27642)) | <span class="ambig-status ambig-status--implemented">Upstream completed</span> | `@a` binders in pattern synonyms ([GHC `#27642`](https://gitlab.haskell.org/ghc/ghc/-/issues/27642)) are not implemented upstream or here. | `TyAppPat_Existential` |
| [Visible type applications](https://ghc.serokell.io/dh#visible-type-applications) | Completed ([GHC #5296](https://gitlab.haskell.org/ghc/ghc/-/issues/5296)) | <span class="ambig-status ambig-status--implemented">Upstream completed</span> | Preserved without regression. | `Vta1` |
| [Visible kind applications](https://ghc.serokell.io/dh#visible-kind-applications) | Completed ([Proposal #80](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0080-type-level-type-applications.rst), [GHC #12045](https://gitlab.haskell.org/ghc/ghc/-/issues/12045)) | <span class="ambig-status ambig-status--implemented">Upstream completed</span> | Preserved without regression. | `T12045a` |
| [Namespace-specified imports](https://ghc.serokell.io/dh#namespace-specified-imports) | Completed ([Proposal #581](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0581-namespace-specified-imports.rst), [GHC #27267](https://gitlab.haskell.org/ghc/ghc/-/issues/27267)) | <span class="ambig-status ambig-status--implemented">Upstream completed</span> | Preserved without regression. | `T25899b` |
| [No list or tuple puns](https://ghc.serokell.io/dh#no-list-or-tuple-puns) | Completed ([Proposal #475](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0475-tuple-syntax.rst), [GHC #27180](https://gitlab.haskell.org/ghc/ghc/-/issues/27180), [#27181](https://gitlab.haskell.org/ghc/ghc/-/issues/27181)) | <span class="ambig-status ambig-status--deviation">Upstream &middot; Decision E1</span> | `-XDependentTypes` does not imply `NoListTuplePuns` ([decision](#dec-e1), [E1](/ambiguities/#e1)). | `ListTuplePunsSuccess1` |
| [Visible forall in kinds](https://ghc.serokell.io/dh#visible-forall-in-kinds) | Completed ([Proposal #81](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0081-forall-arrow.rst), [GHC #16326](https://gitlab.haskell.org/ghc/ghc/-/issues/16326)) | <span class="ambig-status ambig-status--implemented">Upstream completed</span> | Preserved without regression. | `T16326_Compile1` |
| [Required type arguments](https://ghc.serokell.io/dh#required-type-arguments) | Completed ([Proposal #281](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0281-visible-forall.rst), [GHC #24030](https://gitlab.haskell.org/ghc/ghc/-/issues/24030)) | <span class="ambig-status ambig-status--implemented">Upstream completed</span> | Implied by `-XDependentTypes`. | `T22326_idv`, `T23738_basic` |
| [Visible forall in GADTs](https://ghc.serokell.io/dh#visible-forall-in-gadts) | Completed ([Proposal #281](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0281-visible-forall.rst), [#402](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0402-gadt-syntax.rst), [GHC #25127](https://gitlab.haskell.org/ghc/ghc/-/issues/25127)) | <span class="ambig-status ambig-status--implemented">Upstream completed</span> | Preserved without regression. | `T25127_data` |
| [Visibility coercions](https://ghc.serokell.io/dh#visibility-coercions) | Completed ([Proposal #558](https://github.com/ghc-proposals/ghc-proposals/issues/558), [GHC #18863](https://gitlab.haskell.org/ghc/ghc/-/issues/18863), [#22762](https://gitlab.haskell.org/ghc/ghc/-/issues/22762)) | <span class="ambig-status ambig-status--deviation">Upstream &middot; Decision M1</span> | Coercing `@U` to `@M` fails under Proposal `#242` nominal matchability; coercing when both sides share `@U` succeeds ([decision](#dec-m1), [M1](/ambiguities/#m1)). | `RoadmapVisibilityCoercions`, `CoerceToVDQUnmatchable` |
| [Embed types](https://ghc.serokell.io/dh#embed-types) | Completed | <span class="ambig-status ambig-status--implemented">Upstream completed</span> | Preserved without regression. | `T22326_idv` |
| [Term variable capture](https://ghc.serokell.io/dh#term-variable-capture) | Completed ([GHC #23434](https://gitlab.haskell.org/ghc/ghc/-/issues/23434), [#23740](https://gitlab.haskell.org/ghc/ghc/-/issues/23740)) | <span class="ambig-status ambig-status--implemented">Upstream completed</span> | Under `-XDependentTypes`, a name bound as a term variable refers to that term in a type, per Proposal `#378`. | `T22513a` |
| [No star kind syntax](https://ghc.serokell.io/dh#no-star-kind-syntax) | Completed ([Proposal #83](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0083-no-type-in-type.rst), [#143](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0143-remove-star-kind.rst), [GHC #20627](https://gitlab.haskell.org/ghc/ghc/-/issues/20627)) | <span class="ambig-status ambig-status--implemented">Upstream completed</span> | Preserved without regression. | `RoadmapNoStarKindSyntax` |
| [The forall keyword](https://ghc.serokell.io/dh#the-forall-keyword) | Completed ([Proposal #193](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0193-forall-keyword.rst), [GHC #20609](https://gitlab.haskell.org/ghc/ghc/-/issues/20609)) | <span class="ambig-status ambig-status--implemented">Upstream completed</span> | Preserved without regression. | `T20609` |
| [The tilde operator](https://ghc.serokell.io/dh#the-tilde-operator) | Completed ([Proposal #229](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0229-whitespace-bang-patterns.rst), [#371](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0371-non-magical-eq.md), [GHC #10056](https://gitlab.haskell.org/ghc/ghc/-/issues/10056)) | <span class="ambig-status ambig-status--implemented">Upstream completed</span> | Preserved without regression. | `RoadmapTheTildeOperator` |
| [The dot type operator](https://ghc.serokell.io/dh#the-dot-type-operator) | Completed ([Proposal #173](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0173-dot-type-operator.rst), [GHC #16339](https://gitlab.haskell.org/ghc/ghc/-/issues/16339)) | <span class="ambig-status ambig-status--implemented">Upstream completed</span> | Preserved without regression. | `RoadmapTheDotTypeOperator` |
| [Whitespace-sensitive operators](https://ghc.serokell.io/dh#whitespace-sensitive-operators) | Completed ([Proposal #229](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0229-whitespace-bang-patterns.rst), [#344](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0344-negative-literals-improved.rst), [GHC #19372](https://gitlab.haskell.org/ghc/ghc/-/issues/19372)) | <span class="ambig-status ambig-status--implemented">Upstream completed</span> | Preserved without regression. | `RoadmapWhitespaceSensitiveOperators` |
| [Unify type and kind variables](https://ghc.serokell.io/dh#unify-type-and-kind-variables) | Completed ([Proposal #103](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0103-no-kind-vars.rst), [GHC #14548](https://gitlab.haskell.org/ghc/ghc/-/issues/14548)) | <span class="ambig-status ambig-status--implemented">Upstream completed</span> | Preserved without regression. | `InferDependency`, `KindLevels` |
| [Unify types and kinds](https://ghc.serokell.io/dh#unify-types-and-kinds) | Completed | <span class="ambig-status ambig-status--implemented">Upstream completed</span> | Preserved without regression. | `Dep1`, `KindEqualities` |

---

## 3. Partial cards (5 of 56) {#partial-cards}

Only **5** of Serokell's 56 cards remain partial in `TharkunAB/dependent-ghc`:
2 leaf cards (`Dependent Core language` and `Syntactic unification`, whose
remaining items are tracked in [L9](/ambiguities/#l9) as upstream GHC / separate
mechanization work) and 3 aggregate cards that depend on them.

| Card | Upstream tracking | Status | What works &amp; remaining open gap | Evidence |
| :--- | :--- | :--- | :--- | :--- |
| [Dependent Haskell](https://ghc.serokell.io/dh#dependent-haskell) | Pending ([Proposal #378](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0378-dependent-type-design.rst)) | <span class="ambig-status ambig-status--partly">Partial (Aggregate)</span> | Card example `index :: foreach (xs :: List a) -> Fin (length xs) -> a` works with both static and runtime lists. Aggregate remains partial while the 2 leaf cards below remain partial. | `NativeUserGuideSnippets`, `NativeProposal378Quantifiers`, `RoadmapDependentHaskell` |
| [Dependent Core language](https://ghc.serokell.io/dh#dependent-core-language) | Pending ([GHC #17368](https://gitlab.haskell.org/ghc/ghc/-/issues/17368)) | <span class="ambig-status ambig-status--partly">Partial</span> | Native dependent Core passes Core Lint, STG Lint, and Cmm Lint at `-O2` with homogeneous primitive equality (`~#`, `~R#`, `~P#`). [Dependent Core](/core/) writes out the typing rules and the core fragment is mechanized in `dependent-haskell-core`; extensions beyond the mechanized kernel are checked by Core Lint ([L9](/ambiguities/#l9)). | `NativeDepFunUnfolding`, `NativeSimplifier`, `NativeHomogeneousGadtBinders`, `RoadmapDependentCoreLanguage` |
| [Syntactic unification](https://ghc.serokell.io/dh#syntactic-unification) | Accepted ([GHC #25121](https://gitlab.haskell.org/ghc/ghc/-/issues/25121), [#24159](https://gitlab.haskell.org/ghc/ghc/-/issues/24159), [#18758](https://gitlab.haskell.org/ghc/ghc/-/issues/18758)) | <span class="ambig-status ambig-status--partly">Partial &middot; Decision E3</span> | `Int -> Bool`, `foreach`, and `∏` work in `T2T`, structural index unification covers retained indices and opaque `TermVarTy` constants, and the equality solver infers unmatchable result functions from Miller-pattern arguments and contracts forwarding lambdas ([decision](#dec-ast), [E3](/ambiguities/#e3), [L9](/ambiguities/#l9)). **Deferred upstream:** internal `HsExpr`/`HsType` AST unification (`#25121`) and non-argument type syntax (`#24159`); `exists`/`some` need `type`. | `NativeProposal378PatternsAndT2T`, `NativeDependentCompose`, `NativeMillerCapturedEta`, `RoadmapSyntacticUnification` |
| [Clean up the language](https://ghc.serokell.io/dh#clean-up-the-language) | Pending | <span class="ambig-status ambig-status--partly">Partial (Aggregate)</span> | Aggregate; `Syntactic unification` and `Visible forall` remain partial. | See subtasks |
| [Visible forall](https://ghc.serokell.io/dh#visible-forall) | Pending ([Proposal #81](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0081-forall-arrow.rst), [#281](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0281-visible-forall.rst)) | <span class="ambig-status ambig-status--partly">Partial (Aggregate)</span> | Kinds, required type arguments, GADTs, class method headers (`-XClassMethodHeaders`), and prefix plus result-determined interleaved pattern synonyms work; syntactic unification remains partial. | See subtasks |

---

## 4. Open cards (0 of 56) {#open-cards}

In `docs/dependent-haskell/ROADMAP.md` at `1c05063e19`, **zero cards remain
unimplemented**: all 56 cards from Serokell's roadmap are either closed (`51`,
comprising 25 upstream completed and 26 implemented in the fork) or partial
(`5`, comprising 2 leaf cards and 3 aggregates). `Promote syntactic sugar`
closed in Wave 16 with direct type-level `if`, operator sections,
`\case`/`\cases`, ranges with an end expression, and guarded list
comprehensions:

```haskell
{-# LANGUAGE DependentTypes, NoListTuplePuns #-}
module RoadmapPromoteSyntacticSugar where

import Data.Type.Equality ((:~:) (Refl))

type Selected = [b | b <- [False .. True], b]

onlyTrue :: Selected :~: [True]
onlyTrue = Refl
```

---

## 5. Summary of `L1`–`L23` and remaining boundaries {#open-gaps}

### Tracked in [Notes &amp; Errata](/ambiguities/) and [`LIMITATIONS.md`](https://github.com/TharkunAB/dependent-ghc/blob/dependent-haskell/docs/dependent-haskell/LIMITATIONS.md)

- **[L1](/ambiguities/#l1):** Implemented for post-field equality/type
  telescopes, computed result indices (`C3`), and constructors with several
  retained fields; constructors with prefix contexts, post-field class
  constraints, or strict positional fields stay unpromotable ([Proposal `#547`](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0547-no-constraints-in-kinds.rst), [L10](/ambiguities/#l10)).
- **[L2](/ambiguities/#l2):** Implemented (`uninterpEquationTables` publishes
  checked equations on the opaque head `U:f` while closed calls run `ClosedEval`
  first).
- **[L3](/ambiguities/#l3):** Implemented (saturated uncertified top-level calls
  accepted as retained `foreach` arguments via opaque `U:f`).
- **[L4](/ambiguities/#l4):** Implemented for boot-library rules and
  equationally verified user `RULES`; unverified altering user rules remain
  refused ([GHC `#27413`](https://gitlab.haskell.org/ghc/ghc/-/issues/27413)).
- **[L5](/ambiguities/#l5):** Implemented; certified ground, polymorphic,
  constrained, and multi-parameter class instances (`ClassAppTy`) reduce in
  types, including same-module `Ord` defaults, GADT equality-branch refinement,
  method headers, curried scoped calls, and polymorphic scoped methods.
- **[L6](/ambiguities/#l6):** Partial; implemented for closed evaluation over
  `Int`, `Word`, small and large `Integer`, `Double`, `Float`, `fromIntegral`,
  numeral-first `List Int`, certified guard/`if` `Num` instances, `Natural`
  specialization, bare and imported 0-ary top-level constants, and
  dependent-pair calls; specialization at user `Num` instances remains open
  ([Proposal `#509`](https://github.com/ghc-proposals/ghc-proposals/pull/509)).
- **[L7](/ambiguities/#l7):** Implemented and closed in `ROADMAP.md`; Core
  primitive equality (`~#`, `~R#`, `~P#`) is homogeneous
  ([Dependent Core](/core/),
  [GHC `#17368`](https://gitlab.haskell.org/ghc/ghc/-/issues/17368)).
- **[L8](/ambiguities/#l8):** Implemented; unlifted kind inference, open
  primitive literal readback (`Int#`, `Word#`, `Char#`, `Float#`, `Double#`,
  boxed `Float`/`Double`, promoted unboxed sums), and fixed-width sized
  primitive type literals (`Int8#` through `Word64#` under `-XDependentTypes`
  and `-XExtendedLiterals`, `433f7a2164`) work across interfaces.
- **[L9](/ambiguities/#l9):** Items deferred to upstream GHC or separate work,
  covering `#25121` (`HsExpr`/`HsType` AST unification), `#24159`
  (non-argument type syntax), `#27642` (pattern-synonym `@a` binders), and
  `Dependent Core language` mechanization and termination-modality work.
- **[L10–L23](/ambiguities/#open-limitations):** Open limits cataloged in
  [`LIMITATIONS.md`](https://github.com/TharkunAB/dependent-ghc/blob/dependent-haskell/docs/dependent-haskell/LIMITATIONS.md)
  covering retained constructor promotion ([L10](/ambiguities/#l10)), retained
  binder domains ([L11](/ambiguities/#l11), partial), `foreach` positions
  ([L12](/ambiguities/#l12)), pattern matching on retained values
  ([L13](/ambiguities/#l13)), unreduced calls in types
  ([L14](/ambiguities/#l14)), closed evaluation and imported tables
  ([L15](/ambiguities/#l15)), retained arguments ([L16](/ambiguities/#l16)),
  compiler options and backends ([L17](/ambiguities/#l17), partial), Template Haskell
  ([L18](/ambiguities/#l18), implemented in `140f77c46f`), existential types ([L19](/ambiguities/#l19)),
  visible `forall` in pattern synonyms ([L20](/ambiguities/#l20), implemented in `c7d5574bd0`), boot and
  signature files ([L21](/ambiguities/#l21), implemented in `7610bef4fe`), the totality and positivity
  checks ([L22](/ambiguities/#l22)), and interactions with other GHC extensions
  ([L23](/ambiguities/#l23)).

### Provisional specifications

- Upstream GHC proposal adoption for `-XClassMethodHeaders`
  ([Proposal `#267`](https://github.com/ghc-proposals/ghc-proposals/pull/267))
  and visible `forall` in pattern synonyms
  ([GHC `#23704`](https://gitlab.haskell.org/ghc/ghc/-/issues/23704)).

---

## Credits

The roadmap structure, card titles, upstream statuses, card anchors, and
upstream GHC issue links on this page come from Serokell's
[Dependent Haskell Roadmap (`https://ghc.serokell.io/dh`)](https://ghc.serokell.io/dh),
which builds on the GHC Proposals process and the Dependent Haskell research
program (Gundry, Eisenberg, Weirich, Peyton Jones, Int-Index, and the GHC
community).
