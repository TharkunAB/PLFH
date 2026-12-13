---
title: "Dependent Haskell in GHC"
description: "Full-spectrum dependent types in GHC 10.1 (-XDependentTypes): type-safe web routes as values, runtime monad stacks, type-level case and lambdas, linear protocols, Agda-mode holes, and a 25-chapter textbook running live in WebAssembly."
prev: /
next: /playground/
src: content/Overview.md
playground: true
---

`-XDependentTypes` adds full-spectrum dependent types to GHC 10.1
([`TharkunAB/dependent-ghc`](https://github.com/TharkunAB/dependent-ghc/tree/dependent-haskell)).
Ordinary Haskell datatypes and functions compute inside types directly, while
keeping type erasure by default, separate compilation, and full compatibility
with existing Haskell code.

[Try `GAcoDTs` in your browser](/sized-types/#gacodts). Define a stream by
writing one equation for its head and another for its tail. The
`Data.Stream.Dependent` library uses the same observers, `hd` and `tl`.
[Compiler and library changes](/changelog/)

<div class="hero-actions">
  <a class="hero-btn hero-btn--primary" href="/playground/">Open Playground</a>
  <a class="hero-btn" href="/">Read the Book (25 Chapters)</a>
  <a class="hero-btn" href="/changelog/">Fixes Since Launch</a>
  <a class="hero-btn" href="/roadmap/">Roadmap Status</a>
  <a class="hero-btn" href="/ambiguities/">Ambiguities &amp; Errata</a>
  <a class="hero-btn" href="/plugins/">Plugins</a>
  <a class="hero-btn" href="/system-de/">System DE [WIP]</a>
  <a class="hero-btn" href="https://github.com/TharkunAB/dependent-ghc/tree/dependent-haskell">GHC Fork</a>
</div>

Every module on this page compiles and runs in your browser through WebAssembly
(`wasm32-wasi`). Click **Check in GHCi (Wasm)** on any block, or click **Edit**
and press **`Ctrl/Cmd+Enter`** to change the code and inspect types or evaluate
expressions at the `ghci>` prompt. If you hit a compiler bug, panic, or
unexpected type error while experimenting, please
[file an issue on `TharkunAB/dependent-ghc`](https://github.com/TharkunAB/dependent-ghc/issues).

:::::: {.plfh-walkthrough-scope}

<div id="plfh-showcase-bar" class="plfh-chapter-bar plfh-showcase-sticky"></div>

::::: {.plfh-showcase-act id="act-1" data-act-num="1" data-act-title="By Domain"}

## 1. Real-world Haskell, by domain

Standard Haskell separates compile-time type arguments (`forall a. b` and
`forall a -> b`, erased at runtime) from runtime value arguments (`a -> b`,
invisible to types). `-XDependentTypes` completes the grid with three dependent
quantifiers: retained **`foreach (x :: a) -> b`** (and invisible
`foreach (x :: a). b`) for dependent functions, retained **`some (x :: a) | b`**
for dependent pairs, and erased **`exists (x :: a) | b`** (Proposal `#473`) for
erased existentials.

Pick a domain below to see what disappears when types can inspect ordinary
Haskell values directly. Twenty-six of the 27 modules on this page (and all
25 book chapters) use zero `TypeFamilies`; only Card 3.6 explicitly showcases
`data family` promotion and unlifted kind inference. Every tab compiles and
runs in your browser through WebAssembly, and **Check Part 1 (8 modules)**
above verifies all eight tabs together.

:::: {.plfh-domain-tabs id="domain-showcase"}

::: {.plfh-domain-tab id="tab-routes" data-tab-label="Web & Effects" data-tab-audience="Servant / transformers"}

### 1.1 Web routes as values and runtime monad stacks {#card-servant-stack}

<div class="showcase-credits">
  <strong>Compare with:</strong> <code>Servant</code> (closed-universe routing here; avoids <code>TypeFamilies</code>, <code>Proxy</code>, <code>KnownSymbol</code>) &middot;
  <strong>Features:</strong> <code>foreach</code> (<a href="https://ghc-proposals.readthedocs.io/en/latest/proposals/0378-dependent-type-design.html">#378</a>) &middot;
  Higher-order term-to-<code>Type</code> functions &amp; inline type lambdas (<a href="https://ghc-proposals.readthedocs.io/en/latest/proposals/0242-unsaturated-type-families.html">#242</a>) &middot;
  <code>transformers</code>
</div>

One `Route` value drives three things with zero `TypeFamilies` and zero
type-class boilerplate: documentation (`describeRoute`) is a three-line
function, URL construction (`buildLink (apiRoute UserPost)`) has computed type
`Int -> String -> String` via an ordinary higher-order function `routeType`,
and `dispatch` selects a `transformers` monad stack (`Identity`, `WriterT`, or
`StateT`) from `RunMode` at runtime via `stackM` and `stackOut`. Click
**Check in GHCi (Wasm)** and run `demo`, or swap `Int` and `String` in
`handleUserPost` to trigger a compile error.

*Closed vs. open universe (the Expression Problem):* As noted by `u/AlpMestan`,
this example does not replace Servant's open type classes (`HasServer`,
`HasClient`, `HasDocs`). A closed `Route` datatype (`Lit`, `Cap`, `Get`) makes
new interpreters plain functions, but cannot accept third-party combinators
without editing `Route`; bundling interpreters into a per-combinator record or
GADT flips the trade-off and closes off new downstream interpreters. Solving
both axes of the Expression Problem (open combinators and open interpreters)
still requires open type classes plus a top-level open
`type family ServerT (r :: api) :: Type`, because GHC keeps type-class
dictionaries and function-typed record fields (`api -> Type`) out of type
equality. In that open-universe design, `-XDependentTypes` removes `Proxy`,
`KnownSymbol`, and singleton plumbing so combinators can be ordinary runtime
values (`foreach (r :: api)`).

```haskell
{-# LANGUAGE DependentTypes, ListTuplePuns #-}
module RoutesAndEffects where

import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.State.Strict (StateT, modify', runStateT)
import Control.Monad.Trans.Writer.Strict (WriterT, runWriterT, tell)
import Data.Functor.Identity (Identity (runIdentity))
import Data.Kind (Type)
import Text.Read (readMaybe)

-- 1. Select a monad transformer stack from a runtime value (no TypeFamilies).
data RunMode = PureMode | LoggedMode | MeteredMode

stackM :: RunMode -> Type -> Type
stackM PureMode    = type Identity
stackM LoggedMode  = type (WriterT [String] Identity)
stackM MeteredMode = type (StateT Int (WriterT [String] Identity))

stackOut :: RunMode -> Type -> Type
stackOut PureMode    a = type a
stackOut LoggedMode  a = type (a, [String])
stackOut MeteredMode a = type ((a, Int), [String])

withStackMonad :: foreach (m :: RunMode) -> (Monad (stackM m) => a) -> a
withStackMonad PureMode    k = k
withStackMonad LoggedMode  k = k
withStackMonad MeteredMode k = k

runMode :: foreach (m :: RunMode) -> stackM m a -> stackOut m a
runMode PureMode    act = runIdentity act
runMode LoggedMode  act = runIdentity (runWriterT act)
runMode MeteredMode act = runIdentity (runWriterT (runStateT act 0))

recordHit :: foreach (m :: RunMode) -> String -> stackM m ()
recordHit PureMode    _   = pure ()
recordHit LoggedMode  msg = tell [msg]
recordHit MeteredMode msg = modify' (+ 1) >> lift (tell [msg])

-- 2. Define HTTP routes as ordinary values.
data WireTy = TInt | TString | TBool

interp :: WireTy -> Type
interp TInt    = type Int
interp TString = type String
interp TBool   = type Bool

data Seg  = Users | Posts | Health
data Part = Lit Seg | Cap WireTy

infixr 5 :>
data Route = Part :> Route | Get WireTy

data Endpoint = UserPost | HealthCheck

apiRoute :: Endpoint -> Route
apiRoute UserPost    = Lit Users :> Cap TInt :> Lit Posts :> Cap TString :> Get TBool
apiRoute HealthCheck = Lit Health :> Get TString

-- 3. Higher-order ordinary function + inline type lambdas derive both handler and link types:
routeType :: (WireTy -> Type) -> Route -> Type
routeType ret (Lit _  :> rest) = routeType ret rest
routeType ret (Cap ty :> rest) = (interp ty -> routeType ret rest)
routeType ret (Get res)        = ret res

type HandlerType m r = routeType (\res -> stackM m (Either String (interp res))) r
type LinkType      r = routeType (\_ -> String) r

segPath :: Seg -> String
segPath Users  = "users"
segPath Posts  = "posts"
segPath Health = "health"

wireName :: WireTy -> String
wireName TInt    = "Int"
wireName TString = "String"
wireName TBool   = "Bool"

parseWire :: foreach (t :: WireTy) -> String -> Either String (interp t)
parseWire TInt    raw = maybe (Left ("400: bad Int " ++ raw)) Right (readMaybe raw)
parseWire TString raw = Right raw
parseWire TBool   raw = maybe (Left ("400: bad Bool " ++ raw)) Right (readMaybe raw)

renderWire :: foreach (t :: WireTy) -> interp t -> String
renderWire TInt    n = show n
renderWire TString s = s
renderWire TBool   b = show b

-- Docs: a three-line ordinary function over Route.
describeRoute :: Route -> String
describeRoute (Lit s  :> rest) = "/" ++ segPath s ++ describeRoute rest
describeRoute (Cap ty :> rest) = "/<" ++ wireName ty ++ ">" ++ describeRoute rest
describeRoute (Get res)        = " -> " ++ wireName res

-- Links: GHC computes `buildLink (apiRoute UserPost) :: Int -> String -> String`.
buildLink :: foreach (r :: Route) -> LinkType r
buildLink r = go r ""
  where
    go :: foreach (r' :: Route) -> String -> LinkType r'
    go (Lit s  :> rest) acc = go rest (acc ++ "/" ++ segPath s)
    go (Cap ty :> rest) acc = \val -> go rest (acc ++ "/" ++ renderWire ty val)
    go (Get _)          acc = acc

-- Dispatch: runs in whichever monad stack `m` selects at runtime.
dispatch :: foreach (m :: RunMode) -> foreach (r :: Route)
         -> HandlerType m r -> [String] -> stackOut m (Either String String)
dispatch m r handler path = withStackMonad m (runMode m (go r handler path))
  where
    go :: Monad (stackM m)
       => foreach (r' :: Route) -> HandlerType m r' -> [String]
       -> stackM m (Either String String)
    go (Lit s :> rest) h ps = case ps of
      (p : ps') | p == segPath s -> go rest h ps'
                | otherwise      -> pure (Left ("404: expected /" ++ segPath s))
      []                         -> pure (Left ("404: missing /" ++ segPath s))
    go (Cap ty :> rest) h ps = case ps of
      (p : ps') -> case parseWire ty p of
                     Left err  -> pure (Left err)
                     Right val -> go rest (h val) ps'
      []        -> pure (Left "404: missing segment")
    go (Get res) h ps = case ps of
      [] -> do
        out <- h
        pure (case out of
          Left err  -> Left err
          Right val -> Right (renderWire res val))
      _  -> pure (Left "404: trailing path")

-- One handler runs across PureMode, LoggedMode, and MeteredMode:
handleUserPost :: foreach (m :: RunMode) -> Int -> String -> stackM m (Either String Bool)
handleUserPost m uid slug = withStackMonad m (do
  recordHit m ("GET /users/" ++ show uid ++ "/posts/" ++ slug)
  pure (Right (uid > 0 && not (null slug))))

type DemoOut =
  ( String
  , String
  , Either String String
  , (Either String String, [String])
  , ((Either String String, Int), [String])
  )

demo :: DemoOut
demo =
  ( describeRoute (apiRoute UserPost)
  , buildLink (apiRoute UserPost) 42 "dependent-haskell"
  , dispatch PureMode    (apiRoute UserPost) (handleUserPost PureMode)    req
  , dispatch LoggedMode  (apiRoute UserPost) (handleUserPost LoggedMode)  req
  , dispatch MeteredMode (apiRoute UserPost) (handleUserPost MeteredMode) req
  )
  where
    req = ["users", "42", "posts", "dependent-haskell"]
```

:::

::: {.plfh-domain-tab id="tab-sql" data-tab-label="Typed SQL" data-tab-audience="squeal / beam / vinyl"}

### 1.2 Typed SQL schemas, DDL, and `JOIN` without `TypeFamilies` {#card-typed-sql}

<div class="showcase-credits">
  <strong>Compare with:</strong> <code>squeal</code> / <code>beam</code> / <code>vinyl</code> / <code>Frames</code> (closed-universe schemas; avoids <code>TypeFamilies</code>, <code>KnownSymbol</code>, <code>NP</code>, TH) &middot;
  <strong>Features:</strong> Term-to-<code>Type</code> large elimination &middot; Promoted Prelude <code>(++)</code> &middot; <code>foreach</code>
</div>

One ordinary `List Col` value drives `CREATE TABLE` DDL (`createTableDDL`),
compile-time checked column projection (`getCol`), and `INNER JOIN`
(`joinRow` concatenating schemas with stock `Prelude.(++)`), with zero
`TypeFamilies`. Evaluate `sqlDemo` at the `ghci>` prompt.

```haskell
{-# LANGUAGE DependentTypes, NoListTuplePuns, UndecidableInstances #-}
{-# OPTIONS_GHC -fno-enable-rewrite-rules #-}
module TypedSQL where

import Data.Kind (Type)
import GHC.Tuple (Tuple2)
import GHC.Types (List)

data ColId = CId | CName | CActive
data SqlTy = SInt | SText | SBool
data Col   = MkCol ColId SqlTy

-- Ordinary term-to-Type function maps SQL column types to Haskell types:
sqlVal :: SqlTy -> Type
sqlVal SInt  = type Int
sqlVal SText = type String
sqlVal SBool = type Bool

data Row (s :: List Col) where
  RNil  :: Row []
  RCons :: sqlVal t -> Row rest -> Row (MkCol c t : rest)

data InSchema (col :: Col) (s :: List Col) where
  Here  :: InSchema col (col : rest)
  There :: InSchema col rest -> InSchema col (other : rest)

data Table where
  MkTable :: foreach (s :: List Col) -> List (Row s) -> Table

colName :: ColId -> String
colName CId     = "id"
colName CName   = "name"
colName CActive = "active"

sqlTypeName :: SqlTy -> String
sqlTypeName SInt  = "INT"
sqlTypeName SText = "TEXT"
sqlTypeName SBool = "BOOL"

createTableDDL :: String -> List Col -> String
createTableDDL tbl cols = "CREATE TABLE " ++ tbl ++ " (" ++ go cols ++ ");"
  where
    go []                 = ""
    go [MkCol c t]        = colName c ++ " " ++ sqlTypeName t
    go (MkCol c t : rest) = colName c ++ " " ++ sqlTypeName t ++ ", " ++ go rest

getCol :: InSchema (MkCol c t) s -> Row s -> sqlVal t
getCol Here      (RCons v _)    = v
getCol (There p) (RCons _ rest) = getCol p rest

-- INNER JOIN combines two row schemas directly with stock Prelude (++):
joinRow :: Row s1 -> Row s2 -> Row (s1 ++ s2)
joinRow RNil         r2 = r2
joinRow (RCons v r1) r2 = RCons v (joinRow r1 r2)

type UserSchema = [MkCol CId SInt, MkCol CName SText, MkCol CActive SBool]

userRows :: List (Row UserSchema)
userRows =
  [ RCons 1 (RCons "Ada"   (RCons True RNil))
  , RCons 2 (RCons "Grace" (RCons True RNil))
  ]

usersTable :: Table
usersTable = MkTable [MkCol CId SInt, MkCol CName SText, MkCol CActive SBool] userRows

tableDDL :: String -> Table -> String
tableDDL name (MkTable s _) = createTableDDL name s

sqlDemo :: Tuple2 String (List String)
sqlDemo =
  ( tableDDL "users" usersTable
  , map (getCol (There Here)) userRows
  )
```

:::

::: {.plfh-domain-tab id="tab-effects" data-tab-label="Effect Stacks" data-tab-audience="mtl / effectful"}

### 1.3 Composable `transformers` stacks from an ordinary `[Eff]` without `TypeFamilies` {#card-effects}

<div class="showcase-credits">
  <strong>Compare with:</strong> <code>mtl</code> / <code>polysemy</code> / <code>effectful</code> (closed <code>Eff</code> list with explicit <code>Has</code> witnesses; avoids <code>TypeFamilies</code> and <em>O</em>(<em>n</em>&sup2;) lifting instances) &middot;
  <strong>Features:</strong> <code>foreach (es :: [Eff])</code> &middot; Higher-kinded term-to-<code>Type</code> functions &middot; <code>transformers</code>
</div>

Pass any list of effects (`[EEnv, ECount, ELog]`) as an ordinary value.
Ordinary functions `stackM` and `stackOut` compute the nested `transformers`
stack and its result type with zero `TypeFamilies`, `runStack` peels each layer
at runtime, and `Has e es` lifts `askEff`, `tickEff`, and `tellEff`
structurally without `mtl` instances or overlapping type classes. Evaluate
`effDemo` at the `ghci>` prompt.

```haskell
{-# LANGUAGE DependentTypes, ListTuplePuns #-}
module EffectStack where

import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.Reader (ReaderT, ask, runReaderT)
import Control.Monad.Trans.State.Strict (StateT, modify', runStateT)
import Control.Monad.Trans.Writer.Strict (WriterT, runWriterT, tell)
import Data.Functor.Identity (Identity (runIdentity))
import Data.Kind (Type)

data Eff = EEnv | ECount | ELog

-- Ordinary higher-kinded term-to-Type functions (no TypeFamilies):
stackM :: [Eff] -> Type -> Type
stackM []            = type Identity
stackM (EEnv   : es) = type (ReaderT String (stackM es))
stackM (ECount : es) = type (StateT  Int    (stackM es))
stackM (ELog   : es) = type (WriterT [String] (stackM es))

outStep :: Eff -> Type -> Type
outStep EEnv   a = type a
outStep ECount a = type (a, Int)
outStep ELog   a = type (a, [String])

stackOut :: [Eff] -> Type -> Type
stackOut []       a = type a
stackOut (e : es) a = type (stackOut es (outStep e a))

withMonad :: foreach (es :: [Eff]) -> (Monad (stackM es) => r) -> r
withMonad []            k = k
withMonad (EEnv   : es) k = withMonad es k
withMonad (ECount : es) k = withMonad es k
withMonad (ELog   : es) k = withMonad es k

runStack :: foreach (es :: [Eff]) -> String -> stackM es a -> stackOut es a
runStack []            _   m = runIdentity m
runStack (EEnv   : es) env m = runStack es env (runReaderT m env)
runStack (ECount : es) env m = runStack es env (runStateT  m 0)
runStack (ELog   : es) env m = runStack es env (runWriterT m)

-- Explicit structural witness avoids O(n^2) mtl lifting instances for a closed Eff list:
data Has (e :: Eff) (es :: [Eff]) where
  Here  :: Has e (e : es)
  There :: Has e es -> Has e (x : es)

liftStep :: foreach (x :: Eff) (es :: [Eff])
         -> (Monad (stackM es) => stackM es a -> stackM (x : es) a)
liftStep EEnv   _ m = lift m
liftStep ECount _ m = lift m
liftStep ELog   _ m = lift m

askEff :: foreach (es :: [Eff]) -> Has EEnv es -> stackM es String
askEff []       h = case h of {}
askEff (x : es) h = case x of
  EEnv   -> case h of { Here -> withMonad es ask; There p -> withMonad es (liftStep EEnv es (askEff es p)) }
  ECount -> case h of { There p -> withMonad es (liftStep ECount es (askEff es p)) }
  ELog   -> case h of { There p -> withMonad es (liftStep ELog es (askEff es p)) }

tickEff :: foreach (es :: [Eff]) -> Has ECount es -> stackM es ()
tickEff []       h = case h of {}
tickEff (x : es) h = case x of
  EEnv   -> case h of { There p -> withMonad es (liftStep EEnv es (tickEff es p)) }
  ECount -> case h of { Here -> withMonad es (modify' (+ 1)); There p -> withMonad es (liftStep ECount es (tickEff es p)) }
  ELog   -> case h of { There p -> withMonad es (liftStep ELog es (tickEff es p)) }

tellEff :: foreach (es :: [Eff]) -> Has ELog es -> String -> stackM es ()
tellEff []       h _   = case h of {}
tellEff (x : es) h msg = case x of
  EEnv   -> case h of { There p -> withMonad es (liftStep EEnv es (tellEff es p msg)) }
  ECount -> case h of { There p -> withMonad es (liftStep ECount es (tellEff es p msg)) }
  ELog   -> case h of { Here -> withMonad es (tell [msg]); There p -> withMonad es (liftStep ELog es (tellEff es p msg)) }

-- One polymorphic worker runs in any stack containing EEnv, ECount, and ELog:
worker :: foreach (es :: [Eff])
       -> Has EEnv es -> Has ECount es -> Has ELog es
       -> stackM es String
worker es hEnv hCount hLog = withMonad es (do
  env <- askEff es hEnv
  tellEff es hLog ("boot:" ++ env)
  tickEff es hCount
  tickEff es hCount
  tellEff es hLog "done"
  pure ("ok@" ++ env))

effDemo :: ((String, Int), [String])
effDemo = runStack [EEnv, ECount, ELog] "prod"
  (worker [EEnv, ECount, ELog] Here (There Here) (There (There Here)))
```

:::

::: {.plfh-domain-tab id="tab-protocols" data-tab-label="Linear Protocols" data-tab-audience="typed-protocols"}

### 1.4 Session-typed network protocol with linear `foreach` {#card-linear}

<div class="showcase-credits">
  <strong>Compare with:</strong> <code>typed-protocols</code> (single protocol without <code>StateToken</code>, <code>PeerHasAgency</code>, or <code>exclusionLemma</code> boilerplate) &middot;
  <strong>Proposals:</strong> <a href="https://ghc-proposals.readthedocs.io/en/latest/proposals/0111-linear-types.html">#111 Linear Types</a> &middot;
  <a href="https://ghc-proposals.readthedocs.io/en/latest/proposals/0378-dependent-type-design.html#quantifiers">#378 §4.4</a>
</div>

Dependent `foreach` binders combine directly with `-XLinearTypes`. An ordinary
promoted function (`agency`) enforces turn-taking while linear
`Chan from %1 -> Chan to` guarantees every channel handle is consumed once:
sending in `StDone`, reusing `c1`, or forgetting `closeChan` all fail at
compile time. Evaluate `runSession` at the `ghci>` prompt.

```haskell
{-# LANGUAGE DependentTypes, LinearTypes, ListTuplePuns #-}
module LinearProtocol where

import Data.Type.Equality ((:~:) (Refl))

data Ur a where
  Ur :: a -> Ur a

data ProtoState = StInit | StAuthed | StDone
data Agency     = ClientTurn | Closed

-- Ordinary promoted function avoids StateToken / PeerHasAgency / exclusionLemma boilerplate:
agency :: ProtoState -> Agency
agency StInit   = ClientTurn
agency StAuthed = ClientTurn
agency StDone   = Closed

type Payload (st :: ProtoState) = case st of
  StInit   -> String
  StAuthed -> Int
  StDone   -> ()

data Msg (from :: ProtoState) (to :: ProtoState) where
  MLogin  :: Payload StInit   -> Msg StInit   StAuthed
  MQuery  :: Payload StAuthed -> Msg StAuthed StAuthed
  MLogout ::                     Msg StAuthed StDone

data Chan (st :: ProtoState) = MkChan (Ur [String])

-- Linear retained transition: consumes `from` and `Chan from` once,
-- and statically requires `agency from :~: ClientTurn`.
send :: foreach (from %1 :: ProtoState)
     -> (agency from :~: ClientTurn)
     -> Msg from to -> Chan from %1 -> Chan to
send StInit   Refl (MLogin tok) (MkChan (Ur log0)) = MkChan (Ur (("AUTH "  ++ tok)      : log0))
send StAuthed Refl (MQuery qid) (MkChan (Ur log0)) = MkChan (Ur (("QUERY " ++ show qid) : log0))
send StAuthed Refl MLogout      (MkChan (Ur log0)) = MkChan (Ur ("BYE"                  : log0))

closeChan :: Chan StDone %1 -> [String]
closeChan (MkChan (Ur log0)) = reverse log0

runSession :: [String]
runSession =
  let c0 = MkChan (Ur []) :: Chan StInit
      c1 = send StInit   Refl (MLogin "tok-42") c0
      c2 = send StAuthed Refl (MQuery 7)        c1
      c3 = send StAuthed Refl MLogout           c2
  in closeChan c3
```

:::

::: {.plfh-domain-tab id="tab-nets" data-tab-label="Neural Nets" data-tab-audience="grenade / hmatrix"}

### 1.5 Shape-checked neural networks and constructive tensor reshapes {#card-nets}

<div class="showcase-credits">
  <strong>Compare with:</strong> <code>grenade</code> / <code>hmatrix</code> / <code>vector-sized</code> (shape-level plumbing without <code>KnownNat</code>, <code>SingI</code>, solver plugins, or <code>unsafeCoerce</code>; uses Peano <code>Vec</code> for clarity) &middot;
  <strong>Features:</strong> <code>Data.Vec.Dependent</code> &middot; <code>Data.Nat.Dependent.Properties</code> (<code>mulComm</code>)
</div>

Matrix multiplication (`matVec`) and multi-layer networks (`Net inp out`) track
dimensions with ordinary Peano `Nat` numerals and `Vec`, rejecting mismatched
weight matrices at compile time. `reshapeTranspose` transports
`Vec Double (mul r c)` to `Vec Double (mul c r)` in one line with
`dependent-base`'s constructively proved `mulComm`, without `TypeFamilies` or a
bespoke `ghc-typelits` solver plugin. Evaluate `netDemo` at the `ghci>` prompt.

```haskell
{-# LANGUAGE DependentTypes, ListTuplePuns #-}
module TypedNet where

import Data.Nat.Dependent (Nat (..), mul (..))
import Data.Nat.Dependent.Properties (mulComm)
import Data.Type.Equality.Dependent (rewrite)
import Data.Vec.Dependent (Vec (..), appendVec, foldrVec, mapVec, toListVec, zipWithVec)

type Matrix r c = Vec (Vec Double c) r

dot :: Vec Double n -> Vec Double n -> Double
dot xs ys = foldrVec (+) 0 (zipWithVec (*) xs ys)

-- Dimension-checked dense layer (mismatched weights fail at compile time):
matVec :: Matrix out inp -> Vec Double inp -> Vec Double out
matVec weights x = mapVec (`dot` x) weights

data Net (inp :: Nat) (out :: Nat) where
  NId    :: Net n n
  NDense :: Matrix h i -> Net h o -> Net i o

forward :: Net i o -> Vec Double i -> Vec Double o
forward NId          x = x
forward (NDense w n) x = forward n (mapVec (max 0) (matVec w x))

-- Flatten a matrix into a vector of length `mul r c`:
flatten :: foreach (r c :: Nat) -> Matrix r c -> Vec Double (mul r c)
flatten Zero     _ VNil           = VNil
flatten (Succ r) c (VCons row rs) = appendVec row (flatten r c rs)

-- Constructive reshape via dependent-base's proved `mulComm` (no ghc-typelits plugin needed):
reshapeTranspose :: foreach (r c :: Nat) -> Vec Double (mul r c) -> Vec Double (mul c r)
reshapeTranspose r c v = rewrite (mulComm r c) v

layer1 :: Matrix 2 3
layer1 =
  VCons (VCons 1.0 (VCons 2.0 (VCons (-1.0) VNil)))
 (VCons (VCons 0.5 (VCons (-1.0) (VCons 2.0 VNil))) VNil)

layer2 :: Matrix 1 2
layer2 = VCons (VCons 2.0 (VCons 3.0 VNil)) VNil

sampleNet :: Net 3 1
sampleNet = NDense layer1 (NDense layer2 NId)

netDemo :: ([Double], [Double])
netDemo =
  ( toListVec (forward sampleNet (VCons 1.0 (VCons 1.0 (VCons 1.0 VNil))))
  , toListVec (reshapeTranspose 2 3 (flatten 2 3 layer1))
  )
```

:::

::: {.plfh-domain-tab id="tab-codecs" data-tab-label="Wire Codecs" data-tab-audience="autodocodec / aeson"}

### 1.6 Self-documenting wire codec and schema framing without `TypeFamilies` {#card-codecs}

<div class="showcase-credits">
  <strong>Compare with:</strong> <code>autodocodec</code> / <code>aeson-schemas</code> (closed-universe single-source schema + codec; avoids <code>TypeFamilies</code>) &middot;
  <strong>Features:</strong> Term-to-<code>Type</code> large elimination &middot; Constructive schema associativity
</div>

One `Schema` value with ordinary `String` field names drives the payload type
(`payload :: Schema -> Type`, with zero `TypeFamilies`), documentation
(`docSchema`), encoder (`encode`), and decoder (`decode`). Constructive
associativity (`appendSchemaAssoc`) is consumed directly by `reassocPacket` to
re-frame concatenated packet schemas without copying wire tokens. Evaluate
`codecDemo` at the `ghci>` prompt.

```haskell
{-# LANGUAGE DependentTypes, ListTuplePuns #-}
module CheckedCodec where

import Data.Kind (Type)
import Data.Type.Equality.Dependent ((:~:) (Refl), cong, rewrite)

data Schema = SEnd | SInt String Schema | SBool String Schema

-- 1. Ordinary term-to-Type function computes the Haskell payload type (no TypeFamilies):
payload :: Schema -> Type
payload SEnd        = type ()
payload (SInt  _ r) = type (Int,  payload r)
payload (SBool _ r) = type (Bool, payload r)

-- 2. Documentation from the same Schema value:
docSchema :: Schema -> String
docSchema SEnd        = "{}"
docSchema (SInt  f r) = f ++ ":int, "  ++ docSchema r
docSchema (SBool f r) = f ++ ":bool, " ++ docSchema r

data Tok = TokInt Int | TokBool Bool deriving (Eq, Show)

-- 3. Bidirectional wire codec sharing one Schema value:
encode :: foreach (s :: Schema) -> payload s -> [Tok]
encode SEnd        ()      = []
encode (SInt  _ r) (n, xs) = TokInt  n : encode r xs
encode (SBool _ r) (b, xs) = TokBool b : encode r xs

decode :: foreach (s :: Schema) -> [Tok] -> Either String (payload s)
decode SEnd        []               = Right ()
decode SEnd        _                = Left "trailing tokens"
decode (SInt  _ r) (TokInt  n : ts) = fmap (\xs -> (n, xs)) (decode r ts)
decode (SBool _ r) (TokBool b : ts) = fmap (\xs -> (b, xs)) (decode r ts)
decode (SInt  f _) _                = Left ("expected int for "  ++ f)
decode (SBool f _) _                = Left ("expected bool for " ++ f)

-- 4. Schema concatenation + constructive associativity used to re-frame packets:
appendSchema :: Schema -> Schema -> Schema
appendSchema SEnd        s2 = s2
appendSchema (SInt  f r) s2 = SInt  f (appendSchema r s2)
appendSchema (SBool f r) s2 = SBool f (appendSchema r s2)

appendSchemaAssoc :: foreach (a b c :: Schema)
                  -> appendSchema (appendSchema a b) c :~: appendSchema a (appendSchema b c)
appendSchemaAssoc SEnd        _ _ = Refl
appendSchemaAssoc (SInt  f r) b c = cong (SInt  f) (appendSchemaAssoc r b c)
appendSchemaAssoc (SBool f r) b c = cong (SBool f) (appendSchemaAssoc r b c)

newtype Packet (s :: Schema) = MkPacket { unPacket :: [Tok] } deriving Show

reassocPacket :: foreach (a b c :: Schema)
              -> Packet (appendSchema (appendSchema a b) c)
              -> Packet (appendSchema a (appendSchema b c))
reassocPacket a b c p = rewrite (appendSchemaAssoc a b c) p

codecDemo :: (String, [Tok], Either String (Int, (Bool, (Int, ()))))
codecDemo =
  let wire = encode (SInt "id" (SBool "active" (SInt "score" SEnd))) (7, (True, (99, ())))
      pkt  = reassocPacket (SInt "id" SEnd) (SBool "active" SEnd) (SInt "score" SEnd) (MkPacket wire)
  in ( docSchema (SInt "id" (SBool "active" (SInt "score" SEnd)))
     , unPacket pkt
     , decode (SInt "id" (SBool "active" (SInt "score" SEnd))) (unPacket pkt)
     )
```

:::

::: {.plfh-domain-tab id="tab-units" data-tab-label="Units of Measure" data-tab-audience="dimensional / uom-plugin"}

### 1.7 Physical units of measure without `uom-plugin` or `TypeFamilies` {#card-units}

<div class="showcase-credits">
  <strong>Compare with:</strong> <code>dimensional</code> / <code>units</code> / <code>uom-plugin</code> (fixed m/s dimensions with explicit constructive proofs; avoids <code>TypeFamilies</code> and a custom <code>TcPlugin</code>) &middot;
  <strong>Features:</strong> Stock <code>plus</code> &amp; <code>minus</code> &middot; Constructive <code>plusComm</code> &amp; <code>minusDiag</code>
</div>

Adding meters to seconds (`dist +! time`) fails at compile time with
`GHC-83865`. Each zero-cost `Qty mp mn sp sn` tracks numerator and denominator
exponents ($m^{mp - mn} \cdot s^{sp - sn}$) using ordinary `plus` and `minus`
from `dependent-base`, with zero `TypeFamilies` or `KnownNat` plumbing.
`commUnit` and `cancelSelf` prove commutativity and inverse cancellation
constructively for all dimensions via `plusComm` and `minusDiag`, without
writing a custom units-of-measure plugin. Evaluate `physicsDemo` at the `ghci>`
prompt.

```haskell
{-# LANGUAGE DependentTypes, ListTuplePuns #-}
module UnitsOfMeasure where

import Data.Nat.Dependent (Nat (..), minus (..), plus (..))
import Data.Nat.Dependent.Properties (minusDiag, plusComm)
import Data.Type.Equality.Dependent (rewrite)

-- Zero-cost quantity indexed by numerator/denominator exponents: m^(mp - mn) * s^(sp - sn).
newtype Qty (mp :: Nat) (mn :: Nat) (sp :: Nat) (sn :: Nat) = Qty { unQty :: Double }
  deriving Show

type Scalar = Qty 0 0 0 0
type Meter  = Qty 1 0 0 0
type Sec    = Qty 0 0 1 0
type Speed  = Qty 1 0 0 1  -- m^1 * s^-1

-- Adding incompatible units (e.g. `dist +! time`) fails at compile time with GHC-83865:
(+!) :: Qty mp mn sp sn -> Qty mp mn sp sn -> Qty mp mn sp sn
Qty x +! Qty y = Qty (x + y)

(*!) :: Qty mp1 mn1 sp1 sn1 -> Qty mp2 mn2 sp2 sn2
     -> Qty (plus mp1 mp2) (plus mn1 mn2) (plus sp1 sp2) (plus sn1 sn2)
Qty x *! Qty y = Qty (x * y)

(/!) :: Qty mp1 mn1 sp1 sn1 -> Qty mp2 mn2 sp2 sn2
     -> Qty (plus mp1 mn2) (plus mn1 mp2) (plus sp1 sn2) (plus sn1 sp2)
Qty x /! Qty y = Qty (x / y)

-- Cancel common powers in numerator and denominator using stock `minus`:
normalize :: Qty mp mn sp sn -> Qty (minus mp mn) (minus mn mp) (minus sp sn) (minus sn sp)
normalize (Qty x) = Qty x

-- Constructive commutativity and self-cancellation for ALL dimensions via dependent-base:
commUnit :: foreach (mp1 mn1 sp1 sn1 mp2 mn2 sp2 sn2 :: Nat)
         -> Qty (plus mp1 mp2) (plus mn1 mn2) (plus sp1 sp2) (plus sn1 sn2)
         -> Qty (plus mp2 mp1) (plus mn2 mn1) (plus sp2 sp1) (plus sn2 sn1)
commUnit mp1 mn1 sp1 sn1 mp2 mn2 sp2 sn2 q =
  rewrite (plusComm mp1 mp2) (rewrite (plusComm mn1 mn2)
    (rewrite (plusComm sp1 sp2) (rewrite (plusComm sn1 sn2) q)))

cancelSelf :: foreach (mp mn sp sn :: Nat)
           -> Qty (plus mp mn) (plus mn mp) (plus sp sn) (plus sn sp)
           -> Scalar
cancelSelf mp mn sp sn q =
  rewrite (plusComm mn mp)
    (rewrite (plusComm sn sp)
      (rewrite (minusDiag (plus mp mn))
        (rewrite (minusDiag (plus sp sn)) (normalize q))))

physicsDemo :: (Double, Double)
physicsDemo =
  let dist  = Qty 100.0 :: Meter
      time  = Qty 10.0  :: Sec
      speed = normalize (dist /! time) :: Speed
      ratio = cancelSelf 1 0 0 0 (dist /! dist)
  in (unQty speed, unQty ratio)
```

:::

::: {.plfh-domain-tab id="tab-printf" data-tab-label="Type-Safe Printf" data-tab-audience="Text.Printf"}

### 1.8 Type-safe `printf` without `TypeFamilies` {#card-printf}

<div class="showcase-credits">
  <strong>Compare with:</strong> <code>Text.Printf</code> (structured <code>Fmt</code> values without runtime format-string errors or polyvariadic type classes) &middot;
  <strong>Proposal:</strong> <a href="https://ghc-proposals.readthedocs.io/en/latest/proposals/0378-dependent-type-design.html#dependent-application-and-the-static-subset">#378 §4.7 Dependent Application</a>
</div>

An ordinary Haskell function `fmtType :: Fmt -> Type` computes both the arity
and argument types of `printf` directly from a `Fmt` value, with zero
`TypeFamilies`. GHC checks that `"Haskell" :: String` and `25 :: Int` match
`S` followed by `D` and rejects mismatched arguments at compile time. Evaluate
`greeting` at the `ghci>` prompt.

```haskell
{-# LANGUAGE DependentTypes, ListTuplePuns #-}
module Printf where

import Data.Kind (Type)

data Fmt
  = End
  | Lit String Fmt
  | D Fmt
  | S Fmt

-- Ordinary term-to-Type function (no `type family` or `type (...)` wrappers):
fmtType :: Fmt -> Type
fmtType End       = String
fmtType (Lit _ r) = fmtType r
fmtType (D r)     = (Int -> fmtType r)
fmtType (S r)     = (String -> fmtType r)

printf :: foreach (f :: Fmt) -> fmtType f
printf f = go f ""
  where
    go :: foreach (f' :: Fmt) -> String -> fmtType f'
    go End       acc = acc
    go (Lit s r) acc = go r (acc ++ s)
    go (D r)     acc = \n -> go r (acc ++ show n)
    go (S r)     acc = \s -> go r (acc ++ s)

-- GHC checks that `"Haskell" :: String` and `25 :: Int` match `S` followed by `D`:
greeting :: String
greeting = printf (Lit "Hello " (S (Lit ", " (D (Lit " chapters checked!" End))))) "Haskell" 25
```

:::

::::

:::::

::::: {.plfh-showcase-act id="act-2" data-act-num="2" data-act-title="Quantifiers & Data"}

## 2. Retained quantifiers, dependent pairs, records, and runtime types

This section walks through the core building blocks of `-XDependentTypes`:
retained `foreach` (written `∏` under `-XUnicodeSyntax`), dependent pairs
(`some`), dependent records, runtime `Type` matching, and GADT refutation.

### 2.1 Retained `foreach`, Peano arithmetic, and decimal numerals {#card-nat}

<div class="showcase-credits">
  <strong>Proposals:</strong>
  <a href="https://ghc-proposals.readthedocs.io/en/latest/proposals/0378-dependent-type-design.html#quantifiers">#378 §4.4–4.5 Quantifiers</a> &middot;
  <a href="https://ghc-proposals.readthedocs.io/en/latest/proposals/0364-unify-natural.html">#364 Unify <code>Nat</code> &amp; <code>Natural</code></a>
</div>

When a function takes `foreach (m :: Nat) -> plus m Zero :~: m`, pattern
matching on `m` refines `m` inside the return type. In the `Zero` clause, GHC
reduces `plus Zero Zero` to `Zero`, so `Refl` checks directly. In the `Succ m`
clause, GHC reduces `plus (Succ m) Zero` to `Succ (plus m Zero)`, and the
recursive call proves the inner equality. Ordinary Peano functions (`plus`) and
decimal literals (`2 + 3`) work at both the term and type levels without a
separate `type family` or singleton copy.

```haskell
{-# LANGUAGE DependentTypes #-}
module Peano where

import Data.Nat.Dependent (Nat (..), natToInt, plus (..), type (+))
import Data.Type.Equality.Dependent ((:~:) (Refl), cong)

-- Decimal numerals and (+) reduce directly at the type level:
twoPlusThree :: (2 + 3 :: Nat) :~: 5
twoPlusThree = Refl

-- Pattern matching on a retained `foreach` argument refines the return type:
plusIdentityR :: foreach (m :: Nat) -> plus m Zero :~: m
plusIdentityR Zero     = Refl
plusIdentityR (Succ m) = cong Succ (plusIdentityR m)

-- Multi-binder `foreach (m n p :: Nat)` quantifies three retained naturals at once:
plusAssoc :: foreach (m n p :: Nat) -> plus (plus m n) p :~: plus m (plus n p)
plusAssoc Zero     _ _ = Refl
plusAssoc (Succ m) n p = cong Succ (plusAssoc m n p)

five :: Int
five = natToInt (plus 2 3)
```

### 2.2 Dependent pairs (`some` / `Sigma`) and `OverloadedRecordDot` {#card-sigma}

<div class="showcase-credits">
  <strong>Proposals:</strong>
  <a href="https://ghc-proposals.readthedocs.io/en/latest/proposals/0378-dependent-type-design.html#erasure">#378 §4.2 Predictable Erasure</a> &middot;
  <a href="https://ghc-proposals.readthedocs.io/en/latest/proposals/0282-record-dot-syntax.html">#282 Record Dot Syntax</a>
</div>

A dependent pair type `some (x :: a) | p x` (backed by `GHC.Sigma.Sigma`) pairs
a runtime value `x :: a` with a second value whose type `p x` mentions `x`. For
example, `EvenSigma 6 = some (k :: Nat) | plus k k :~: 6` packages the half `3`
together with the proof that `3 + 3 = 6`, and `SomeVec Char = some (n :: Nat) |
Vec Char n` packages a vector together with its runtime length.

Unlike erased `Exists` (shown in section 4.1), a `some` pair keeps its first
component at runtime. Callers can read `p.first` directly, and a function that
takes a retained pair (`foreach (p :: SomeVec a)`) can project `p.second` at
type `Vec a (first p)`.

```haskell
{-# LANGUAGE DependentTypes, ListTuplePuns, OverloadedRecordDot, UndecidableInstances #-}
module DependentPairs where

import Data.Nat.Dependent (Nat (..), natToInt, plus (..))
import Data.Sigma.Dependent (Sigma (Pair), first)
import Data.Type.Equality ((:~:) (Refl))
import Data.Vec.Dependent (SomeVec, Vec (..), toListVec)
import GHC.Sigma.Projection (second)

-- A dependent pair carrying a witness `k` and a proof that `k + k == n`:
type EvenSigma (n :: Nat) = some (k :: Nat) | plus k k :~: n

halfOfSix :: EvenSigma 6
halfOfSix = Pair 3 Refl

-- Matching `Pair k Refl` exposes both the runtime witness `k` and its equality:
extractHalf :: Int
extractHalf = case halfOfSix of
  Pair k Refl -> natToInt k

-- `SomeVec Char` is `some (n :: Nat) | Vec Char n`: length and payload stay paired.
packedChars :: SomeVec Char
packedChars = Pair 3 (VCons 'd' (VCons 'e' (VCons 'p' VNil)))

-- Because `p` is bound with `foreach`, `p.second` has the dependent type `Vec a (first p)`:
projectVec :: forall a. foreach (p :: SomeVec a) -> Vec a (first p)
projectVec p = p.second

sigmaDemo :: (Int, Int, String)
sigmaDemo = (extractHalf, natToInt packedChars.first, toListVec (projectVec packedChars))
```

### 2.3 Dependent records and type-changing updates {#card-records}

<div class="showcase-credits">
  <strong>Proposals:</strong>
  <a href="https://ghc-proposals.readthedocs.io/en/latest/proposals/0282-record-dot-syntax.html">#282 Record Dot Syntax</a> &middot;
  <a href="https://ghc-proposals.readthedocs.io/en/latest/proposals/0378-dependent-type-design.html">#378 Dependent Types</a>
</div>

Dependent records generalize `Sigma` to named fields: later fields can mention
earlier fields in their types (`rowItems :: Vec a rowLen`), projections work
with `.field`, and record updates can change a type parameter (`SizedRow Int`
to `SizedRow String`) while preserving the stored length `rowLen`.

```haskell
{-# LANGUAGE DependentTypes, ListTuplePuns, OverloadedRecordDot #-}
module DependentRecords where

import Data.Nat.Dependent (Nat (..), natToInt)
import Data.Vec.Dependent (Vec (..), mapVec, toListVec)

data SizedRow a = SizedRow
  { rowLen   :: Nat
  , rowItems :: Vec a rowLen
  }

initialRow :: SizedRow Int
initialRow = SizedRow 3 (VCons 10 (VCons 20 (VCons 30 VNil)))

-- Type-changing record update that keeps `rowLen` intact:
mapRow :: (a -> b) -> SizedRow a -> SizedRow b
mapRow f r = r { rowItems = mapVec f (rowItems r) }

shownRow :: SizedRow String
shownRow = mapRow (show . (* 2)) initialRow

rowSummary :: (Int, [String])
rowSummary = (natToInt shownRow.rowLen, toListVec shownRow.rowItems)
```

### 2.4 Runtime `Type` pattern matching: type-directed JSON {#card-typecase}

<div class="showcase-credits">
  <strong>Proposal:</strong>
  <a href="https://ghc-proposals.readthedocs.io/en/latest/proposals/0378-dependent-type-design.html#phase-distinction">#378 §4.9 Phase Distinction</a>
</div>

A `foreach (a :: Type)` argument retains a type representation at runtime.
Matching on `a` with an ordinary `case` handles both atomic (`Int`, `Bool`)
and compound (`[Char]`, `Maybe Int`, `(Int, Bool)`) type patterns, refining `v
:: a` in every branch without `Typeable` casts, `eqT` pyramids, or type classes.

```haskell
{-# LANGUAGE DependentTypes, ListTuplePuns #-}
module RuntimeTypeJson where

import Data.Kind (Type)

-- Type-directed JSON serializer with compound Type patterns (no Typeable or classes):
toJson :: foreach (a :: Type) -> a -> String
toJson a v = case a of
  Int         -> show v
  Bool        -> if v then "true" else "false"
  [Char]      -> "\"" ++ v ++ "\""
  Maybe Int   -> maybe "null" show v
  (Int, Bool) -> "[" ++ show (fst v) ++ "," ++ toJson Bool (snd v) ++ "]"
  _           -> "\"<opaque>\""

jsonDemo :: [String]
jsonDemo =
  [ toJson Int         42
  , toJson Bool        True
  , toJson [Char]      "dependent haskell"
  , toJson (Maybe Int) (Just 7)
  , toJson (Int, Bool) (3, False)
  , toJson Double      3.14
  ]
```

### 2.5 Off-diagonal GADT refutation (`zipEqualVec`) {#card-refute}

<div class="showcase-credits">
  <strong>Proposals:</strong>
  <a href="https://ghc-proposals.readthedocs.io/en/latest/proposals/0378-dependent-type-design.html#dependent-pattern-match">#378 §4.5</a> &middot;
  <a href="https://ghc-proposals.readthedocs.io/en/latest/proposals/0402-gadt-syntax.html">#402 GADT Syntax</a>
</div>

When two retained lengths `m` and `n` are tied by `m :~: n`, GHC's pattern
match checker refutes the off-diagonal `Zero`/`Succ` and `Succ`/`Zero` cases.
Only the two diagonal equations need to be written.

```haskell
{-# LANGUAGE DependentTypes, ListTuplePuns #-}
module ZipEqual where

import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Vec.Dependent (Vec (..), toListVec)

zipEqualVec :: foreach (m n :: Nat)
            -> Vec a m -> Vec b n -> (m :~: n) -> Vec (a, b) m
zipEqualVec Zero      Zero      VNil         VNil         Refl = VNil
zipEqualVec (Succ m') (Succ n') (VCons x xs) (VCons y ys) Refl =
  VCons (x, y) (zipEqualVec m' n' xs ys Refl)

zippedDemo :: [(Int, Char)]
zippedDemo =
  let two = Succ (Succ Zero)
      xs  = VCons (1 :: Int) (VCons 2 VNil)
      ys  = VCons 'a' (VCons 'b' VNil)
  in toListVec (zipEqualVec two two xs ys Refl)
```

:::::

::::: {.plfh-showcase-act id="act-3" data-act-num="3" data-act-title="Types as Code"}

## 3. Term promotion, type-level expressions, and matchability

Under `-XDependentTypes`, ordinary functions compute inside types alongside
inline `case`, `let`, local `type` synonyms inside term `let`/`where` blocks,
type-level lambdas, explicit matchability (`%M` / `%U` / `%m`), promoted
syntactic sugar (list comprehensions, ranges, `if`, `\case`, operator sections),
promoted classes, signed/floating literals, unlifted kinds, promoted unboxed
sums, and retained `data family` constructors. Cards 3.1–3.5 use zero
`TypeFamilies`; Card 3.6 showcases `data family` promotion and unlifted kind
inference.

### 3.1 Stock `Prelude` lists and open function evaluation {#card-lists}

<div class="showcase-credits">
  <strong>Proposals:</strong>
  <a href="https://github.com/ghc-proposals/ghc-proposals/pull/509">#509 Type-Level Functions</a> &middot;
  <a href="https://ghc-proposals.readthedocs.io/en/latest/proposals/0475-tuple-syntax.html">#475 Non-Punning List &amp; Tuple Syntax</a>
</div>

Ordinary functions on `Prelude` lists (`(++)`, `map`, `Data.List.Dependent.size`)
publish checked source equations in `.hi` interfaces and reduce symbolically
over unknown `foreach` variables. With `NoListTuplePuns` enabled, `[]` and `:`
work directly in types without promotion ticks.

```haskell
{-# LANGUAGE DependentTypes, NoListTuplePuns #-}
{-# OPTIONS_GHC -fno-enable-rewrite-rules #-}
module ListLaws where

import Data.List.Dependent (size (..))
import Data.Nat.Dependent (Nat (..), natToInt, plus (..))
import Data.Type.Equality.Dependent ((:~:) (Refl), cong)
import GHC.Types (List)

appendAssoc :: forall a. foreach (xs ys zs :: List a)
            -> ((xs ++ ys) ++ zs) :~: (xs ++ (ys ++ zs))
appendAssoc []       _  _  = Refl
appendAssoc (x : xs) ys zs = cong (x :) (appendAssoc xs ys zs)

lengthAppend :: forall a. foreach (xs ys :: List a)
             -> size (xs ++ ys) :~: plus (size xs) (size ys)
lengthAppend []       _  = Refl
lengthAppend (_ : xs) ys = cong Succ (lengthAppend xs ys)

lengthMap :: forall a b. foreach (f :: a -> b) -> foreach (xs :: List a)
          -> size (map f xs) :~: size xs
lengthMap _ []       = Refl
lengthMap f (_ : xs) = cong Succ (lengthMap f xs)

demoLen :: Int
demoLen = natToInt (size ("dependent" ++ " haskell"))
```

### 3.2 Type-level `case`, type-level `let`, and local `type` synonyms {#card-type-case-let}

<div class="showcase-credits">
  <strong>Proposal:</strong>
  <a href="https://github.com/ghc-proposals/ghc-proposals/pull/523">#523 Extended <code>let</code></a>
</div>

Type expressions support inline `case` matching (`case isNumeric of True ->
Int; False -> String`) and ordered `let` bindings (`let slot = Maybe a in
(slot, Either String slot)`). Inside term `let` and `where` blocks, non-recursive
local `type` synonyms can capture retained `foreach` variables in scope.

```haskell
{-# LANGUAGE DependentTypes, ListTuplePuns #-}
module TypeCaseLet where

import Data.Nat.Dependent (Nat (..))
import Data.Vec.Dependent (Vec (..))

-- 1. Type-level `case`: branch on a promoted value directly inside a type.
type FieldType (isNumeric :: Bool) = case isNumeric of
  True  -> Int
  False -> String

defaultField :: foreach (isNumeric :: Bool) -> FieldType isNumeric
defaultField True  = 42
defaultField False = "default"

-- 2. Type-level `let`: name an intermediate type and reuse it in the result.
type SyncedPair a =
  let slot = Maybe a
  in (slot, Either String slot)

sampleSynced :: SyncedPair Int
sampleSynced = (Just 7, Right (Just 7))

-- 3. Local `type` synonyms inside term `let` / `where` blocks (#523),
--    capturing the retained `foreach` variable `n`.
localTypeSynDemo :: (Int, String, SyncedPair Int, Int)
localTypeSynDemo =
  let type PairOf a = (a, a)
      p :: PairOf Int
      p = (20, 22)
  in (defaultField True, defaultField False, sampleSynced, addPair (Succ Zero) p)
  where
    addPair :: foreach (n :: Nat) -> (Int, Int) -> Int
    addPair n (u, v) =
      let v1 :: LocalVec Int
          v1 = VCons (u + v) (replicateZero n)
      in case v1 of
           VCons total _ -> total
      where
        type LocalVec b = Vec b (Succ n)
        replicateZero :: foreach (m :: Nat) -> Vec Int m
        replicateZero Zero     = VNil
        replicateZero (Succ k) = VCons 0 (replicateZero k)
```

### 3.3 Type-level lambdas, higher-order forms, and matchability (`%M`, `%U`, `%m`) {#card-type-lambda}

<div class="showcase-credits">
  <strong>Proposals &amp; paper:</strong>
  <a href="https://ghc-proposals.readthedocs.io/en/latest/proposals/0242-unsaturated-type-families.html">#242 Unsaturated Type Families</a>
  (Kiss et al., <a href="https://doi.org/10.1145/3341706">ICFP 2019</a>) &middot;
  <a href="https://ghc-proposals.readthedocs.io/en/latest/proposals/0281-visible-forall.html">#281 Visible <code>forall</code></a> &middot;
  <a href="https://ghc-proposals.readthedocs.io/en/latest/proposals/0370-modifiers.html">#370 Modifiers</a>
</div>

GHC distinguishes two kinds of type-level arrows. A **matchable** arrow (`a %M
-> b`) is injective and generative, such as `Maybe` or `Succ`: if `f x ~ f y`,
GHC concludes `x ~ y`. An **unmatchable** arrow (`a %U -> b`) allows arbitrary
computation, including type-level lambdas (`\t -> Either String (Maybe t)`) and
partially applied promoted functions (`plus 1`).

In higher-kinded data libraries (`barbies`, `vinyl`, `singletons`), passing a
composed wrapper to a record requires `Compose`/`Identity` newtypes or
`TyFun`/`@@` defunctionalization because standard `Type -> Type` is restricted
to matchable constructors. Here `Form (f :: Type %U -> Type)` accepts inline
type-level lambdas directly, `Prelude.map (plus 1)` promotes without a
`type family`, and matchability-polymorphic `cong` (`a %m -> b`) handles `%M`,
`%U`, and operator sections uniformly.

```haskell
{-# LANGUAGE DependentTypes, NoListTuplePuns #-}
{-# OPTIONS_GHC -fno-enable-rewrite-rules #-}
module FormValidation where

import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Type.Equality.Dependent ((:~:) (Refl), cong)
import GHC.Matchability (M, U)
import GHC.Types (List)

-- Ordinary Prelude.map promotes with partial applications and inline type lambdas (no type family):
type Incremented = map (plus 1) [Zero, Succ Zero, Succ (Succ Zero)]
type Doubled     = map (\n -> plus n n) [Zero, Succ Zero, Succ (Succ Zero)]
type ConstLabels = map (\_ -> String) [Int, Bool, Char]

incProof :: Incremented :~: [Succ Zero, Succ (Succ Zero), Succ (Succ (Succ Zero))]
incProof = Refl

dblProof :: Doubled :~: [Zero, Succ (Succ Zero), Succ (Succ (Succ (Succ Zero)))]
dblProof = Refl

constProof :: ConstLabels :~: [String, String, String]
constProof = Refl

-- `%U` (unmatchable): accepts inline type-level lambdas directly, with no Compose/TyFun:
data Form (f :: Type %U -> Type) (ts :: List Type) where
  FNil  :: Form f []
  FCons :: f t -> Form f ts -> Form f (t : ts)

type OptField    = \t -> Maybe t
type ValidField  = \t -> Either String t
type StagedField = \t -> Either String (Maybe t)

type PartialForm   ts = Form OptField ts
type ValidatedForm ts = Form ValidField ts
type StagedForm    ts = Form StagedField ts

type UserFields = [String, Int, Bool]

requireFields :: List String -> PartialForm ts -> ValidatedForm ts
requireFields _        FNil            = FNil
requireFields (l : ls) (FCons mv rest) =
  FCons (maybe (Left ("Missing " ++ l)) Right mv) (requireFields ls rest)
requireFields []       (FCons mv rest) =
  FCons (maybe (Left "Missing field") Right mv) (requireFields [] rest)

sampleValidated :: ValidatedForm UserFields
sampleValidated =
  requireFields ["name", "age", "active"]
    (FCons (Just "Ada") (FCons Nothing (FCons (Just True) FNil)))

sampleStaged :: StagedForm UserFields
sampleStaged =
  FCons (Right (Just "Ada")) (FCons (Left "invalid") (FCons (Right Nothing) FNil))

-- `%M` (matchable): accepts injective constructors (`Maybe`), rejects lambdas.
data BoxM (f :: Type %M -> Type) (a :: Type) = MkBoxM (f a)

boxedMaybe :: BoxM Maybe Int
boxedMaybe = MkBoxM (Just 42)

-- Matchability-polymorphic `cong` (`a %m -> b`) handles `%M`, `%U`, and sections uniformly:
congMatchable :: forall (m n :: Nat). m :~: n -> Succ m :~: Succ n
congMatchable eq = cong Succ eq

congUnmatchable :: forall (n p :: Nat). foreach (m :: Nat)
                -> n :~: p -> plus m n :~: plus m p
congUnmatchable m eq = cong (plus m) eq

congConsLeft :: forall a (x :: a) (ys1 ys2 :: List a).
                ys1 :~: ys2 -> (x : ys1) :~: (x : ys2)
congConsLeft eq = cong (x :) eq
```

### 3.4 Promoted syntactic sugar and signed/floating literals {#card-promoted-sugar}

<div class="showcase-credits">
  <strong>Roadmap cards:</strong>
  <a href="https://ghc.serokell.io/dh#promote-syntactic-sugar">Promote syntactic sugar</a> &middot;
  <a href="https://ghc.serokell.io/dh#promote-literals">Promote literals</a> &middot;
  Zero <code>TypeFamilies</code>
</div>

Waves 16–18 closed **Promote syntactic sugar** and **Promote literals**
(bringing [Roadmap Status](/roadmap/) to **51 / 56 closed**). Types directly
evaluate guarded list comprehensions (`[b | b <- [False .. True], b]`), ranges,
`if`, operator sections, and `\case` (`-XLambdaCase`), alongside negative `Int`
and `Double` literals — all without `TypeFamilies`.

```haskell
{-# LANGUAGE DependentTypes, LambdaCase, NegativeLiterals, NoListTuplePuns #-}
module PromotedSugar where

import Data.List (List)
import Data.Type.Equality ((:~:) (Refl))

-- 1. Type-level list comprehensions, ranges, guards, `if`, sections, and `\case` (no TypeFamilies!):
type Selected = [b | b <- [False .. True], b]

onlyTrue :: Selected :~: [True]
onlyTrue = Refl

boolOr :: Bool -> Bool -> Bool
boolOr True  _ = True
boolOr False b = b

leftSection :: forall (b :: Bool). (False `boolOr`) b :~: b
leftSection = Refl

openCaseVsIf ::
  foreach (b :: Bool) ->
  ((\case { True -> False; False -> True }) b) :~: (if b then False else True)
openCaseVsIf True  = Refl
openCaseVsIf False = Refl

-- 2. Signed and floating-point literals in types:
negIntEq :: (-7 :: Int) :~: (-7 :: Int)
negIntEq = Refl

negDoubleEq :: (-3.5 :: Double) :~: (-3.5 :: Double)
negDoubleEq = Refl

demoSugar :: List Bool
demoSugar = [b | b <- [False .. True], b]
```

### 3.5 Promoted type classes, `deriving (Eq, Ord)`, and `-XClassMethodHeaders` {#card-promoted-classes}

<div class="showcase-credits">
  <strong>Roadmap cards:</strong>
  <a href="https://ghc.serokell.io/dh#promote-classes">Promote classes</a> &middot;
  <a href="https://ghc.serokell.io/dh#visible-class-variables">Visible class variables</a> (<code>-XClassMethodHeaders</code>, #267) &middot;
  <a href="/ambiguities/#l5">L5</a> &middot;
  Zero <code>TypeFamilies</code>
</div>

Wave 18 closed **Promote classes**: stock `deriving (Eq, Ord)` methods
(`compare`, `min`, `max`), polymorphic and constrained instances (`Weight a =>
Weight (Maybe a)`), boxed `Int` class results, GADT-refined scoped class
arguments, and polymorphic `Functor` `fmap` all reduce directly in types with
zero `TypeFamilies`, alongside `-XClassMethodHeaders` for visible type
parameters directly in method signatures (no `Proxy` or `AllowAmbiguousTypes`).

```haskell
{-# LANGUAGE ClassMethodHeaders, DependentTypes, ListTuplePuns #-}
module PromotedClasses where

import Data.Nat.Dependent (Nat (..))
import Data.Type.Equality ((:~:) (Refl))

-- 1. Stock `deriving (Eq, Ord)` methods (`compare`, `min`, `max`) compute directly in types:
data Color = Red | Green | Blue
  deriving (Eq, Ord, Show)

compareColorProof :: compare Red Blue :~: LT
compareColorProof = Refl

minColorProof :: min Green Blue :~: Green
minColorProof = Refl

maxColorProof :: max Green Red :~: Green
maxColorProof = Refl

-- 2. Polymorphic and constrained instances promote without TypeFamilies:
class Weight a where
  weight :: a -> Nat

instance Weight Bool where
  weight False = Succ Zero
  weight True  = Succ (Succ Zero)

instance Weight a => Weight (Maybe a) where
  weight Nothing  = Zero
  weight (Just x) = Succ (weight x)

maybeWeightProof :: weight (Just True) :~: 3
maybeWeightProof = Refl

-- 3. Boxed `Int` class results and GADT-refined scoped class arguments:
class Labelled a where
  labelCost :: a -> Int

instance Labelled Bool where
  labelCost False = 4
  labelCost True  = 12

labelCostProof :: labelCost True :~: 12
labelCostProof = Refl

data IsBool a where
  YesBool :: IsBool Bool

data Budget (n :: Int) = MkBudget Int

refinedClassCall ::
  Labelled a =>
  IsBool a ->
  foreach (b :: a) ->
  Budget (labelCost b) ->
  Int
refinedClassCall YesBool b (MkBudget x) = case b of
  True  -> x + 1
  False -> x

-- 4. Polymorphic `Functor` `fmap` computes in types across `Maybe` and `[]`:
fmapMaybeProof :: fmap not (Just True) :~: Just False
fmapMaybeProof = Refl

fmapListProof :: fmap not [True, False] :~: [False, True]
fmapListProof = Refl

-- 5. `-XClassMethodHeaders` (provisional Proposal #267): visible class parameter directly in the method header:
class TypeBits a where
  typeBits a :: Int

instance TypeBits Bool where
  typeBits Bool = 1

instance TypeBits Int where
  typeBits Int = 64

instance TypeBits a => TypeBits (Maybe a) where
  typeBits (Maybe a) = typeBits a + 1

demoClasses :: (Int, Int, Ordering, (Int, Int, Int))
demoClasses =
  ( refinedClassCall YesBool True (MkBudget 11)
  , refinedClassCall YesBool False (MkBudget 4)
  , compare Red Blue
  , (typeBits Bool, typeBits Int, typeBits (Maybe Int))
  )
```

### 3.6 Unlifted kinds, promoted unboxed sums, primitive readback, and retained data families {#card-unboxed-families}

<div class="showcase-credits">
  <strong>Roadmap cards:</strong>
  <a href="https://ghc.serokell.io/dh#promote-unboxed-types">Promote unboxed types</a> &middot;
  <a href="https://ghc.serokell.io/dh#data-family-promotion">Data family promotion</a> &middot;
  <a href="/ambiguities/#c5">C5</a>, <a href="/ambiguities/#e4">E4</a>, <a href="/ambiguities/#l8">L8</a>
</div>

Wave 18 closed both **Promote unboxed types** and **Data family promotion**:
closed type families infer unlifted kinds (`UnliftedType`, `TYPE IntRep`)
automatically; promoted unboxed sums use expression-arm syntax (`(# | 7# | #)`);
open functions read back primitive `Int#`, `Word#`, `Char#`, `Float#`, and
`Double#` literals (including signed `-0.0##`); and retained `data family`
constructors with `foreach` fields, late existential binders, and refined GADT
results promote directly into types.

```haskell
{-# LANGUAGE DependentTypes, MagicHash, TypeFamilies #-}
{-# LANGUAGE UnboxedSums, UnboxedTuples, UnliftedDatatypes, UnliftedNewtypes #-}
module UnboxedAndFamilies where

import Data.Kind (Type)
import Data.Type.Equality ((:~:) (Refl))
import GHC.Exts (Char#, Double#, Float#, Int#, RuntimeRep (IntRep), TYPE, UnliftedType, Word#)

-- Representation-polymorphic propositional equality for unlifted kinds:
type EqU :: forall {r} {k :: TYPE r}. k -> k -> Type
data EqU x y where
  ReflU :: forall {r} {k :: TYPE r} {x :: k}. EqU x x

-- 1. Unlifted datatypes, unlifted newtypes, and unlifted kind inference in closed families:
newtype UBox :: TYPE IntRep where
  UBox :: Int# -> UBox

type family Unbox x where
  Unbox ('UBox n) = n

unboxProof :: EqU (Unbox ('UBox 42#)) 42#
unboxProof = ReflU

data UNat :: UnliftedType where
  UZero :: UNat
  USucc :: UNat -> UNat

type family UPred x where
  UPred (USucc n) = n

unliftedProof :: EqU (UPred (USucc UZero)) UZero
unliftedProof = ReflU

-- 2. Promoted unboxed sum arm syntax `(# x | #)` and `(# | y | #)` in types:
type Ternary = (# Bool | Int# | Char# #)

type family IsSeven (v :: Ternary) :: Bool where
  IsSeven (# | 7# | #) = True
  IsSeven _            = False

middleSumProof :: IsSeven (# | 7# | #) :~: True
middleSumProof = Refl

-- 3. Open primitive literal readback across Int#, Word#, Char#, Float#, Double#:
signedPrim :: Bool -> Int#
signedPrim _ = -7#

unsignedPrim :: Bool -> Word#
unsignedPrim _ = 8##

charPrim :: Bool -> Char#
charPrim _ = 'q'#

floatPrim :: Bool -> Float#
floatPrim _ = 1.5#

negZeroPrim :: Bool -> Double#
negZeroPrim _ = -0.0##

primReadbackProof ::
  forall (b :: Bool).
  (EqU (signedPrim b) -7#, EqU (unsignedPrim b) 8##, EqU (charPrim b) 'q'#, EqU (floatPrim b) 1.5#, EqU (negZeroPrim b) -0.0##)
primReadbackProof = (ReflU, ReflU, ReflU, ReflU, ReflU)

-- 4. Promoted retained data-family constructors with existential/late binders & refined results:
data family Tagged a
data instance Tagged (Maybe a) where
  Fixed :: foreach (b :: Bool) -> Tagged (Maybe Int)
  Entry :: foreach (b :: Bool) -> forall a. a -> Tagged (Maybe a)

type TagFlag :: forall a. Tagged (Maybe a) -> Bool
type family TagFlag t where
  TagFlag ('Fixed b)    = b
  TagFlag ('Entry b _x) = b

familyFlagProof :: TagFlag ('Fixed True) :~: True
familyFlagProof = Refl

entryFlagProof :: TagFlag ('Entry False 'True) :~: False
entryFlagProof = Refl

readEntry :: Tagged (Maybe Int) -> Int
readEntry (Fixed True)    = 1
readEntry (Fixed False)   = 0
readEntry (Entry True n)  = n
readEntry (Entry False n) = negate n

demoUnboxed :: (Int, Int)
demoUnboxed = (readEntry (Fixed True), readEntry (Entry True 42))
```

:::::

::::: {.plfh-showcase-act id="act-4" data-act-num="4" data-act-title="Exists & Libraries"}

## 4. Erased existentials, `dependent-base`, and `dependent-math`

[`TharkunAB/dependent-libraries`](https://github.com/TharkunAB/dependent-libraries)
(documented in [Dependent Libraries](/dependent-libraries/)) builds a
standard library directly on stock `Prelude` types (`Bool`, `Maybe`, `Either`,
`(,)`, `[a]`, `(:~:)`, `Void`) and compiles `.hi` interfaces that ordinary
`Haskell2010` modules can import without enabling `-XDependentTypes`. All eight
packages (`dependent-base`, `dependent-linear`, `dependent-math`,
`dependent-containers`, `dependent-array`, `dependent-transformers`,
`dependent-mtl`, and `dependent-stm`) are preloaded in the browser WebAssembly
bundle.

### 4.1 Erased existentials (`GHC.Exists` & `Data.Exists.Dependent`) {#card-exists}

<div class="showcase-credits">
  <strong>Proposals:</strong>
  <a href="https://github.com/ghc-proposals/ghc-proposals/pull/473">#473 Existential Types</a> &middot;
  <a href="https://ghc-proposals.readthedocs.io/en/latest/proposals/0581-namespace-specified-imports.html">#581 Namespace-Specified Imports</a>
</div>

Proposal `#473` separates retained dependent pairs (`some` / `Sigma`) from
erased existential packages (`Exists p = exists x | p x`). In an `Exists`
package, the hidden witness is erased before runtime: callers can use a packed
type class dictionary (`Show a /\ a`) or apply a polymorphic transformation
(`mapExists`), but cannot branch on the hidden type or read a runtime length
tag.

```haskell
{-# LANGUAGE DependentTypes, ListTuplePuns #-}
module ExistsDemo where

import Data.Char (toUpper)
import Data.Exists.Dependent
  ( Witness (Witness)
  , data Pack
  , mapExists
  , type (/\) (MkCPair)
  , withEvidence
  , withExists
  )
import Data.Nat.Dependent (Nat (..))
import Data.Vec.Dependent (Vec (..), mapVec, toListVec)
import GHC.Exists (Exists)

-- Pack a value together with its `Show` dictionary under an erased type `a`.
-- At runtime only the dictionary and value exist; the type `a` is erased.
newtype ShowEntry a = ShowEntry (Show a /\ a)
newtype AnyShow = AnyShow (Exists ShowEntry)

packShow :: forall a. Show a => a -> AnyShow
packShow x = AnyShow (Pack (type a) (ShowEntry (MkCPair x)))

renderShow :: AnyShow -> String
renderShow (AnyShow item) =
  withExists item (\_ (ShowEntry paired) -> withEvidence paired show)

-- Compare erased `Exists (Vec Char)` with retained `SomeVec Char` (`Sigma`):
-- the length `2` is erased at runtime, yet `mapExists` still transforms the vector.
hiddenWord :: Exists (Vec Char)
hiddenWord = Pack (type (Succ (Succ Zero))) (VCons 'o' (VCons 'k' VNil))

shoutWord :: Exists (Vec Char)
shoutWord = mapExists (\_ xs -> mapVec toUpper xs) hiddenWord

existsDemo :: ([String], String, Bool)
existsDemo =
  let items = [packShow (42 :: Int), packShow True, packShow "haskell"]
      witOk = case Witness @Nat of Witness -> True
  in (map renderShow items, withExists shoutWord (\_ xs -> toListVec xs), witOk)
```

### 4.2 First-class dependent composition `(.)` {#card-dep-compose}

<div class="showcase-credits">
  <strong>Package:</strong>
  <a href="https://github.com/TharkunAB/dependent-libraries"><code>TharkunAB/dependent-libraries</code></a> &middot;
  <a href="/dependent-libraries/#datafunctiondependent"><code>Data.Function.Dependent</code></a>
</div>

`Data.Function.Dependent.(.)` generalizes `Prelude.(.)` to dependent consumers
whose return type mentions `f x`. The same `(.)` composes equality proofs
(`plusZero . Succ`), indexed vector producers (`(.) zeros (plus 1)`), functions
passed to `cong` (`cong (Succ . plus m)`), and ordinary `Int -> Int` functions.

```haskell
{-# LANGUAGE DependentTypes, ListTuplePuns #-}
{-# OPTIONS_GHC -fno-enable-rewrite-rules #-}
module DepCompose where

import Prelude hiding ((.))
import Data.Function.Dependent ((.))
import Data.Nat.Dependent (Nat (..), natToInt, plus (..))
import Data.Nat.Dependent.Properties (plusZero)
import Data.Type.Equality.Dependent ((:~:) (Refl), cong)
import Data.Vec.Dependent (Vec (..), toListVec)

zeros :: foreach (n :: Nat) -> Vec Nat n
zeros Zero     = VNil
zeros (Succ n) = VCons Zero (zeros n)

-- Dependent vector producer composed with ordinary arithmetic:
zerosPlus1 :: foreach (n :: Nat) -> Vec Nat (plus 1 n)
zerosPlus1 = (.) zeros (plus 1)

-- Dependent equality proof composed directly with `Succ`:
plusIdSucc :: foreach (n :: Nat) -> plus (Succ n) Zero :~: Succ n
plusIdSucc = plusZero . Succ

-- Composed function passed directly to matchability-polymorphic `cong`:
congSuccPlus :: foreach (m :: Nat)
             -> forall (x y :: Nat). x :~: y -> Succ (plus m x) :~: Succ (plus m y)
congSuccPlus m eq = cong (Succ . plus m) eq

-- Ordinary non-dependent composition uses the same `(.)`:
ordinaryCompose :: (Int -> Int) -> (Int -> Int) -> Int -> Int
ordinaryCompose g f = g . f

composeDemo :: ([Int], Int)
composeDemo = (map natToInt (toListVec (zerosPlus1 2)), ordinaryCompose (* 2) (+ 1) 20)
```

### 4.3 Length-indexed `Vec` and bounded `Fin` indexing {#card-vec-fin}

<div class="showcase-credits">
  <strong>Package:</strong>
  <a href="https://github.com/TharkunAB/dependent-libraries"><code>TharkunAB/dependent-libraries</code></a> &middot;
  <a href="/dependent-libraries/#datavecdependent"><code>Data.Vec.Dependent</code></a> &middot;
  <a href="/dependent-libraries/#datafindependent"><code>Data.Fin.Dependent</code></a>
</div>

`Data.Vec.Dependent` and `Data.Fin.Dependent` pair length-checked operations
(`appendVec`, `zipVec`, total `lookupVec`) with runtime list conversions
(`packListVec`, `toListVec`). `Fin` keeps distinct constructors `FZ` and `FS`
(no partial `Num` instance) while offering compile-time bounds-checked numerals
via `fin 1` and `#2` (`-XOverloadedLabels`): out-of-bounds literals fail at
compile time.

```haskell
{-# LANGUAGE DependentTypes, ListTuplePuns, OverloadedLabels #-}
module VecFin where

import Data.Fin.Dependent (Fin (..), fin)
import Data.Nat.Dependent (Nat (..), natToInt)
import Data.Sigma.Dependent (Sigma (Pair))
import Data.Vec.Dependent
  ( Vec (..)
  , appendVec
  , headVec
  , lookupVec
  , mapVec
  , packListVec
  , toListVec
  , zipVec
  )

left :: Vec String 2
left = VCons "dependent" (VCons "haskell" VNil)

right :: Vec String 1
right = VCons "works" VNil

combined :: Vec String 3
combined = appendVec left right

-- Bounds-checked Fin numerals (`fin 1`, `#2` via OverloadedLabels) alongside `FS FZ`:
secondWord :: String
secondWord = lookupVec (fin 1) combined

thirdWord :: String
thirdWord = lookupVec #2 combined

tagged :: Vec (String, Int) 3
tagged = zipVec combined (mapVec length combined)

packAndRead :: [a] -> (Int, [a])
packAndRead xs = case packListVec xs of
  Pair n v -> (natToInt n, toListVec v)

firstAndPacked :: (String, (Int, String))
firstAndPacked = (headVec combined, packAndRead "plfh")
```

### 4.4 A monad is just a monoid in the category of endofunctors {#card-monad-endofunctors}

<div class="showcase-credits">
  <strong>Self-contained proof</strong> &middot;
  Full library:
  <a href="https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-math/src/Data/Category/Monad/Dependent.hs"><code>Data.Category.Monad.Dependent</code></a>
  (<code>dependent-math</code>, preloaded) &middot;
  <a href="/dependent-libraries/#dependent-math">Dependent Libraries</a>
</div>

Haskell's favorite folklore slogan, proved from first principles right here in
one file with **zero `TypeFamilies`**, **zero `DataKinds`**, and **zero
postulates**. We define `data MonoidObj` once, generically over **any**
monoidal category `hom` (passing morphism constructors directly as kind
parameters, with a strictly-positive extensional equality `eqMor`), and build
the monoidal category of endofunctors `[C, C]` (`EndoMor`, unit `IdE`, tensor
`CompE`) over **any** base category `base` via relational big-step evaluation
(`EvalObj`, `EvalMap`, `EvalEndo`). Two first-class Dependent Haskell
functions, `monadToMonoid` and `monoidToMonad`, prove the two-way equivalence
between `CatMonad` on `base` and `MonoidObj` in `[base, base]`. At the bottom,
ordinary promoted functions (`plus` and `joinMaybe`) drive `EvalH` (proved
deterministic by `evalDet`), and the exact same `MonoidObj` type holds both the
ordinary Haskell monoid `(Nat, 0, +)` in `(Type, (), (,))` and
`monadToMonoid haskLaws maybeFunctor maybeMonad` for `Maybe` in `[Hask, Hask]`.
(The preloaded `dependent-math` package extends this construction to `List`,
`Reader`, adjunctions, Kleisli, and Eilenberg-Moore categories.) Click **Check
in GHCi (Wasm)** and run `demoMonoids` at the `ghci>` prompt:

```haskell
{-# LANGUAGE AllowAmbiguousTypes, DependentTypes, GADTs, ListTuplePuns,
             PolyKinds, RankNTypes, StandaloneKindSignatures,
             TypeApplications #-}
module MonadIsMonoid where

import Data.Kind (Type)
import Data.Nat.Dependent (Nat (..), natToInt, plus (..))
import Data.Nat.Dependent.Properties (plusAssoc, plusZero)
import Data.Type.Equality.Dependent ((:~:) (Refl), cong)

-- --------------------------------------------------------------------------
-- 1. MonoidObject in ANY monoidal category (zero TypeFamilies, zero DataKinds)
-- --------------------------------------------------------------------------

type MonoidObj ::
  forall {obj :: Type}.
  forall (hom :: obj -> obj -> Type) (unit :: obj) (tens :: obj -> obj -> obj) ->
  (forall a. hom a a) ->
  (forall b c a. hom b c -> hom a b -> hom a c) ->
  (forall a c b d. hom a c -> hom b d -> hom (tens a b) (tens c d)) ->
  (forall a. hom (tens unit a) a) ->
  (forall a. hom (tens a unit) a) ->
  (forall a b c. hom (tens (tens a b) c) (tens a (tens b c))) ->
  (forall (a :: obj) (b :: obj) -> hom a b -> hom a b -> Type) ->
  forall (m :: obj) -> hom unit m -> hom (tens m m) m -> Type
data MonoidObj hom unit tens idM compM tensM lUnitM rUnitM assocM eqMor m eta mu = MkMonoidObj
  { monoidLUnit :: eqMor (tens unit m) m (compM mu (tensM eta idM)) lUnitM
  , monoidRUnit :: eqMor (tens m unit) m (compM mu (tensM idM eta)) rUnitM
  , monoidAssoc :: eqMor (tens (tens m m) m) m
                     (compM mu (tensM mu idM))
                     (compM mu (compM (tensM idM mu) assocM))
  }

-- --------------------------------------------------------------------------
-- 2. The monoidal category of endofunctors [C, C] over ANY base category C
-- --------------------------------------------------------------------------

data Endo = IdE | BaseE | CompE Endo Endo

data EndoMor (f :: Endo) (g :: Endo) where
  EtaN   :: EndoMor IdE BaseE
  MuN    :: EndoMor (CompE BaseE BaseE) BaseE
  IdN    :: EndoMor f f
  CompN  :: EndoMor g h -> EndoMor f g -> EndoMor f h
  TensN  :: EndoMor f h -> EndoMor g k -> EndoMor (CompE f g) (CompE h k)
  LUnitN :: EndoMor (CompE IdE f) f
  RUnitN :: EndoMor (CompE f IdE) f
  AssocN :: EndoMor (CompE (CompE f g) h) (CompE f (CompE g h))

-- Relational action of endofunctors on objects, morphisms, and components:
type EvalObj :: forall {obj :: Type}. (obj -> obj) -> Endo -> obj -> obj -> Type
data EvalObj fObj e a b where
  ObjId   :: EvalObj fObj IdE a a
  ObjBase :: EvalObj fObj BaseE a (fObj a)
  ObjComp :: EvalObj fObj h a b -> EvalObj fObj g b c -> EvalObj fObj (CompE g h) a c

type EvalMap ::
  forall {obj :: Type}. forall (base :: obj -> obj -> Type) (fObj :: obj -> obj) ->
  (forall a b. base a b -> base (fObj a) (fObj b)) ->
  Endo -> forall {a} {b} {fa} {fb}. base a b -> base fa fb -> Type
data EvalMap base fObj fMap e m r where
  MapId   :: forall {obj} {base :: obj -> obj -> Type} {fObj}
                    {fMap :: forall x y. base x y -> base (fObj x) (fObj y)} {a} {b} {m :: base a b}.
             EvalMap base fObj fMap IdE m m
  MapBase :: forall {obj} {base :: obj -> obj -> Type} {fObj}
                    {fMap :: forall x y. base x y -> base (fObj x) (fObj y)} {a} {b} {m :: base a b}.
             EvalMap base fObj fMap BaseE m (fMap m)
  MapComp :: forall {obj} {base :: obj -> obj -> Type} {fObj}
                    {fMap :: forall x y. base x y -> base (fObj x) (fObj y)}
                    {g} {h} {a} {b} {a1} {b1} {a2} {b2} {m :: base a b} {r1 :: base a1 b1} {r2 :: base a2 b2}.
             EvalMap base fObj fMap h m r1 -> EvalMap base fObj fMap g r1 r2 ->
             EvalMap base fObj fMap (CompE g h) m r2

-- Horizontal composition: (beta (x) alpha)_a = beta_{K a} . F(alpha_a)
type EvalEndo ::
  forall {obj :: Type}. forall (base :: obj -> obj -> Type) (fObj :: obj -> obj) ->
  (forall a. base a a) -> (forall b c a. base b c -> base a b -> base a c) ->
  (forall a b. base a b -> base (fObj a) (fObj b)) ->
  (forall a. base a (fObj a)) -> (forall a. base (fObj (fObj a)) (fObj a)) ->
  forall {f} {g}. EndoMor f g -> obj -> forall {fa} {ga}. base fa ga -> Type
data EvalEndo base fObj idB compB fMap etaB muB phi a r where
  EvalEtaN   :: forall {obj} {base :: obj -> obj -> Type} {fObj}
                       {idB :: forall x. base x x} {compB :: forall y z x. base y z -> base x y -> base x z}
                       {fMap :: forall x y. base x y -> base (fObj x) (fObj y)}
                       {etaB :: forall x. base x (fObj x)} {muB :: forall x. base (fObj (fObj x)) (fObj x)} {a}.
                EvalEndo base fObj idB compB fMap etaB muB EtaN a (etaB @a)
  EvalMuN    :: forall {obj} {base :: obj -> obj -> Type} {fObj}
                       {idB :: forall x. base x x} {compB :: forall y z x. base y z -> base x y -> base x z}
                       {fMap :: forall x y. base x y -> base (fObj x) (fObj y)}
                       {etaB :: forall x. base x (fObj x)} {muB :: forall x. base (fObj (fObj x)) (fObj x)} {a}.
                EvalEndo base fObj idB compB fMap etaB muB MuN a (muB @a)
  EvalIdN    :: forall {obj} {base :: obj -> obj -> Type} {fObj}
                       {idB :: forall x. base x x} {compB :: forall y z x. base y z -> base x y -> base x z}
                       {fMap :: forall x y. base x y -> base (fObj x) (fObj y)}
                       {etaB :: forall x. base x (fObj x)} {muB :: forall x. base (fObj (fObj x)) (fObj x)}
                       {f} {a} {fa}.
                EvalObj fObj f a fa ->
                EvalEndo base fObj idB compB fMap etaB muB (IdN @f) a (idB @fa)
  EvalCompN  :: forall {obj} {base :: obj -> obj -> Type} {fObj}
                       {idB :: forall x. base x x} {compB :: forall y z x. base y z -> base x y -> base x z}
                       {fMap :: forall x y. base x y -> base (fObj x) (fObj y)}
                       {etaB :: forall x. base x (fObj x)} {muB :: forall x. base (fObj (fObj x)) (fObj x)}
                       {f} {g} {h} {a} {fa} {ga} {ha} {p :: EndoMor f g} {q :: EndoMor g h}
                       {m1 :: base fa ga} {m2 :: base ga ha}.
                EvalEndo base fObj idB compB fMap etaB muB p a m1 ->
                EvalEndo base fObj idB compB fMap etaB muB q a m2 ->
                EvalEndo base fObj idB compB fMap etaB muB (CompN q p) a (compB m2 m1)
  EvalTensN  :: forall {obj} {base :: obj -> obj -> Type} {fObj}
                       {idB :: forall x. base x x} {compB :: forall y z x. base y z -> base x y -> base x z}
                       {fMap :: forall x y. base x y -> base (fObj x) (fObj y)}
                       {etaB :: forall x. base x (fObj x)} {muB :: forall x. base (fObj (fObj x)) (fObj x)}
                       {f} {h} {g} {k} {a} {ga} {ka} {fga} {fka} {hka}
                       {beta :: EndoMor f h} {alpha :: EndoMor g k}
                       {m1 :: base ga ka} {fm1 :: base fga fka} {m2 :: base fka hka}.
                EvalEndo base fObj idB compB fMap etaB muB alpha a m1 ->
                EvalMap  base fObj fMap f m1 fm1 ->
                EvalEndo base fObj idB compB fMap etaB muB beta ka m2 ->
                EvalEndo base fObj idB compB fMap etaB muB (TensN beta alpha) a (compB m2 fm1)
  EvalLUnitN :: forall {obj} {base :: obj -> obj -> Type} {fObj}
                       {idB :: forall x. base x x} {compB :: forall y z x. base y z -> base x y -> base x z}
                       {fMap :: forall x y. base x y -> base (fObj x) (fObj y)}
                       {etaB :: forall x. base x (fObj x)} {muB :: forall x. base (fObj (fObj x)) (fObj x)}
                       {f} {a} {fa}.
                EvalObj fObj f a fa ->
                EvalEndo base fObj idB compB fMap etaB muB (LUnitN @f) a (idB @fa)
  EvalRUnitN :: forall {obj} {base :: obj -> obj -> Type} {fObj}
                       {idB :: forall x. base x x} {compB :: forall y z x. base y z -> base x y -> base x z}
                       {fMap :: forall x y. base x y -> base (fObj x) (fObj y)}
                       {etaB :: forall x. base x (fObj x)} {muB :: forall x. base (fObj (fObj x)) (fObj x)}
                       {f} {a} {fa}.
                EvalObj fObj f a fa ->
                EvalEndo base fObj idB compB fMap etaB muB (RUnitN @f) a (idB @fa)
  EvalAssocN :: forall {obj} {base :: obj -> obj -> Type} {fObj}
                       {idB :: forall x. base x x} {compB :: forall y z x. base y z -> base x y -> base x z}
                       {fMap :: forall x y. base x y -> base (fObj x) (fObj y)}
                       {etaB :: forall x. base x (fObj x)} {muB :: forall x. base (fObj (fObj x)) (fObj x)}
                       {f} {g} {h} {a} {ha} {gha} {fgha}.
                EvalObj fObj h a ha -> EvalObj fObj g ha gha -> EvalObj fObj f gha fgha ->
                EvalEndo base fObj idB compB fMap etaB muB (AssocN @f @g @h) a (idB @fgha)

type EndoEq ::
  forall {obj :: Type}. forall (base :: obj -> obj -> Type) (fObj :: obj -> obj) ->
  (forall a. base a a) -> (forall b c a. base b c -> base a b -> base a c) ->
  (forall a b. base a b -> base (fObj a) (fObj b)) ->
  (forall a. base a (fObj a)) -> (forall a. base (fObj (fObj a)) (fObj a)) ->
  (forall (a :: obj) (b :: obj) -> base a b -> base a b -> Type) ->
  forall (f :: Endo) (g :: Endo) -> EndoMor f g -> EndoMor f g -> Type
newtype EndoEq base fObj idB compB fMap etaB muB eqB f g alpha beta = MkEndoEq
  (forall a {fa} {ga} (m1 :: base fa ga) (m2 :: base fa ga).
     EvalObj fObj f a fa -> EvalObj fObj g a ga ->
     EvalEndo base fObj idB compB fMap etaB muB alpha a m1 ->
     EvalEndo base fObj idB compB fMap etaB muB beta  a m2 ->
     eqB fa ga m1 m2)

-- --------------------------------------------------------------------------
-- 3. Theorem: in ANY category C, a Monad IS a MonoidObj in [C, C]
-- --------------------------------------------------------------------------

type CatLaws :: forall {obj :: Type}. forall (base :: obj -> obj -> Type) ->
  (forall a. base a a) -> (forall b c a. base b c -> base a b -> base a c) ->
  (forall (a :: obj) (b :: obj) -> base a b -> base a b -> Type) -> Type
data CatLaws base idB compB eqB = MkCatLaws
  { symE   :: forall {a} {b} {f :: base a b} {g :: base a b}. eqB a b f g -> eqB a b g f
  , transE :: forall {a} {b} {f :: base a b} {g :: base a b} {h :: base a b}.
              eqB a b f g -> eqB a b g h -> eqB a b f h
  , congL  :: forall {a} {b} {c} (g :: base b c) {f1 :: base a b} {f2 :: base a b}.
              eqB a b f1 f2 -> eqB a c (compB g f1) (compB g f2)
  , idL    :: forall {a} {b} (f :: base a b). eqB a b (compB idB f) f
  , idR    :: forall {a} {b} (f :: base a b). eqB a b (compB f idB) f
  }

type FunctorLaws :: forall {obj :: Type}. forall (base :: obj -> obj -> Type) (fObj :: obj -> obj) ->
  (forall a. base a a) -> (forall a b. base a b -> base (fObj a) (fObj b)) ->
  (forall (a :: obj) (b :: obj) -> base a b -> base a b -> Type) -> Type
data FunctorLaws base fObj idB fMap eqB = MkFunctorLaws
  { fId   :: forall a. eqB (fObj a) (fObj a) (fMap (idB @a)) (idB @(fObj a))
  , fCong :: forall {a} {b} {m1 :: base a b} {m2 :: base a b}.
             eqB a b m1 m2 -> eqB (fObj a) (fObj b) (fMap m1) (fMap m2)
  }

type CatMonad :: forall {obj :: Type}. forall (base :: obj -> obj -> Type) (fObj :: obj -> obj) ->
  (forall a. base a a) -> (forall b c a. base b c -> base a b -> base a c) ->
  (forall a b. base a b -> base (fObj a) (fObj b)) ->
  (forall a. base a (fObj a)) -> (forall a. base (fObj (fObj a)) (fObj a)) ->
  (forall (a :: obj) (b :: obj) -> base a b -> base a b -> Type) -> Type
data CatMonad base fObj idB compB fMap etaB muB eqB = MkCatMonad
  { monadLUnit :: forall a. eqB (fObj a) (fObj a) (compB muB etaB) idB
  , monadRUnit :: forall a. eqB (fObj a) (fObj a) (compB muB (fMap etaB)) idB
  , monadAssoc :: forall a. eqB (fObj (fObj (fObj a))) (fObj a) (compB muB muB) (compB muB (fMap muB))
  }

-- Direction 1: every CatMonad on ANY category base IS a MonoidObj in [base, base]!
monadToMonoid ::
  forall {obj} {base :: obj -> obj -> Type} {fObj :: obj -> obj}
         {idB :: forall a. base a a} {compB :: forall b c a. base b c -> base a b -> base a c}
         {fMap :: forall a b. base a b -> base (fObj a) (fObj b)}
         {etaB :: forall a. base a (fObj a)} {muB :: forall a. base (fObj (fObj a)) (fObj a)}
         {eqB :: forall (a :: obj) (b :: obj) -> base a b -> base a b -> Type}.
  CatLaws base idB compB eqB ->
  FunctorLaws base fObj idB fMap eqB ->
  CatMonad base fObj idB compB fMap etaB muB eqB ->
  MonoidObj EndoMor IdE CompE IdN CompN TensN LUnitN RUnitN AssocN
            (EndoEq base fObj idB compB fMap etaB muB eqB) BaseE EtaN MuN
monadToMonoid cat fun mnd = MkMonoidObj
  { monoidLUnit = MkEndoEq (\ @a (ObjComp ObjBase ObjId) ObjBase
      (EvalCompN (EvalTensN (EvalIdN ObjBase) MapId EvalEtaN) EvalMuN) (EvalLUnitN ObjBase) ->
      transE cat (congL cat @(muB @a) (idR cat @(etaB @(fObj a)))) (monadLUnit mnd @a))
  , monoidRUnit = MkEndoEq (\ @a (ObjComp ObjId ObjBase) ObjBase
      (EvalCompN (EvalTensN EvalEtaN MapBase (EvalIdN ObjBase)) EvalMuN) (EvalRUnitN ObjBase) ->
      transE cat (congL cat @(muB @a) (idL cat @(fMap (etaB @a)))) (monadRUnit mnd @a))
  , monoidAssoc = MkEndoEq (\ @a (ObjComp ObjBase (ObjComp ObjBase ObjBase)) ObjBase
      (EvalCompN (EvalTensN (EvalIdN ObjBase) (MapComp MapBase MapBase) EvalMuN) EvalMuN)
      (EvalCompN (EvalCompN (EvalAssocN ObjBase ObjBase ObjBase)
                            (EvalTensN EvalMuN MapBase (EvalIdN ObjBase))) EvalMuN) ->
      let ffId = transE cat (fCong fun (fId fun @(fObj a))) (fId fun @(fObj (fObj a)))
          lhs  = congL cat @(muB @a) (transE cat (congL cat @(muB @(fObj a)) ffId) (idR cat @(muB @(fObj a))))
          rhs  = congL cat @(muB @a)
                   (transE cat (idR cat @(compB (idB @(fObj (fObj a))) (fMap (muB @a))))
                               (idL cat @(fMap (muB @a))))
      in transE cat lhs (transE cat (monadAssoc mnd @a) (symE cat rhs)))
  }

-- Direction 2: every MonoidObj in [base, base] recovers all three CatMonad laws!
monoidToMonad ::
  forall {obj} {base :: obj -> obj -> Type} {fObj :: obj -> obj}
         {idB :: forall a. base a a} {compB :: forall b c a. base b c -> base a b -> base a c}
         {fMap :: forall a b. base a b -> base (fObj a) (fObj b)}
         {etaB :: forall a. base a (fObj a)} {muB :: forall a. base (fObj (fObj a)) (fObj a)}
         {eqB :: forall (a :: obj) (b :: obj) -> base a b -> base a b -> Type}.
  CatLaws base idB compB eqB ->
  FunctorLaws base fObj idB fMap eqB ->
  MonoidObj EndoMor IdE CompE IdN CompN TensN LUnitN RUnitN AssocN
            (EndoEq base fObj idB compB fMap etaB muB eqB) BaseE EtaN MuN ->
  CatMonad base fObj idB compB fMap etaB muB eqB
monoidToMonad cat fun (MkMonoidObj (MkEndoEq lLaw) (MkEndoEq rLaw) (MkEndoEq aLaw)) = MkCatMonad
  { monadLUnit = \ @a ->
      transE cat (symE cat (congL cat @(muB @a) (idR cat @(etaB @(fObj a)))))
                 (lLaw @a (ObjComp ObjBase ObjId) ObjBase
                    (EvalCompN (EvalTensN (EvalIdN ObjBase) MapId EvalEtaN) EvalMuN) (EvalLUnitN ObjBase))
  , monadRUnit = \ @a ->
      transE cat (symE cat (congL cat @(muB @a) (idL cat @(fMap (etaB @a)))))
                 (rLaw @a (ObjComp ObjId ObjBase) ObjBase
                    (EvalCompN (EvalTensN EvalEtaN MapBase (EvalIdN ObjBase)) EvalMuN) (EvalRUnitN ObjBase))
  , monadAssoc = \ @a ->
      let ffId = transE cat (fCong fun (fId fun @(fObj a))) (fId fun @(fObj (fObj a)))
          lhs  = congL cat @(muB @a) (transE cat (congL cat @(muB @(fObj a)) ffId) (idR cat @(muB @(fObj a))))
          rhs  = congL cat @(muB @a)
                   (transE cat (idR cat @(compB (idB @(fObj (fObj a))) (fMap (muB @a))))
                               (idL cat @(fMap (muB @a))))
      in transE cat (symE cat lhs)
           (transE cat (aLaw @a (ObjComp ObjBase (ObjComp ObjBase ObjBase)) ObjBase
                          (EvalCompN (EvalTensN (EvalIdN ObjBase) (MapComp MapBase MapBase) EvalMuN) EvalMuN)
                          (EvalCompN (EvalCompN (EvalAssocN ObjBase ObjBase ObjBase)
                                                (EvalTensN EvalMuN MapBase (EvalIdN ObjBase))) EvalMuN))
                       rhs)
  }

-- --------------------------------------------------------------------------
-- 4. Instantiate in Hask: (Nat, 0, +) AND Maybe share the SAME MonoidObj!
-- --------------------------------------------------------------------------

data HaskMor a b where
  IdH        :: HaskMor a a
  CompH      :: HaskMor b c -> HaskMor a b -> HaskMor a c
  TensH      :: HaskMor a c -> HaskMor b d -> HaskMor (a, b) (c, d)
  LUnitH     :: HaskMor ((), a) a
  RUnitH     :: HaskMor (a, ()) a
  AssocH     :: HaskMor ((a, b), c) (a, (b, c))
  ZeroH      :: HaskMor () Nat
  PlusH      :: HaskMor (Nat, Nat) Nat
  MapMaybeH  :: HaskMor a b -> HaskMor (Maybe a) (Maybe b)
  RetMaybeH  :: HaskMor a (Maybe a)
  JoinMaybeH :: HaskMor (Maybe (Maybe a)) (Maybe a)

-- Ordinary Dependent Haskell function (automatically promoted to types!):
joinMaybe :: Maybe (Maybe a) -> Maybe a
joinMaybe Nothing  = Nothing
joinMaybe (Just m) = m

-- Big-step evaluation relation for HaskMor (uses promoted plus and joinMaybe):
type EvalH :: forall {a} {b}. HaskMor a b -> a -> b -> Type
data EvalH m x y where
  EvalId    :: EvalH IdH x x
  EvalComp  :: EvalH f x y -> EvalH g y z -> EvalH (CompH g f) x z
  EvalTens  :: EvalH f x x' -> EvalH g y y' -> EvalH (TensH f g) '(x, y) '(x', y')
  EvalLUnit :: EvalH LUnitH '( '(), x) x
  EvalRUnit :: EvalH RUnitH '(x, '()) x
  EvalAssoc :: EvalH AssocH '( '(x, y), z) '(x, '(y, z))
  EvalZero  :: EvalH ZeroH '() Zero
  EvalPlus  :: EvalH PlusH '(m, n) (plus m n)
  EvalMapN  :: EvalH (MapMaybeH f) Nothing Nothing
  EvalMapJ  :: EvalH f x y -> EvalH (MapMaybeH f) (Just x) (Just y)
  EvalRetM  :: EvalH RetMaybeH x (Just x)
  EvalJoinM :: EvalH JoinMaybeH mm (joinMaybe mm)

-- Evaluation is deterministic (proved once by induction on EvalH):
evalDet :: forall {a} {b} {m :: HaskMor a b} {x :: a} {y1 :: b} {y2 :: b}.
           EvalH m x y1 -> EvalH m x y2 -> y1 :~: y2
evalDet EvalId EvalId = Refl
evalDet (EvalComp p1 q1) (EvalComp p2 q2) = case evalDet p1 p2 of Refl -> evalDet q1 q2
evalDet (EvalTens p1 q1) (EvalTens p2 q2) = case (evalDet p1 p2, evalDet q1 q2) of (Refl, Refl) -> Refl
evalDet EvalLUnit EvalLUnit = Refl
evalDet EvalRUnit EvalRUnit = Refl
evalDet EvalAssoc EvalAssoc = Refl
evalDet EvalZero EvalZero = Refl
evalDet EvalPlus EvalPlus = Refl
evalDet EvalMapN EvalMapN = Refl
evalDet (EvalMapJ p1) (EvalMapJ p2) = cong Just (evalDet p1 p2)
evalDet EvalRetM EvalRetM = Refl
evalDet EvalJoinM EvalJoinM = Refl

-- Extensional equality of Hask morphisms: identical evaluation on every input:
data HaskEq (a :: Type) (b :: Type) (f :: HaskMor a b) (g :: HaskMor a b) = MkHaskEq
  { eqFwd :: foreach (x :: a) -> forall (y :: b). EvalH f x y -> EvalH g x y
  , eqBwd :: foreach (x :: a) -> forall (y :: b). EvalH g x y -> EvalH f x y
  }

haskLaws :: CatLaws HaskMor IdH CompH HaskEq
haskLaws = MkCatLaws
  { symE   = \(MkHaskEq fwd bwd) -> MkHaskEq bwd fwd
  , transE = \(MkHaskEq f1 b1) (MkHaskEq f2 b2) ->
               MkHaskEq (\x e -> f2 x (f1 x e)) (\x e -> b1 x (b2 x e))
  , congL  = \(MkHaskEq fwd bwd) ->
               MkHaskEq (\x (EvalComp ef eg) -> EvalComp (fwd x ef) eg)
                        (\x (EvalComp ef eg) -> EvalComp (bwd x ef) eg)
  , idL    = MkHaskEq (\_ (EvalComp ef EvalId) -> ef) (\_ ef -> EvalComp ef EvalId)
  , idR    = MkHaskEq (\_ (EvalComp EvalId ef) -> ef) (\_ ef -> EvalComp EvalId ef)
  }

-- Instance A: ordinary Haskell monoid (Nat, 0, +) in (Type, (), (,))
natLUnitF :: foreach (p :: ((), Nat)) -> forall y.
             EvalH (CompH PlusH (TensH ZeroH IdH)) p y -> EvalH LUnitH p y
natLUnitF ((), _) (EvalComp (EvalTens EvalZero EvalId) EvalPlus) = EvalLUnit
natLUnitB :: foreach (p :: ((), Nat)) -> forall y.
             EvalH LUnitH p y -> EvalH (CompH PlusH (TensH ZeroH IdH)) p y
natLUnitB ((), _) EvalLUnit = EvalComp (EvalTens EvalZero EvalId) EvalPlus

natRUnitF :: foreach (p :: (Nat, ())) -> forall y.
             EvalH (CompH PlusH (TensH IdH ZeroH)) p y -> EvalH RUnitH p y
natRUnitF (n, ()) (EvalComp (EvalTens EvalId EvalZero) EvalPlus) = case plusZero n of Refl -> EvalRUnit
natRUnitB :: foreach (p :: (Nat, ())) -> forall y.
             EvalH RUnitH p y -> EvalH (CompH PlusH (TensH IdH ZeroH)) p y
natRUnitB (n, ()) EvalRUnit = case plusZero n of Refl -> EvalComp (EvalTens EvalId EvalZero) EvalPlus

natAssocF :: foreach (p :: ((Nat, Nat), Nat)) -> forall y.
             EvalH (CompH PlusH (TensH PlusH IdH)) p y ->
             EvalH (CompH PlusH (CompH (TensH IdH PlusH) AssocH)) p y
natAssocF ((m, n), k) (EvalComp (EvalTens EvalPlus EvalId) EvalPlus) =
  case plusAssoc m n k of Refl -> EvalComp (EvalComp EvalAssoc (EvalTens EvalId EvalPlus)) EvalPlus
natAssocB :: foreach (p :: ((Nat, Nat), Nat)) -> forall y.
             EvalH (CompH PlusH (CompH (TensH IdH PlusH) AssocH)) p y ->
             EvalH (CompH PlusH (TensH PlusH IdH)) p y
natAssocB ((m, n), k) (EvalComp (EvalComp EvalAssoc (EvalTens EvalId EvalPlus)) EvalPlus) =
  case plusAssoc m n k of Refl -> EvalComp (EvalTens EvalPlus EvalId) EvalPlus

natMonoid :: MonoidObj HaskMor () (,) IdH CompH TensH LUnitH RUnitH AssocH HaskEq Nat ZeroH PlusH
natMonoid = MkMonoidObj (MkHaskEq natLUnitF natLUnitB)
                        (MkHaskEq natRUnitF natRUnitB)
                        (MkHaskEq natAssocF natAssocB)

-- Instance B: Maybe monad -> AUTOMATICALLY a MonoidObj in [Hask, Hask]!
maybeIdF :: foreach (mx :: Maybe a) -> forall y. EvalH (MapMaybeH IdH) mx y -> EvalH IdH mx y
maybeIdF Nothing  EvalMapN          = EvalId
maybeIdF (Just _) (EvalMapJ EvalId) = EvalId
maybeIdB :: foreach (mx :: Maybe a) -> forall y. EvalH IdH mx y -> EvalH (MapMaybeH IdH) mx y
maybeIdB Nothing  EvalId = EvalMapN
maybeIdB (Just _) EvalId = EvalMapJ EvalId

maybeCong :: forall {a} {b} {m1 :: HaskMor a b} {m2 :: HaskMor a b}.
             (foreach (x :: a) -> forall y. EvalH m1 x y -> EvalH m2 x y) ->
             foreach (mx :: Maybe a) -> forall y.
             EvalH (MapMaybeH m1) mx y -> EvalH (MapMaybeH m2) mx y
maybeCong _ Nothing  EvalMapN     = EvalMapN
maybeCong f (Just x) (EvalMapJ p) = EvalMapJ (f x p)

maybeFunctor :: FunctorLaws HaskMor Maybe IdH MapMaybeH HaskEq
maybeFunctor = MkFunctorLaws (MkHaskEq maybeIdF maybeIdB)
                             (\(MkHaskEq fwd bwd) -> MkHaskEq (maybeCong fwd) (maybeCong bwd))

maybeRUnitF :: foreach (mx :: Maybe a) -> forall y.
               EvalH (CompH JoinMaybeH (MapMaybeH RetMaybeH)) mx y -> EvalH IdH mx y
maybeRUnitF Nothing  (EvalComp EvalMapN EvalJoinM)            = EvalId
maybeRUnitF (Just _) (EvalComp (EvalMapJ EvalRetM) EvalJoinM) = EvalId
maybeRUnitB :: foreach (mx :: Maybe a) -> forall y.
               EvalH IdH mx y -> EvalH (CompH JoinMaybeH (MapMaybeH RetMaybeH)) mx y
maybeRUnitB Nothing  EvalId = EvalComp EvalMapN EvalJoinM
maybeRUnitB (Just _) EvalId = EvalComp (EvalMapJ EvalRetM) EvalJoinM

maybeAssocF :: foreach (mmm :: Maybe (Maybe (Maybe a))) -> forall y.
               EvalH (CompH JoinMaybeH JoinMaybeH) mmm y ->
               EvalH (CompH JoinMaybeH (MapMaybeH JoinMaybeH)) mmm y
maybeAssocF Nothing         (EvalComp EvalJoinM EvalJoinM) = EvalComp EvalMapN EvalJoinM
maybeAssocF (Just Nothing)  (EvalComp EvalJoinM EvalJoinM) = EvalComp (EvalMapJ EvalJoinM) EvalJoinM
maybeAssocF (Just (Just _)) (EvalComp EvalJoinM EvalJoinM) = EvalComp (EvalMapJ EvalJoinM) EvalJoinM
maybeAssocB :: foreach (mmm :: Maybe (Maybe (Maybe a))) -> forall y.
               EvalH (CompH JoinMaybeH (MapMaybeH JoinMaybeH)) mmm y ->
               EvalH (CompH JoinMaybeH JoinMaybeH) mmm y
maybeAssocB Nothing         (EvalComp EvalMapN EvalJoinM)             = EvalComp EvalJoinM EvalJoinM
maybeAssocB (Just Nothing)  (EvalComp (EvalMapJ EvalJoinM) EvalJoinM) = EvalComp EvalJoinM EvalJoinM
maybeAssocB (Just (Just _)) (EvalComp (EvalMapJ EvalJoinM) EvalJoinM) = EvalComp EvalJoinM EvalJoinM

maybeMonad :: CatMonad HaskMor Maybe IdH CompH MapMaybeH RetMaybeH JoinMaybeH HaskEq
maybeMonad = MkCatMonad
  { monadLUnit = MkHaskEq (\_ (EvalComp EvalRetM EvalJoinM) -> EvalId)
                          (\_ EvalId -> EvalComp EvalRetM EvalJoinM)
  , monadRUnit = MkHaskEq maybeRUnitF maybeRUnitB
  , monadAssoc = MkHaskEq maybeAssocF maybeAssocB
  }

maybeMonoid :: MonoidObj EndoMor IdE CompE IdN CompN TensN LUnitN RUnitN AssocN
                         (EndoEq HaskMor Maybe IdH CompH MapMaybeH RetMaybeH JoinMaybeH HaskEq)
                         BaseE EtaN MuN
maybeMonoid = monadToMonoid haskLaws maybeFunctor maybeMonad

maybeMonadRoundTrip :: CatMonad HaskMor Maybe IdH CompH MapMaybeH RetMaybeH JoinMaybeH HaskEq
maybeMonadRoundTrip = monoidToMonad haskLaws maybeFunctor maybeMonoid

-- Witness both MonoidObj values and the round-trip back to CatMonad in ghci>:
demoMonoids :: (Int, Maybe Int)
demoMonoids =
  let two   = Succ (Succ Zero)
      three = Succ two
      natSum = case natMonoid of
        MkMonoidObj l r a ->
          let p1 = evalDet (eqFwd l ((), two) (EvalComp (EvalTens EvalZero EvalId) EvalPlus)) EvalLUnit
              p2 = evalDet (eqFwd r (two, ()) (EvalComp (EvalTens EvalId EvalZero) EvalPlus)) EvalRUnit
              p3 = evalDet (eqFwd a ((two, three), two) (EvalComp (EvalTens EvalPlus EvalId) EvalPlus))
                           (EvalComp (EvalComp EvalAssoc (EvalTens EvalId EvalPlus)) EvalPlus)
          in case (p1, p2, p3) of
               (Refl, Refl, Refl) -> natToInt (plus two three)
      joined = case (maybeMonoid, maybeMonadRoundTrip) of
        (MkMonoidObj (MkEndoEq l) (MkEndoEq r) (MkEndoEq a), MkCatMonad _ _ rt) ->
          let l' = l @Nat (ObjComp ObjBase ObjId) ObjBase
                     (EvalCompN (EvalTensN (EvalIdN ObjBase) MapId EvalEtaN) EvalMuN) (EvalLUnitN ObjBase)
              r' = r @Nat (ObjComp ObjId ObjBase) ObjBase
                     (EvalCompN (EvalTensN EvalEtaN MapBase (EvalIdN ObjBase)) EvalMuN) (EvalRUnitN ObjBase)
              a' = a @Nat (ObjComp ObjBase (ObjComp ObjBase ObjBase)) ObjBase
                     (EvalCompN (EvalTensN (EvalIdN ObjBase) (MapComp MapBase MapBase) EvalMuN) EvalMuN)
                     (EvalCompN (EvalCompN (EvalAssocN ObjBase ObjBase ObjBase)
                                           (EvalTensN EvalMuN MapBase (EvalIdN ObjBase))) EvalMuN)
              q1 = evalDet (eqFwd l' (Just two) (EvalComp (EvalComp EvalId EvalRetM) EvalJoinM)) EvalId
              q2 = evalDet (eqFwd r' (Just two) (EvalComp (EvalComp (EvalMapJ EvalRetM) EvalId) EvalJoinM)) EvalId
              q3 = evalDet (eqFwd a' (Just (Just (Just two)))
                             (EvalComp (EvalComp (EvalMapJ (EvalMapJ EvalId)) EvalJoinM) EvalJoinM))
                           (EvalComp (EvalComp EvalId (EvalComp (EvalMapJ EvalJoinM) EvalId)) EvalJoinM)
              q4 = evalDet (eqFwd (rt @Nat) (Just (Just (Just two))) (EvalComp EvalJoinM EvalJoinM))
                           (EvalComp (EvalMapJ EvalJoinM) EvalJoinM)
          in case (q1, q2, q3, q4) of
               (Refl, Refl, Refl, Refl) -> joinMaybe (Just (Just 42))
  in (natSum, joined)
```
:::::

::::: {.plfh-showcase-act id="act-5" data-act-num="5" data-act-title="Plugins & Holes"}

## 5. Interactive Agda-mode and compiler plugins

Proof search, observational equality, equality saturation, native Liquid Types
with Z3 SMT / Core Horn solving, and guarded stream productivity checking are
external GHC plugins. GHC's core solver, `typeEvalPlugin`, `totalityCheckPlugin`,
and typed-hole machinery stay general: `ProofSearch`, `ObsEq`, `EqSat`,
`Refined` (together with `liquid-fixpoint` and Z3 5.3.0), and `Productivity`
are all statically linked into the WebAssembly build—no extra download required.
See the dedicated [Dependent Haskell Plugins](/plugins/) page for the full
plugin overview (including `Dependent.Plugin.Productivity`), and
[Fork extensions beyond Proposal #378](/ambiguities/#extensions) for the
underlying compiler hooks.

### 5.1 Typed holes, case splits, and `Dependent.Plugin.ProofSearch` {#card-agda-mode}

<div class="showcase-credits">
  <strong>Plugin &amp; paper:</strong>
  <a href="https://github.com/TharkunAB/dependent-proof-search"><code>TharkunAB/dependent-proof-search</code></a>
  (<code>-fplugin=Dependent.Plugin.ProofSearch</code>) &middot;
  Matth&iacute;as P&aacute;ll Gissurarson,
  <a href="https://doi.org/10.1145/3242744.3242760"><em>Suggesting Valid Hole Fits for Typed-Holes in Haskell</em></a>
  (Haskell 2018)
</div>

Click **Check in GHCi (Wasm)** below. GHC marks `_` in a green goal box,
suggests splitting on `m` to unblock `plus`, and uses
`Dependent.Plugin.ProofSearch` to suggest both step-by-step subgoal refinements
(`cong Succ _`) and direct synthesis (`cong Succ (plusAssoc m n p)`).

```{.haskell data-showcase-hole="1"}
{-# LANGUAGE DependentTypes #-}
module TypedHoles where

import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Type.Equality.Dependent ((:~:) (Refl), cong)

-- Solve in 3 clicks:
-- 1. Check in GHCi (Wasm) -> click "Split on m (Zero | Succ)"
-- 2. Click "Refl" for the Zero branch
-- 3. Click "cong Succ (plusAssoc m n p)" (or refine via "cong Succ _")
plusAssoc :: foreach (m n p :: Nat)
          -> plus (plus m n) p :~: plus m (plus n p)
plusAssoc m n p = _
```

### 5.2 Reference-oracle checking with `Dependent.Plugin.ObsEq` {#card-obs-eq}

<div class="showcase-credits">
  <strong>Plugin &amp; credit:</strong>
  <a href="https://github.com/TharkunAB/dependent-plugins/tree/main/dependent-obs-eq"><code>TharkunAB/dependent-plugins</code> (<code>dependent-obs-eq</code>)</a>
  (<code>-fplugin=Dependent.Plugin.ObsEq</code>) &middot;
  Idea by <strong>Jules (<code>@analytichegel</code>)</strong>
</div>

The main pattern for `Dependent.Plugin.ObsEq` is comparing a fast or
non-structural implementation against a simple structural reference oracle.
Structural `plus` promotes directly into GHC's type checker, while `unfoldPlus`
and tail-recursive `accPlus` do not have structural source equations. With the
plugin enabled, GHC elaborates open calls into uninterpreted families (`U:f`)
and tests equivalence against the reference oracle in-process over total and
partial (`ObsBottom`) inputs. Explicit combinators (`obsEq`, `checkObsEq`)
discharge passing witnesses while keeping bare `Refl` strict, zero-annotation
`castEq` and `usingEq` transport indexed vectors without `@` type applications,
`forVar` pairs guarded preconditions (`isEvenInt n ~ True`) with custom
`ObsDomain` generators (`domainVia`), and `ObsEquivOn` (`checkObsEqOn`)
certifies projection equivalence (`flatten (rotateRight t) :~: flatten t`)
without unsafely equating distinct tree shapes.

Click **Edit**, change `go Zero acc = acc` to `go Zero acc = Succ acc`, and
press **`Ctrl/Cmd+Enter`** to watch the plugin refute `accPlusCorrect` with a
shrunk counterexample (`m = Zero, n = Zero`).

```haskell
{-# LANGUAGE DependentTypes, ListTuplePuns #-}
{-# OPTIONS_GHC -fno-enable-rewrite-rules -fplugin=Dependent.Plugin.ObsEq -fplugin-opt=Dependent.Plugin.ObsEq:tests=30 #-}
module ObsEqDemo where

import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Vec.Dependent (Vec (..), toListVec)
import Dependent.ObsEq
  ( ObsConfig
  , ObsDomain
  , ObsEquivOn (projectEq)
  , castEq
  , checkObsEq
  , checkObsEqOn
  , domainVia
  , forVar
  , obsEq
  , setMaxSize
  , setTests
  , totalObsConfig
  , usingEq
  )

-- 1. Non-structural unfold addition (lazy-equivalent to `plus` on partial inputs too).
unfoldPlus :: Nat -> Nat -> Nat
unfoldPlus m n = step (Just m) n
  where
    step Nothing acc         = acc
    step (Just Zero) acc     = step Nothing acc
    step (Just (Succ k)) acc = Succ (step (Just k) acc)

-- 2. Tail-recursive accumulator addition (total-domain equivalent to `plus`).
-- Break `go Zero acc = acc` to `go Zero acc = Succ acc` to see counterexample shrinking.
accPlus :: Nat -> Nat -> Nat
accPlus m n = go m n
  where
    go Zero acc     = acc
    go (Succ k) acc = go k (Succ acc)

totalCfg :: ObsConfig
totalCfg = setMaxSize 12 (setTests 30 totalObsConfig)

unfoldPlusCorrect :: foreach (m n :: Nat) -> unfoldPlus m n :~: plus m n
unfoldPlusCorrect _ _ = obsEq

accPlusCorrect :: foreach (m n :: Nat) -> accPlus m n :~: plus m n
accPlusCorrect _ _ = checkObsEq totalCfg

-- Zero-annotation indexed transport via `castEq` and `usingEq`:
toAccVec :: foreach (m n :: Nat) -> Vec Int (plus m n) -> Vec Int (accPlus m n)
toAccVec _ _ v = castEq (checkObsEq totalCfg) v

fromAccVec :: foreach (m n :: Nat) -> Vec Int (accPlus m n) -> Vec Int (plus m n)
fromAccVec m n v = usingEq (accPlusCorrect m n) v

roundtripAccVec :: foreach (m n :: Nat) -> Vec Int (plus m n) -> Vec Int (plus m n)
roundtripAccVec m n v = fromAccVec m n (toAccVec m n v)

-- 3. Guarded precondition + domain override (`domainVia` + `forVar`):
isEvenInt :: Int -> Bool
isEvenInt n = n `rem` 2 == 0

twiceHalfEven :: Int -> Int
twiceHalfEven n
  | isEvenInt n = (n `quot` 2) * 2
  | otherwise   = error "twiceHalfEven: odd input"

evenDomain :: ObsDomain Int
evenDomain = domainVia (* 2) (`quot` 2)

evenRoundtrip :: foreach (n :: Int) -> (isEvenInt n ~ True) => twiceHalfEven n :~: n
evenRoundtrip n = checkObsEq (forVar n evenDomain totalCfg)

-- 4. Sound projection witness (`ObsEquivOn`): `rotateRight t` changes tree shape,
-- so `ObsEquivOn flatten` exposes only `flatten (rotateRight t) :~: flatten t`.
data Tree = Leaf Int | Fork Tree Tree
  deriving (Eq, Show)

flatten :: Tree -> [Int]
flatten (Leaf x)   = [x]
flatten (Fork l r) = flatten l ++ flatten r

rotateRight :: Tree -> Tree
rotateRight (Fork (Fork a b) c) = Fork a (Fork b c)
rotateRight t                   = t

rotatePreservesElems :: foreach (t :: Tree) -> ObsEquivOn flatten (rotateRight t) t
rotatePreservesElems _ = checkObsEqOn totalCfg flatten

rotateElemsEq :: foreach (t :: Tree) -> flatten (rotateRight t) :~: flatten t
rotateElemsEq t = projectEq (rotatePreservesElems t)

sampleAccVec :: [Int]
sampleAccVec = toListVec (roundtripAccVec 2 1 (VCons 10 (VCons 20 (VCons 30 VNil))))
```

### 5.3 NP-style witness checking: the Four-Color Theorem (`ObsEq`) {#card-four-color}

<div class="showcase-credits">
  <strong>Plugin:</strong>
  <a href="https://github.com/TharkunAB/dependent-plugins/tree/main/dependent-obs-eq"><code>TharkunAB/dependent-plugins</code> (<code>dependent-obs-eq</code>)</a>
  (<code>-fplugin=Dependent.Plugin.ObsEq</code>) &middot;
  <strong>Pattern:</strong> Hard general theorem, fast polynomial witness check
</div>

A complementary pattern for `ObsEq` is NP-style witness certification, where a
general proof is massive (Georges Gonthier's formal proof of the Four-Color
Theorem took ~60,000 lines of Coq) yet checking a candidate coloring takes one
pass over the edges. Here `buildPlanar` builds guaranteed-planar triangulations
(stacked Apollonian networks) from a list of face subdivisions: `[]` is a
triangle ($K_3$), `[0]` places a vertex inside that triangle to form a
tetrahedron ($K_4$), and longer lists subdivide further faces while preserving
planarity. `colorGraph` searches for a coloring, `validColoring` verifies every
edge, and `ObsEq` certifies `validColoring steps :~: True` during compilation.

Click **Edit**, delete `Yellow` from `palette` (attempting 3-coloring instead
of 4-coloring), and press **`Ctrl/Cmd+Enter`** to watch GHC refuse to compile
and shrink the planar counterexample straight to **`steps = [0]`** ($K_4$, the
exact smallest planar graph that requires four colors). Evaluate
`fourColorDemo` at the `ghci>` prompt.

```haskell
{-# LANGUAGE DependentTypes, ListTuplePuns #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.ObsEq -fplugin-opt=Dependent.Plugin.ObsEq:tests=25 #-}
module FourColor where

import Data.Maybe (fromMaybe)
import Data.Type.Equality ((:~:))
import Dependent.ObsEq (ObsConfig, checkObsEq, setMaxSize, totalObsConfig)

graphCfg :: ObsConfig
graphCfg = setMaxSize 5 totalObsConfig

data Color = Red | Green | Blue | Yellow deriving (Eq, Show)

-- Palette of 4 colors. Delete `Yellow` (3-coloring) to watch GHC shrink to `steps = [0]` (K4)!
palette :: [Color]
palette = [Red, Green, Blue, Yellow]

-- Build a planar triangulation by repeatedly subdividing triangular faces:
-- [] = K3 (triangle), [0] = K4 (tetrahedron), longer lists = stacked planar triangulations.
buildPlanar :: [Int] -> (Int, [(Int, Int)])
buildPlanar steps = go 3 [(0, 1, 2)] [(0, 1), (1, 2), (2, 0)] steps
  where
    go n _     edges []       = (n, edges)
    go n faces edges (k : ks) =
      let idx              = abs k `mod` length faces
          (before, rest)   = splitAt idx faces
          ((a, b, c), aft) = case rest of (f : fs) -> (f, fs); [] -> ((0, 1, 2), [])
          faces'           = before ++ [(a, b, n), (b, c, n), (c, a, n)] ++ aft
          edges'           = (a, n) : (b, n) : (c, n) : edges
      in go (n + 1) faces' edges' ks

-- Backtracking k-coloring solver for vertices 0..n-1:
colorGraph :: Int -> [(Int, Int)] -> Maybe [(Int, Color)]
colorGraph n edges = go 0 []
  where
    go v assigned
      | v == n    = Just (reverse assigned)
      | otherwise = firstJust [go (v + 1) ((v, c) : assigned) | c <- palette, ok v c assigned]
    ok v c assigned =
      all (\(u, col) -> not (adj u v) || col /= c) assigned
    adj u v = any (\(x, y) -> (x == u && y == v) || (x == v && y == u)) edges
    firstJust []             = Nothing
    firstJust (Just r  : _)  = Just r
    firstJust (Nothing : rs) = firstJust rs

-- Fast polynomial verifier: checks every vertex is colored and no edge clashes.
validColoring :: [Int] -> Bool
validColoring steps =
  let (n, edges) = buildPlanar steps
  in case colorGraph n edges of
    Nothing  -> False
    Just col ->
      length col == n &&
      all (\(u, v) -> lookup u col /= lookup v col) edges

data FourColorCert (steps :: [Int]) where
  MkFourColor :: [(Int, Color)] -> (validColoring steps :~: True) -> FourColorCert steps

fourColor :: foreach (steps :: [Int]) -> FourColorCert steps
fourColor steps =
  let (n, edges) = buildPlanar steps
      col        = fromMaybe [] (colorGraph n edges)
  in MkFourColor col (checkObsEq graphCfg)

colorPlanar :: [Int] -> [(Int, Color)]
colorPlanar steps = case fourColor steps of MkFourColor col _ -> col

-- Color K4 ([0]) and a 7-vertex stacked planar triangulation ([0, 1, 2, 0]):
fourColorDemo :: ([(Int, Color)], [(Int, Color)])
fourColorDemo = (colorPlanar [0], colorPlanar [0, 1, 2, 0])
```

### 5.4 Equality saturation, zero-`UnivCo` proofs, and proof-term synthesis with `Dependent.Plugin.EqSat` {#card-eqsat}

<div class="showcase-credits">
  <strong>Plugin:</strong>
  <a href="https://github.com/TharkunAB/dependent-plugins/tree/main/dependent-eqsat"><code>TharkunAB/dependent-plugins</code> (<code>dependent-eqsat</code>)</a>
  (<code>-fplugin=Dependent.Plugin.EqSat</code>) &middot;
  <strong>Engine:</strong> <a href="https://github.com/TharkunAB/cfta"><code>cfta:egraph</code></a>
  (sorted e-graphs + congruence-closure <code>ProofTree</code> extraction)
</div>

`Dependent.Plugin.EqSat` combines sorted e-graphs (`Data.CFTA.EGraph`),
proof-producing congruence closure (`Data.CFTA.EGraph.Proof`), and slotted
e-graphs (`Data.CFTA.SlottedEGraph`) to discharge algebraic equalities from
in-scope Givens, reachable `SourceTable` axioms, and certified `EqSatLaw`
lemmas. Under `strict-fc`, `eqSat` and `castEqSat` compile the extracted
`ProofTree` directly into a **100% `UnivCo`-free Core proof term** checked by
GHC's Core Lint.

Even better, `Dependent.Plugin.EqSat` also runs as a `HoleFitPlugin`: leave a
typed hole `_` on an equality or indexed transport, and it renders the extracted
`ProofTree` as a clickable surface Haskell proof term (`case (...) of { (Refl,
...) -> ... }`) that compiles standalone with **no plugin required afterward**.

Click **Check in GHCi (Wasm)** to verify both zero-`UnivCo` transports and
evaluate `sampleReassocVec` at `ghci>`. Then click **Edit**, replace
`reassocVec _ _ _ = castEqSat` with **`reassocVec n m k v = _`**, press
**`Ctrl/Cmd+Enter`**, and click the synthesized proof chip to splice the 3-step
proof directly into the editor (you can even delete the `-fplugin=` pragma
afterward and re-check!).

```haskell
{-# LANGUAGE DataKinds, DependentTypes, GADTs, ListTuplePuns #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.EqSat -fplugin-opt=Dependent.Plugin.EqSat:strict-fc #-}
module EqSatDemo where

import Data.Nat.Dependent (Nat (..), plus (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Vec.Dependent (Vec (..), toListVec)
import Dependent.EqSat (EqSatLaw (..), castEqSat, eqSat)

-- Verified inductive lemmas (standard Dependent Haskell, zero UnivCo):
plusZeroR :: foreach (m :: Nat) -> plus m Zero :~: m
plusZeroR Zero     = Refl
plusZeroR (Succ m) = case plusZeroR m of Refl -> Refl

plusSuccR :: foreach (m :: Nat) (n :: Nat) -> plus m (Succ n) :~: Succ (plus m n)
plusSuccR Zero     _ = Refl
plusSuccR (Succ m) n = case plusSuccR m n of Refl -> Refl

plusAssoc :: foreach (m :: Nat) (n :: Nat) (k :: Nat) -> plus (plus m n) k :~: plus m (plus n k)
plusAssoc Zero     _ _ = Refl
plusAssoc (Succ m) n k = case plusAssoc m n k of Refl -> Refl

plusComm :: foreach (m :: Nat) (n :: Nat) -> plus m n :~: plus n m
plusComm Zero     n = case plusZeroR n of Refl -> Refl
plusComm (Succ m) n = case (plusComm m n, plusSuccR n m) of (Refl, Refl) -> Refl

-- Register verified laws for e-graph saturation:
lawPlusAssoc :: EqSatLaw (foreach (m :: Nat) (n :: Nat) (k :: Nat) -> plus (plus m n) k :~: plus m (plus n k))
lawPlusAssoc = EqSatLaw plusAssoc

lawPlusComm :: EqSatLaw (foreach (m :: Nat) (n :: Nat) -> plus m n :~: plus n m)
lawPlusComm = EqSatLaw plusComm

-- 1. 3-step AC Vec transport synthesized with zero UnivCo under strict-fc.
--    Try replacing this equation with `reassocVec n m k v = _` and clicking the hole fit!
reassocVec ::
  foreach (n :: Nat) (m :: Nat) (k :: Nat) ->
  Vec a (plus n (plus m k)) ->
  Vec a (plus (plus k n) m)
reassocVec _ _ _ = castEqSat

-- 2. Combining an in-scope Given equality + SourceTable axiom + EqSatLaw:
givenPlusLaw ::
  foreach (n :: Nat) (m :: Nat) (k :: Nat) ->
  (plus n m ~ k) =>
  plus (Succ m) n :~: Succ k
givenPlusLaw _ _ _ = eqSat

sampleReassocVec :: [Int]
sampleReassocVec =
  toListVec (reassocVec (Succ Zero) (Succ Zero) (Succ Zero) (VCons 10 (VCons 20 (VCons 30 VNil))))
```

### 5.5 Native Liquid Types & Core Horn Verification with `Dependent.Plugin.Refined` {#card-refined}

<div class="showcase-credits">
  <strong>Plugin:</strong>
  <a href="https://github.com/TharkunAB/dependent-plugins/tree/main/dependent-refined"><code>TharkunAB/dependent-plugins</code> (<code>dependent-refined</code>)</a>
  (<code>-fplugin=Dependent.Plugin.Refined</code>) &middot;
  <strong>Solver:</strong> <code>liquid-fixpoint</code> + Z3 5.3.0 (bundled in WebAssembly, zero <code>liquidhaskell-boot</code>)
</div>

`Dependent.Plugin.Refined` brings native Liquid Types directly onto
`-XDependentTypes` with **zero `liquidhaskell-boot` dependency** and **zero
`{-@ reflect @-}` pragmas**, bundled directly into the default WebAssembly
image:

- **Native subset types & path-sensitive branching (`Dependent.Refined`):**
  `a :| p` (`Refined a p`) pairs a retained `foreach (x :: a)` value with a
  zero-bit `p x :~: 'True` proof; `decide` branches on a predicate while
  introducing `Valid b` / `Valid (Not b)` in the branches.
- **Pure `typeEvalPlugin` predicate algebra ([P1](/ambiguities/#p1)):**
  reduces `And`, `Or`, `Not`, `Imp`, and `Sub` identities with bare `Refl`
  without invoking Z3.
- **`liquid-fixpoint` SMT `tcPlugin` with honest 64-bit `BitVec`:** discharges
  `Valid`, `SmtEq`, and `weaken` subtyping via Z3 5.3.0, models `Integer` in
  unbounded LIA and fixed-width 64-bit `Int` in `(_ BitVec 64)` (catching
  overflow counterexamples), and unfolds ordinary total functions directly from
  GHC `SourceTable` / Core unfoldings.
- **Core Horn pass (`refineChc`) & `totalityCheckPlugin` ([P2](/ambiguities/#p2)):**
  verifies unannotated local recursive loops by synthesizing loop invariants
  through `liquid-fixpoint`'s NNF Horn solver before code generation, and
  connects to GHC's fallback `totalityCheckPlugin` hook to prove arithmetic
  termination in self-recursive `Integer` functions with Z3.

Click **Check in GHCi (Wasm)** and evaluate `demoRefined` at the `ghci>`
prompt. Then click **Edit** and either remove `ltInt x 100` from `intSafeBound`
(watching Z3's 64-bit `BitVec` solver catch the `9223372036854775807` overflow
counterexample) or change `acc + 1` to `acc - 1` in `countUp` (watching the
Core Horn pass reject the unsafe loop) and press **`Ctrl/Cmd+Enter`**.

```haskell
{-# LANGUAGE DataKinds, DependentTypes, ListTuplePuns, TypeOperators #-}
{-# OPTIONS_GHC -fplugin=Dependent.Plugin.Refined #-}
module RefinedDemo where

import Data.Type.Equality ((:~:) (Refl))
import Dependent.Refined
import GHC.Matchability (U)
import GHC.Num.Integer (integerLe, integerSub)

-- 1. Implicit refinement subtyping and path-sensitive branching:
safeDiv :: Integer -> foreach (y :: Integer) -> (Valid (y ./= 0)) => Integer
safeDiv x y = x `div` y

-- Z3 proves (y > 0) ==> (y /= 0) automatically:
divByPositive :: Integer -> foreach (y :: Integer) -> (Valid (y .> 0)) => Integer
divByPositive x y = safeDiv x y

safeDivOrZero :: Integer -> foreach (y :: Integer) -> Integer
safeDivOrZero x y = decide (y .> 0) (safeDiv x y) 0

-- First-class refined containers and subtyping coercion (weaken):
posList :: [Integer :| (.> 0)]
posList = [refine 1, refine 2, refine 42]

widenToNonNeg :: (Integer :| (.> 0)) -> (Integer :| (.>= 0))
widenToNonNeg = weaken

-- 2. Pure typeEvalPlugin predicate algebra (closed by bare Refl, zero Z3 call):
andIdem :: forall (p :: Bool). And p p :~: p
andIdem = Refl

doubleNot :: forall (p :: Bool). Not (Not p) :~: p
doubleNot = Refl

subRefl :: forall a (p :: a %U -> Bool). Sub a p p :~: 'True
subRefl = Refl

-- 3. Z3 SMT equalities and honest 64-bit BitVec overflow checking:
addCommProof :: foreach (x :: Integer) -> foreach (y :: Integer) -> (x .+ y) :~: (y .+ x)
addCommProof _ _ = bySmt

-- Remove `ltInt x 100` and press Ctrl/Cmd+Enter to catch 64-bit Int overflow (#x7fffffffffffffff):
intSafeBound ::
  foreach (x :: Int) ->
  (Valid (And (geInt x 0) (ltInt x 100))) =>
  Int :| (\r -> gtInt r 0)
intSafeBound x = refine (addInt x 1)

-- 4. Core Horn / liquid-fixpoint loop-invariant inference on unannotated recursion:
-- Change `acc + 1` to `acc - 1` to watch the Core Horn pass reject the loop!
countUp ::
  foreach (n :: Integer) ->
  (Valid (n .>= 0)) =>
  Integer ->
  Integer :| (.>= 0)
countUp n acc0 =
  refineChc (go (if acc0 >= 0 then acc0 else 0) n)
  where
    go acc k =
      if k <= 0
        then acc
        else go (acc + 1) (k - 1)

countUpFrom ::
  foreach (acc0 :: Integer) ->
  Integer ->
  Integer :| (\r -> r .>= acc0)
countUpFrom acc0 n =
  refineChc (go acc0 n)
  where
    go acc k =
      if k <= 0
        then acc
        else go (acc + 1) (k - 1)

-- 5. Wave 17 totalityCheckPlugin: Z3 proves Integer arithmetic termination,
--    satisfying `{-# TOTAL countdown #-}` where structural SCT alone cannot:
{-# TOTAL countdown #-}
countdown :: Integer -> Integer
countdown n
  | integerLe n 0 = 0
  | otherwise     = countdown (integerSub n 1)

demoRefined :: (Integer, Int, Integer)
demoRefined =
  ( safeDivOrZero 42 7
  , unrefine (intSafeBound 41)
  , unrefine (countUp 5 0) + unrefine (countUpFrom 10 3) + countdown 5
  )
```

:::::

::::::

## Repositories and design choices

| Repository | Role |
| --- | --- |
| [`TharkunAB/dependent-ghc`](https://github.com/TharkunAB/dependent-ghc/tree/dependent-haskell) | GHC 10.1 fork implementing `-XDependentTypes`, native dependent Core (`DepFunTy`, `TermVarTy`, `ExistsTy`), and the [Serokell roadmap](https://ghc.serokell.io/dh) ([`ROADMAP.md`](https://github.com/TharkunAB/dependent-ghc/blob/dependent-haskell/docs/dependent-haskell/ROADMAP.md), [Issue Tracker](https://github.com/TharkunAB/dependent-ghc/issues)) |
| [`TharkunAB/dependent-libraries`](https://github.com/TharkunAB/dependent-libraries) | Standard library monorepo (`dependent-base`, `dependent-linear`, `dependent-math`, `dependent-containers`, `dependent-array`, `dependent-transformers`, `dependent-mtl`, `dependent-stm`); see [Dependent Libraries](/dependent-libraries/) |
| [`TharkunAB/dependent-proof-search`](https://github.com/TharkunAB/dependent-proof-search) | `HoleFitPlugin` (`-fplugin=Dependent.Plugin.ProofSearch`) for congruence/transitivity subgoal refinements and bounded proof synthesis |
| [`TharkunAB/dependent-plugins`](https://github.com/TharkunAB/dependent-plugins) | Consolidated plugin monorepo (see [Plugins](/plugins/)): `dependent-refined` (`Dependent.Plugin.Refined`, native Liquid Types, 64-bit `BitVec` Z3 SMT, Core Horn `liquid-fixpoint` solver &amp; `totalityCheckPlugin` without `liquidhaskell-boot`), `dependent-obs-eq` (`Dependent.Plugin.ObsEq`, observational equality &amp; shrunk counterexamples, idea by Jules `@analytichegel`), `dependent-eqsat` (`Dependent.Plugin.EqSat`, equality saturation, zero-`UnivCo` Core synthesis &amp; hole-fit proof insertion via `cfta:egraph`), `dependent-proof-search` (`Dependent.Plugin.ProofSearch`), and `dependent-productivity` (`Dependent.Plugin.Productivity`, guarded lazy stream productivity checking) |
| [`TharkunAB/dependent-hackage`](https://github.com/TharkunAB/dependent-hackage) | TUF-signed static Hackage overlay and Haddock docs (`dependent.head.hackage` at [`https://dh-hackage.tharkun.se/`](https://dh-hackage.tharkun.se/)) serving all eight `dependent-libraries` packages, companion plugins, Liquid Haskell (`liquidhaskell`, `liquid-fixpoint`), Day-0 `haskell-language-server`, GHC 10.1 compatibility patches, and patched tooling (`fourmolu`, `cabal-gild`, `ghc-exactprint`); see [Setup](/setup/#dependent-hackage) |
| [`TharkunAB/PLFH`](https://github.com/TharkunAB/PLFH) | 25-chapter interactive textbook adapted from PLFA ([Table of Contents](/), [Coverage](/status/), [Setup](/setup/)) |

<div class="showcase-decisions">
  <div class="decision-card">
    <h3>1. Specification hierarchy</h3>
    <p>Syntax, flags, and typing rules follow
    <a href="https://ghc-proposals.readthedocs.io/en/latest/proposals/0378-dependent-type-design.html">GHC Proposal #378</a>
    first, companion GHC proposals second, the Serokell roadmap for scope tracking,
    and Agda/PLFA for surface conventions where proposals are silent.</p>
  </div>
  <div class="decision-card">
    <h3>2. Opt-in extension and <code>Haskell2010</code> interop</h3>
    <p>Existing Haskell code compiles unchanged. One pragma (<code>-XDependentTypes</code>)
    enables retained binders, function promotion, and <code>RequiredTypeArguments</code>.
    Plain <code>Haskell2010</code> modules import compiled interfaces from
    <code>dependent-base</code> without enabling dependent extensions.</p>
  </div>
  <div class="decision-card">
    <h3>3. Type safety without forced totality</h3>
    <p>Following Weirich et al. (ICFP 2017), System FC stays type-safe even with
    general recursion and non-termination. Structural totality warnings are opt-in
    (<code>-Wnon-total</code>: <code>-Wnon-positive-datatypes</code> and
    <code>-Wnon-total-bindings</code>, upgradeable with
    <code>-Werror=non-total</code>; try the
    <a href="/playground/?preset=curry-paradox">Curry's Paradox preset</a>),
    compositional termination and coinduction live behind opt-in
    <a href="/sized-types/"><code>-XSizedTypes</code> &amp; <code>{-# COINDUCTIVE #-}</code></a>,
    experimental termination modes live behind
    <a href="/system-de/"><code>-XLogicalTypes</code> (System DE [WIP])</a>,
    and proof search, observational equality, EqSat, and Z3 refinement live in
    external GHC plugins.</p>
  </div>
  <div class="decision-card">
    <h3>4. Predictable boundaries</h3>
    <p>Effectful <code>IO</code> actions and uncertified non-structural functions stay
    outside built-in type conversion (<code>#378 §4.10</code>). Bare <code>-&gt;</code>
    in patterns remains reserved for <code>ViewPatterns</code>, and
    <code>Haskell2010</code> defaults stay intact when <code>-XDependentTypes</code>
    is off.</p>
  </div>
</div>

## GHC proposals and research papers

| Proposal | Title | Role |
| --- | --- | --- |
| [`#378`](https://ghc-proposals.readthedocs.io/en/latest/proposals/0378-dependent-type-design.html) | *Design for Dependent Types* | `-XDependentTypes` bundle, lexical scoping across terms and types, `foreach` / `forall` / `some` / `exists` / `∏` |
| [`#281`](https://ghc-proposals.readthedocs.io/en/latest/proposals/0281-visible-forall.html) | *Visible `forall` in types of terms* | `RequiredTypeArguments` (`forall a ->`), enabling visible `cong Succ` and `cong (plus m)` |
| [`#242`](https://ghc-proposals.readthedocs.io/en/latest/proposals/0242-unsaturated-type-families.html) | *Unsaturated Type Families* | Matchable and unmatchable arrows (`%M` / `%U`) and partial application of type-level functions |
| [`#370`](https://ghc-proposals.readthedocs.io/en/latest/proposals/0370-modifiers.html) | *Syntax for Modifiers* | `%` modifier syntax for matchability and linearity annotations |
| [`#402`](https://ghc-proposals.readthedocs.io/en/latest/proposals/0402-gadt-syntax.html) | *GADT Constructor Syntax* | Nested quantification and free ordering of `forall` groups and constraints in GADT constructors |
| [`#425`](https://ghc-proposals.readthedocs.io/en/latest/proposals/0425-decl-invis-binders.html) | *Invisible Binders in Type Declarations* | Arity inference and invisible binder scoping in type and data declarations |
| [`#473`](https://github.com/ghc-proposals/ghc-proposals/pull/473) | *Existential Types* | Erased existential quantification (`Exists`, `Pack`, `(/\)`) |
| [`#475`](https://ghc-proposals.readthedocs.io/en/latest/proposals/0475-tuple-syntax.html) | *Non-punning List & Tuple Syntax* | Opt-in `NoListTuplePuns` so `[]` and `:` work in types without leading ticks ([E1](/ambiguities/#e1)) |
| [`#364`](https://ghc-proposals.readthedocs.io/en/latest/proposals/0364-unify-natural.html) | *Unify `Nat` and `Natural`* | Type-level natural literals paired with `FromNatural` |
| [`#509`](https://github.com/ghc-proposals/ghc-proposals/pull/509) & [`#523`](https://github.com/ghc-proposals/ghc-proposals/pull/523) | *Type-Level Functions* & *Extended `let`* | Promoting ordinary functions across `.hi` interfaces and local `type` synonyms in `let`/`where` |
| [`#581`](https://ghc-proposals.readthedocs.io/en/latest/proposals/0581-namespace-specified-imports.html) & [`#765`](https://ghc-proposals.readthedocs.io/en/latest/proposals/0765-pun-warnings.html) | *Namespace-Specified Imports* & *Pun Warnings* | Disambiguating `type (+)` and `data Pack` across imports and diagnosing puns |

### Implementation notes, ambiguities, and Proposal #378 erratum {#proposal-378-erratum}

See [Implementation Notes, Ambiguities, and Errata](/ambiguities/) for live
WebAssembly examples of the [Proposal #378 §4.8 vs §4.14 erratum](/ambiguities/#erratum-378-foreach)
(implicit quantification under an outermost invisible `foreach .`),
function-body visibility rules (`B1`–`B6`), constructor telescopes (`C1`–`C3`),
extension defaults (`E1`), termination rules (`T1`–`T2`), and known limitations
(`L1`–`L7`).

### Foundational literature

- **Adam Gundry (2013).** *Type Inference, Haskell and Dependent Types.* PhD
  thesis, University of Strathclyde.
- **Richard A. Eisenberg (2016).** *Dependent Types in Haskell: Theory and
  Practice.* PhD dissertation, University of Pennsylvania
  ([`arXiv:1610.07978`](https://arxiv.org/abs/1610.07978)).
- **Stephanie Weirich, Antoine Voizard, Pedro Henrique Azevedo de Amorim, and
  Richard A. Eisenberg (ICFP 2017).** *A Specification for Dependent Types in
  Haskell.* PACMPL 1(ICFP):31:1–31:29
  ([DOI `10.1145/3110275`](https://doi.org/10.1145/3110275)).
- **Stephanie Weirich, Pritam Choudhury, Antoine Voizard, and Richard A.
  Eisenberg (ICFP 2019).** *A Role for Dependent Types in Haskell.* PACMPL
  3(ICFP):101:1–101:29
  ([DOI `10.1145/3341705`](https://doi.org/10.1145/3341705)).
- **Csongor Kiss, Tony Field, Susan Eisenbach, and Simon Peyton Jones (ICFP
  2019).** *Higher-Order Type-Level Programming in Haskell.* PACMPL
  3(ICFP):102:1–102:26
  ([DOI `10.1145/3341706`](https://doi.org/10.1145/3341706)).
- **Matthías Páll Gissurarson (Haskell 2018).** *Suggesting Valid Hole Fits for
  Typed-Holes in Haskell.* Haskell Symposium, pp. 179–185
  ([DOI `10.1145/3242744.3242760`](https://doi.org/10.1145/3242744.3242760)).
- **Philip Wadler, Wen Kokke, and Jeremy G. Siek.** *Programming Language
  Foundations in Agda* ([`plfa.inf.ed.ac.uk`](https://plfa.inf.ed.ac.uk/), CC
  BY 4.0).
