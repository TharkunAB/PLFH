---
title: "Dependent Haskell in GHC"
description: "Full-spectrum dependent types in GHC 10.1 (-XDependentTypes): type-safe web routes as values, runtime monad stacks, linear protocols, GAcoDTs, Agda-mode holes, and a 25-chapter textbook running live in WebAssembly."
src: content/Overview.md
playground: true
---

:::::: {.overview-hero}

::::: {.overview-hero-copy}

<p class="overview-eyebrow">GHC 10.1 &middot; hiVersion 103 &middot; <a href="https://github.com/TharkunAB/dependent-ghc/commit/0a99d51e4b"><code>0a99d51e4b</code></a> &middot; <a href="/changelog/">Changelog</a></p>

<h1 class="overview-title">Dependent Haskell in GHC</h1>

<p class="overview-lead"><code>-XDependentTypes</code> adds full-spectrum dependent types to GHC 10.1 (<a href="https://github.com/TharkunAB/dependent-ghc/tree/dependent-haskell"><code>TharkunAB/dependent-ghc</code></a>). Ordinary Haskell datatypes and functions compute directly inside types, while keeping type erasure by default, separate compilation, and compatibility with existing Haskell code.</p>

<div class="overview-quantifiers" aria-label="Dependent quantifiers">
  <div class="overview-quantifiers-row"><code>foreach (x :: a) -&gt; b</code> <span>retained dependent function (also invisible <code>foreach (x :: a). b</code>)</span></div>
  <div class="overview-quantifiers-row"><code>some (x :: a) | b</code> <span>retained dependent pair (<code>Sigma</code>)</span></div>
  <div class="overview-quantifiers-row"><code>exists (x :: a) | b</code> <span>erased existential (Proposal #473)</span></div>
</div>

<div class="overview-cta-row">
  <a class="hero-btn hero-btn--primary" href="/playground/">Open Playground</a>
  <a class="hero-btn" href="/">Read the Book</a>
  <a class="hero-btn" href="/setup/">Install</a>
</div>

<p class="overview-hero-meta">Want the language building blocks step by step? Take the <a href="/tour/">15-module Feature Tour</a>.</p>

<p class="overview-hero-meta">Every module on this page compiles and runs in your browser through WebAssembly (<code>wasm32-wasi</code>). Click <strong>Check in GHCi (Wasm)</strong> or <strong>Edit</strong> + <strong><code>Ctrl/Cmd+Enter</code></strong>. Hit a compiler bug or panic? <a href="https://github.com/TharkunAB/dependent-ghc/issues">File an issue on <code>TharkunAB/dependent-ghc</code></a>.</p>

:::::

::::: {.overview-hero-showcase}

:::: {.plfh-domain-tabs id="domain-showcase" data-batch-check="1"}

::: {.plfh-domain-tab id="tab-routes" data-tab-label="Web & Effects" data-tab-audience="Servant / transformers"}

### Web routes as values and runtime monad stacks {#card-servant-stack}

<div class="showcase-credits">
  <strong>Compare with:</strong> <code>Servant</code> (closed-universe routing here; avoids <code>TypeFamilies</code>, <code>Proxy</code>, <code>KnownSymbol</code>) &middot;
  <strong>Features:</strong> <code>foreach</code> (<a href="https://ghc-proposals.readthedocs.io/en/latest/proposals/0378-dependent-type-design.html">#378</a>) &middot;
  Higher-order term-to-<code>Type</code> functions &amp; inline type lambdas (<a href="https://ghc-proposals.readthedocs.io/en/latest/proposals/0242-unsaturated-type-families.html">#242</a>) &middot;
  <code>transformers</code>
</div>

One `Route` value drives docs (`describeRoute`), links (`buildLink (apiRoute UserPost) :: Int -> String -> String`), and runtime `transformers` stack dispatch (`stackM`) with zero `TypeFamilies`. Click **Check in GHCi (Wasm)** and run `demo`, or swap `Int` and `String` in `handleUserPost` to trigger a type error.

<details class="overview-note-details">
<summary>Closed vs. open universe (the Expression Problem)</summary>
<p>As noted by <code>u/AlpMestan</code>, this example does not replace Servant's open type classes (<code>HasServer</code>, <code>HasClient</code>, <code>HasDocs</code>). A closed <code>Route</code> datatype (<code>Lit</code>, <code>Cap</code>, <code>Get</code>) makes new interpreters plain functions, but cannot accept third-party combinators without editing <code>Route</code>; bundling interpreters into a per-combinator record or GADT flips the trade-off and closes off new downstream interpreters. Solving both axes of the Expression Problem (open combinators and open interpreters) still requires open type classes plus a top-level open <code>type family ServerT (r :: api) :: Type</code>, because GHC keeps type-class dictionaries and function-typed record fields (<code>api -&gt; Type</code>) out of type equality. In that open-universe design, <code>-XDependentTypes</code> removes <code>Proxy</code>, <code>KnownSymbol</code>, and singleton plumbing so combinators can be ordinary runtime values (<code>foreach (r :: api)</code>).</p>
</details>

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

### Typed SQL schemas, DDL, and `JOIN` without `TypeFamilies` {#card-typed-sql}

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

### Composable `transformers` stacks from an ordinary `[Eff]` without `TypeFamilies` {#card-effects}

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

### Session-typed network protocol with linear `foreach` {#card-linear}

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

### Shape-checked neural networks and constructive tensor reshapes {#card-nets}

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

### Self-documenting wire codec and schema framing without `TypeFamilies` {#card-codecs}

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

### Physical units of measure without `uom-plugin` or `TypeFamilies` {#card-units}

<div class="showcase-credits">
  <strong>Compare with:</strong> <code>dimensional</code> / <code>units</code> / <code>uom-plugin</code> (fixed m/s dimensions with explicit constructive proofs; avoids <code>TypeFamilies</code> and a custom <code>TcPlugin</code>) &middot;
  <strong>Features:</strong> Stock <code>plus</code> &amp; <code>minus</code> &middot; Constructive <code>plusComm</code> &amp; <code>minusDiag</code>
</div>

Adding meters to seconds (`dist +! time`) fails at compile time with
`GHC-83865`. Each zero-cost `Qty mp mn sp sn` tracks numerator and denominator
exponents (<i>m</i><sup><i>mp</i>&minus;<i>mn</i></sup> &middot; <i>s</i><sup><i>sp</i>&minus;<i>sn</i></sup>)
using ordinary `plus` and `minus` from `dependent-base`, with zero
`TypeFamilies` or `KnownNat` plumbing. `commUnit` and `cancelSelf` prove
commutativity and inverse cancellation constructively via `plusComm` and
`minusDiag`. Evaluate `physicsDemo` at the `ghci>` prompt.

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

### Type-safe `printf` without `TypeFamilies` {#card-printf}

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

::::::

:::::: {.overview-section}

## Four pillars of the Dependent Haskell stack {#architecture}

<div class="overview-pillars">
  <div class="pillar-card">
    <div>
      <h3>1. Core Dependent Haskell (<code>#378</code>)</h3>
      <p>Retained <code>foreach</code>, dependent pairs (<code>some</code>) and records, erased <code>exists</code>, runtime <code>Type</code> matching, inline type-level <code>case</code>/<code>let</code>/lambdas, <code>%M</code>/<code>%U</code> matchability, and promoted Prelude functions, classes, and literals.</p>
    </div>
    <div class="pillar-card-links">
      <a href="/tour/">15-Module Feature Tour &rarr;</a>
      <a href="/core/">Dependent Core</a>
    </div>
  </div>
  <div class="pillar-card pillar-card--totality">
    <div>
      <h3>2. Totality, Codata (<code>GAcoDTs</code>) &amp; Modes</h3>
      <p>Opt-in <code>-Wnon-total</code> strict positivity and size-change termination, <code>-XGAcoDTs</code> copattern streams (<code>hd</code>/<code>tl</code> in <code>Data.Stream.Dependent</code>), <code>-XSizedTypes</code> compositional productivity, and experimental <code>-XLogicalTypes</code> termination modes.</p>
    </div>
    <div class="pillar-card-links">
      <a href="/sized-types/#gacodts">Sized Types &amp; GAcoDTs &rarr;</a>
      <a href="/system-de/">System DE [WIP]</a>
    </div>
  </div>
  <div class="pillar-card pillar-card--plugins">
    <div>
      <h3>3. Five Companion Plugins</h3>
      <p>Statically linked into browser Wasm with zero extra download: <code>ProofSearch</code> hole synthesis, <code>ObsEq</code> observational counterexamples, <code>EqSat</code> zero-<code>UnivCo</code> e-graphs, <code>Refined</code> native Liquid Types + Z3 5.3.0, and <code>Productivity</code> stream checking.</p>
    </div>
    <div class="pillar-card-links">
      <a href="/plugins/">Try all 5 Plugins live &rarr;</a>
    </div>
  </div>
  <div class="pillar-card pillar-card--libraries">
    <div>
      <h3>4. Textbook &amp; Nine Libraries</h3>
      <p>A 25-chapter interactive PLFA textbook (<code>PLFH</code>) plus 9 preloaded <code>dependent-libraries</code> packages on <code>dh-hackage</code> (including <code>dependent-base</code> and <code>dependent-gpu</code>) and day-0 <code>HLS</code>/<code>fourmolu</code> tooling.</p>
    </div>
    <div class="pillar-card-links">
      <a href="/">Read the Book &rarr;</a>
      <a href="/dependent-libraries/">9 Libraries</a>
    </div>
  </div>
</div>

::::::

:::::: {.overview-hole-band}

::::: {.overview-hole-copy}

## Interactive proofs: typed holes and case splits {#card-agda-mode}

<div class="showcase-credits">
  <strong>Plugin &amp; paper:</strong>
  <a href="https://github.com/TharkunAB/dependent-plugins/tree/main/dependent-proof-search"><code>dependent-proof-search</code></a>
  (<code>-fplugin=Dependent.Plugin.ProofSearch</code>) &middot;
  Matth&iacute;as P&aacute;ll Gissurarson,
  <a href="https://doi.org/10.1145/3242744.3242760"><em>Suggesting Valid Hole Fits</em></a>
  (Haskell 2018)
</div>

GHC highlights `_` in an Agda-style green goal box, suggests case splits that unblock promoted functions, and checks compound hole fits speculatively before offering them:

1. Click **Check in GHCi (Wasm)**, then click **`Split on m (Zero | Succ)`**.
2. Click **`Refl`** to close the `Zero` branch.
3. Click **`cong Succ (plusAssoc m n p)`** (or step through **`cong Succ _`**).

See [Plugins](/plugins/) for live demos of all five companion plugins (`ProofSearch`, `ObsEq` + Four-Color Theorem, `EqSat`, `Refined` + Z3, and `Productivity`).

:::::

::::: {.overview-hole-code}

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

:::::

::::::

:::::: {.overview-section}

## Design choices and repositories {#repositories}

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
    (<code>-Wnon-total</code>, upgradeable with <code>-Werror=non-total</code>; try the
    <a href="/playground/?preset=curry-paradox">Curry's Paradox preset</a>),
    copattern codata and compositional productivity live behind opt-in
    <a href="/sized-types/#gacodts"><code>-XGAcoDTs</code>, <code>-XSizedTypes</code> &amp; <code>{-# COINDUCTIVE #-}</code></a>,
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

| Repository | Role |
| --- | --- |
| [`TharkunAB/dependent-ghc`](https://github.com/TharkunAB/dependent-ghc/tree/dependent-haskell) | GHC 10.1 fork implementing `-XDependentTypes`, native dependent Core (`DepFunTy`, `TermVarTy`, `ExistsTy`), and the [Serokell roadmap](https://ghc.serokell.io/dh) ([Roadmap Status](/roadmap/), [Issue Tracker](https://github.com/TharkunAB/dependent-ghc/issues)) |
| [`TharkunAB/dependent-libraries`](https://github.com/TharkunAB/dependent-libraries) | Standard library monorepo with nine browser packages (`dependent-base`, `dependent-linear`, `dependent-math`, `dependent-containers`, `dependent-array`, `dependent-transformers`, `dependent-mtl`, `dependent-stm`, `dependent-gpu`). See [Dependent Libraries](/dependent-libraries/) |
| [`TharkunAB/dependent-plugins`](https://github.com/TharkunAB/dependent-plugins) | Consolidated plugin monorepo (see [Plugins](/plugins/)): `dependent-proof-search`, `dependent-obs-eq` (idea by Jules `@analytichegel`), `dependent-eqsat` (via `cfta:egraph`), `dependent-refined` (native Liquid Types, 64-bit `BitVec` Z3 SMT, Core Horn `liquid-fixpoint` solver &amp; `totalityCheckPlugin`), and `dependent-productivity` |
| [`TharkunAB/dependent-hackage`](https://github.com/TharkunAB/dependent-hackage) | TUF-signed static Hackage overlay and Haddock docs (`dependent.head.hackage` at [`https://dh-hackage.tharkun.se/`](https://dh-hackage.tharkun.se/)) serving the nine browser libraries, plugins, Liquid Haskell, day-0 `haskell-language-server`, and patched tooling (`Cabal-syntax`, `fourmolu`, `cabal-gild`, `ghc-exactprint`); see [Setup](/setup/#dependent-hackage) |
| [`TharkunAB/PLFH`](https://github.com/TharkunAB/PLFH) | 25-chapter interactive textbook adapted from PLFA ([Table of Contents](/), [Feature Tour](/tour/), [Coverage](/status/), [Setup](/setup/)) |

::::::

:::::: {.overview-section}

## GHC proposals and research papers {#proposals}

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
function-body visibility (`B1`–`B7`), constructor telescopes (`C1`–`C11`),
extension defaults (`E1`–`E5`), termination (`T1`–`T4`), reflection (`R1`–`R2`),
matchability (`M1`–`M3`), plugin hooks (`P1`–`P2`), fork extensions beyond
Proposal #378 (`X1`–`X8`), and known limitations (`L1`–`L23`). Track all 56
Serokell roadmap items on [Roadmap Status](/roadmap/) and the formal Core rules
on [Dependent Core](/core/).

### Foundational literature

::: {.overview-literature}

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

:::

::::::
