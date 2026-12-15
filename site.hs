{-# LANGUAGE OverloadedStrings #-}

module Main (main) where

import Data.Char (isDigit, toLower)
import Data.List (intercalate, isPrefixOf, isSuffixOf, sort)
import Data.Maybe (fromMaybe)
import qualified Data.Text as T
import Hakyll
import System.Environment (lookupEnv)
import System.FilePath (dropExtension, splitDirectories, takeBaseName, takeFileName, (</>))
import Text.Pandoc
  ( Block (..)
  , Format (..)
  , Inline (..)
  , Pandoc (..)
  )
import Text.Pandoc.Options
  ( Extension (..)
  , Extensions
  , ReaderOptions (..)
  , disableExtension
  , enableExtension
  , githubMarkdownExtensions
  )

siteOrigin :: String
siteOrigin = "https://plfh.tharkun.se"

defaultDescription :: String
defaultDescription =
  "Dependent Haskell in GHC 10.1 (-XDependentTypes): routes as values, runtime monad stacks, type-level case and lambdas, and a 25-chapter textbook running live in WebAssembly."

main :: IO ()
main = do
  baseUrl <- normalizeBaseUrl . fromMaybe "" <$> lookupEnv "PLFH_BASEURL"
  wasmRootfsUrl <- fromMaybe "" <$> lookupEnv "PLFH_WASM_ROOTFS_URL"
  wasmGhcRev <- fromMaybe "" <$> lookupEnv "PLFH_WASM_GHC_REV"
  emitCaseRedirects <- (== Just "1") <$> lookupEnv "PLFH_EMIT_CASE_REDIRECTS"
  let sitePageCtx = pageCtx baseUrl wasmRootfsUrl wasmGhcRev
  hakyll $ do
    match "css/*" $ do
      route idRoute
      compile compressCssCompiler

    match "images/*" $ do
      route idRoute
      compile copyFileCompiler

    match "wasm/*" $ do
      route idRoute
      compile copyFileCompiler

    match "templates/*" $ compile templateBodyCompiler

    match "content/index.md" $ do
      route $ constRoute "index.html"
      compile $
        plfhPandocCompiler
          >>= loadAndApplyTemplate "templates/page.html" sitePageCtx
          >>= loadAndApplyTemplate "templates/default.html" sitePageCtx
          >>= applyBaseUrl baseUrl

    let standardContentPages =
          fromList
            [ "content/Playground.md"
            , "content/Plugins.md"
            , "content/Preface.md"
            , "content/Setup.md"
            , "content/DependentLibraries.md"
            , "content/Changelog.md"
            , "content/Roadmap.md"
            , "content/Core.md"
            , "content/SizedTypes.md"
            , "content/SystemDE.md"
            , "content/Ambiguities.md"
            , "content/Status.md"
            , "content/Citing.md"
            ]
            .||. "content/part1/*.md"
            .||. "content/part2/*.md"
            .||. "content/part3/*.md"

        allContentPages =
          fromList
            [ "content/Overview.md"
            , "content/Tour.md"
            ]
            .||. standardContentPages

    match "content/Overview.md" $ do
      route prettyPageRoute
      compile $
        let overviewCtx = constField "bodyClass" "layout-overview" <> sitePageCtx
        in plfhPandocCompiler
             >>= loadAndApplyTemplate "templates/overview.html" overviewCtx
             >>= loadAndApplyTemplate "templates/default.html" overviewCtx
             >>= applyBaseUrl baseUrl

    match "content/Tour.md" $ do
      route prettyPageRoute
      compile $
        let tourCtx = constField "bodyClass" "layout-tour" <> sitePageCtx
        in plfhPandocCompiler
             >>= loadAndApplyTemplate "templates/tour.html" tourCtx
             >>= loadAndApplyTemplate "templates/default.html" tourCtx
             >>= applyBaseUrl baseUrl

    match standardContentPages $ do
      route prettyPageRoute
      compile $
        plfhPandocCompiler
          >>= loadAndApplyTemplate "templates/page.html" sitePageCtx
          >>= loadAndApplyTemplate "templates/default.html" sitePageCtx
          >>= applyBaseUrl baseUrl

    -- Unlisted WebGPU Transformer Programs demo at /transformers/ (not linked anywhere).
    match "content/Transformers.md" $ do
      route $ constRoute "transformers/index.html"
      compile $
        plfhPandocCompiler
          >>= loadAndApplyTemplate "templates/page.html" sitePageCtx
          >>= loadAndApplyTemplate "templates/default.html" sitePageCtx
          >>= applyBaseUrl baseUrl

    -- Render all extracted Haskell chapters and dependent-base reference sources under /source/.
    match sourcePatterns $ do
      route sourcePageRoute
      compile $ do
        ident <- getUnderlying
        let path = toFilePath ident
            ctx = sourceCtx path sitePageCtx
        haskellSourceCompiler
          >>= loadAndApplyTemplate "templates/source.html" ctx
          >>= loadAndApplyTemplate "templates/default.html" ctx
          >>= applyBaseUrl baseUrl

    -- Auto-generated /source/ index page listing book chapters and dependent-base modules.
    create ["source/index.html"] $ do
      route idRoute
      compile $ do
        chapterIds <- sort . map toFilePath <$> getMatches "hs/PLFH/**.hs"
        depBaseIds <- sort . map toFilePath <$> getMatches "reference/dependent-base/**.hs"
        let chapMods = [p | p <- chapterIds, sourceChapterUrl p /= Nothing]
            md = buildSourceIndexMarkdown chapMods depBaseIds
            ctx =
              constField "title" "Source Browser"
                <> constField "prevUrl" "/dependent-libraries/"
                <> constField "nextUrl" "/status/"
                <> sitePageCtx
        pandocItem <- readPandocWith plfhReaderOpts (Item (fromFilePath "source-index.md") md)
        makeItem (itemBody (writePandoc pandocItem))
          >>= loadAndApplyTemplate "templates/page.html" ctx
          >>= loadAndApplyTemplate "templates/default.html" ctx
          >>= applyBaseUrl baseUrl

    -- 404 page: redirect any legacy uppercase path to its canonical lowercase URL.
    create ["404.html"] $ do
      route idRoute
      compile $
        makeItem (notFoundPageHtml baseUrl)
          >>= loadAndApplyTemplate "templates/page.html"
                (constField "title" "Page not found" <> sitePageCtx)
          >>= loadAndApplyTemplate "templates/default.html"
                (constField "title" "Page not found" <> sitePageCtx)
          >>= applyBaseUrl baseUrl

    -- Keep legacy /dependent-base/ links working cleanly via permanent redirect.
    create ["dependent-base/index.html"] $ do
      route idRoute
      compile $ makeItem (redirectStubHtml baseUrl "/dependent-libraries/")

    -- On case-sensitive CI builds (PLFH_EMIT_CASE_REDIRECTS=1), emit static HTML
    -- redirect stubs at legacy capitalized and unhyphenated paths so shared links never 404.
    if emitCaseRedirects
      then do
        match allContentPages $ version "legacy-redirect" $ do
          route legacyPageRoute
          compile $ do
            ident <- getUnderlying
            let slug = prettyPageSlug (toFilePath ident)
            makeItem (redirectStubHtml baseUrl ("/" ++ slug ++ "/"))
        create ["dependentbase/index.html"] $ do
          route idRoute
          compile $ makeItem (redirectStubHtml baseUrl "/dependent-libraries/")
        create ["DependentBase/index.html"] $ do
          route idRoute
          compile $ makeItem (redirectStubHtml baseUrl "/dependent-libraries/")
        create ["dependentlibraries/index.html"] $ do
          route idRoute
          compile $ makeItem (redirectStubHtml baseUrl "/dependent-libraries/")
        create ["Source/index.html"] $ do
          route idRoute
          compile $ makeItem (redirectStubHtml baseUrl "/source/")
      else pure ()

sourcePatterns :: Pattern
sourcePatterns =
  ("hs/PLFH/**.hs" .&&. complement internalClientPatterns)
    .||. "reference/dependent-base/**.hs"

internalClientPatterns :: Pattern
internalClientPatterns =
  fromList
    [ "hs/PLFH/Part1/AnyWitnessIso.hs"
    , "hs/PLFH/Part1/InductionClient.hs"
    , "hs/PLFH/Part1/ListsProof.hs"
    , "hs/PLFH/Part2/BigStepFunctional.hs"
    , "hs/PLFH/Part2/BisimulationRenaming.hs"
    , "hs/PLFH/RuntimeSmokeTest.hs"
    ]

normalizeBaseUrl :: String -> String
normalizeBaseUrl "" = ""
normalizeBaseUrl s
  | last s == '/' = init s
  | otherwise     = s

lowerPath :: String -> String
lowerPath = map toLower

-- | Map a content Markdown path to its canonical URL slug.
prettyPageSlug :: FilePath -> String
prettyPageSlug path =
  case takeBaseName (dropExtension path) of
    "DependentLibraries" -> "dependent-libraries"
    "SizedTypes"         -> "sized-types"
    "SystemDE"           -> "system-de"
    other                -> lowerPath other

-- | Map @content/Setup.md@ -> @setup/index.html@,
-- @content/DependentBase.md@ -> @dependent-base/index.html@, and
-- @content/part1/Naturals.md@ -> @naturals/index.html@.
prettyPageRoute :: Routes
prettyPageRoute = customRoute $ \ident ->
  prettyPageSlug (toFilePath ident) </> "index.html"

-- | Legacy capitalized route for case-sensitive CI redirect stubs.
legacyPageRoute :: Routes
legacyPageRoute = customRoute $ \ident ->
  let path = toFilePath ident
      base = takeBaseName (dropExtension path)
  in base </> "index.html"

-- | Static HTML redirect stub pointing a legacy capitalized path to its
-- canonical lowercase URL while preserving query parameters and hash fragments.
redirectStubHtml :: String -> String -> String
redirectStubHtml baseUrl targetPath =
  let href = baseUrl ++ targetPath
      canonical = siteOrigin ++ targetPath
  in unlines
       [ "<!DOCTYPE html>"
       , "<html lang=\"en\">"
       , "<head>"
       , "  <meta charset=\"utf-8\">"
       , "  <title>Redirecting to " ++ href ++ "</title>"
       , "  <link rel=\"canonical\" href=\"" ++ canonical ++ "\">"
       , "  <meta http-equiv=\"refresh\" content=\"0; url=" ++ href ++ "\">"
       , "  <script>window.location.replace(" ++ show href ++ " + window.location.search + window.location.hash);</script>"
       , "</head>"
       , "<body>"
       , "  <p>Moved to <a href=\"" ++ href ++ "\">" ++ href ++ "</a>.</p>"
       , "</body>"
       , "</html>"
       ]

-- | Fallback 404 body that immediately redirects any mixed-case URL to lowercase.
notFoundPageHtml :: String -> String
notFoundPageHtml baseUrl =
  unlines
    [ "<script>"
    , "(function () {"
    , "  var p = window.location.pathname;"
    , "  var lower = p.toLowerCase();"
    , "  var mapped = lower.replace(/^(\\/.*)?\\/dependent-?base(\\/|$)/, '$1/dependent-libraries$2').replace(/^(\\/.*)?\\/dependentlibraries(\\/|$)/, '$1/dependent-libraries$2');"
    , "  if (p !== mapped) {"
    , "    window.location.replace(mapped + window.location.search + window.location.hash);"
    , "  }"
    , "})();"
    , "</script>"
    , "<p>That page does not exist. All URLs on this site use lowercase paths.</p>"
    , "<p><a href=\"" ++ baseUrl ++ "/overview/\">Dependent Haskell Overview</a> &middot; <a href=\"" ++ baseUrl ++ "/tour/\">Feature Tour</a> &middot; <a href=\"" ++ baseUrl ++ "/\">Table of Contents</a> &middot; <a href=\"" ++ baseUrl ++ "/playground/\">Playground</a></p>"
    ]

-- | Map source file paths to clean lowercase URLs under @source/@:
-- @hs/PLFH/Part1/Naturals.hs@ -> @source/plfh/part1/naturals/index.html@,
-- @reference/dependent-base/Data/Nat/Dependent.hs@ -> @source/dependent-base/data/nat/dependent/index.html@.
sourcePageRoute :: Routes
sourcePageRoute = customRoute $ \ident ->
  sourceUrlSlug (toFilePath ident) </> "index.html"

sourceUrlSlug :: FilePath -> FilePath
sourceUrlSlug path =
  let stripped
        | "hs/" `isPrefixOf` path        = drop 3 path
        | "reference/" `isPrefixOf` path = drop 10 path
        | otherwise                      = path
  in "source" </> lowerPath (dropExtension stripped)

sourceHref :: FilePath -> String
sourceHref path = "/" ++ sourceUrlSlug path ++ "/"

plfhReaderOpts :: ReaderOptions
plfhReaderOpts = defaultHakyllReaderOptions
  { readerExtensions = plfhMarkdownExtensions
  }

-- | Compile Markdown with Pandoc + Skylighting, with TeX math disabled
-- (PLFH uses Unicode and clean HTML/CSS rather than heavy TeX/KaTeX),
-- adding direct-link permalink anchors and numeric section aliases to headings.
plfhPandocCompiler :: Compiler (Item String)
plfhPandocCompiler =
  pandocCompilerWithTransform plfhReaderOpts defaultHakyllWriterOptions (expandDetailsDivs . addHeadingAnchors)

-- | Render fenced divs with a @data-summary@ attribute as HTML @<details>@
-- disclosures while keeping full Pandoc Markdown and syntax highlighting inside.
expandDetailsDivs :: Pandoc -> Pandoc
expandDetailsDivs (Pandoc meta blocks) = Pandoc meta (concatMap go blocks)
  where
    go :: Block -> [Block]
    go (Div (ident, classes, kvs) inner)
      | Just summary <- lookup "data-summary" kvs =
          let idAttr = if T.null ident then "" else " id=\"" <> escapeAttrText ident <> "\""
              clsAttr =
                if null classes
                  then ""
                  else " class=\"" <> escapeAttrText (T.unwords classes) <> "\""
              openTag =
                "<details" <> idAttr <> clsAttr <> "><summary>"
                  <> escapeAttrText summary
                  <> "</summary>"
          in RawBlock (Format "html") openTag
               : concatMap go inner
               ++ [RawBlock (Format "html") "</details>"]
      | otherwise = [Div (ident, classes, kvs) (concatMap go inner)]
    go (BlockQuote bs) = [BlockQuote (concatMap go bs)]
    go (BulletList bss) = [BulletList (map (concatMap go) bss)]
    go (OrderedList attr bss) = [OrderedList attr (map (concatMap go) bss)]
    go b = [b]

    escapeAttrText :: T.Text -> T.Text
    escapeAttrText =
      T.replace "\"" "&quot;"
        . T.replace ">" "&gt;"
        . T.replace "<" "&lt;"
        . T.replace "&" "&amp;"

-- | Add clickable permalink anchors to every h2-h4 heading with an id, plus
-- short numeric aliases (for example @#5.5@ or @#1.4@) when a heading starts
-- with a section number such as @5.5@ or @5.@.
addHeadingAnchors :: Pandoc -> Pandoc
addHeadingAnchors (Pandoc meta blocks) =
  let existingIds = collectBlockIds blocks
      (_, blocks') = transformBlocks existingIds blocks
  in Pandoc meta blocks'
  where
    collectBlockIds :: [Block] -> [T.Text]
    collectBlockIds = concatMap collectBlock

    collectBlock :: Block -> [T.Text]
    collectBlock (Header _ (ident, _, _) _) = [ident | not (T.null ident)]
    collectBlock (Div (ident, _, _) bs) =
      [ident | not (T.null ident)] ++ collectBlockIds bs
    collectBlock (BlockQuote bs) = collectBlockIds bs
    collectBlock (BulletList bss) = concatMap collectBlockIds bss
    collectBlock (OrderedList _ bss) = concatMap collectBlockIds bss
    collectBlock _ = []

    transformBlocks :: [T.Text] -> [Block] -> ([T.Text], [Block])
    transformBlocks seen [] = (seen, [])
    transformBlocks seen (b : bs) =
      let (seen1, b') = transformBlock seen b
          (seen2, bs') = transformBlocks seen1 bs
      in (seen2, b' : bs')

    transformBlock :: [T.Text] -> Block -> ([T.Text], Block)
    transformBlock seen (Header lvl attr@(ident, _, _) inlines)
      | lvl >= 2 && lvl <= 4 && not (T.null ident) =
          let (seen', aliasInlines) = case leadingSectionNumber inlines of
                Just numId
                  | numId /= ident && numId `notElem` seen ->
                      ( numId : seen
                      , [Span (numId, ["plfh-anchor-alias"], [("aria-hidden", "true")]) []]
                      )
                _ -> (seen, [])
              anchorLink =
                Link
                  ( ""
                  , ["plfh-heading-anchor"]
                  , [("aria-label", "Direct link to this section"), ("title", "Copy direct link")]
                  )
                  [Str "#"]
                  ("#" <> ident, "")
          in (seen', Header lvl attr (aliasInlines ++ inlines ++ [Space, anchorLink]))
    transformBlock seen (Div attr bs) =
      let (seen', bs') = transformBlocks seen bs
      in (seen', Div attr bs')
    transformBlock seen (BlockQuote bs) =
      let (seen', bs') = transformBlocks seen bs
      in (seen', BlockQuote bs')
    transformBlock seen (BulletList bss) =
      let (seen', bss') = transformBlockLists seen bss
      in (seen', BulletList bss')
    transformBlock seen (OrderedList lattr bss) =
      let (seen', bss') = transformBlockLists seen bss
      in (seen', OrderedList lattr bss')
    transformBlock seen b = (seen, b)

    transformBlockLists :: [T.Text] -> [[Block]] -> ([T.Text], [[Block]])
    transformBlockLists seen [] = (seen, [])
    transformBlockLists seen (bs : rest) =
      let (seen1, bs') = transformBlocks seen bs
          (seen2, rest') = transformBlockLists seen1 rest
      in (seen2, bs' : rest')

    -- Match leading section numbers like "5.", "5.5", "1.4", or "3.4.1".
    leadingSectionNumber :: [Inline] -> Maybe T.Text
    leadingSectionNumber (Str tok : Space : _) = parseSectionNum tok
    leadingSectionNumber _ = Nothing

    parseSectionNum :: T.Text -> Maybe T.Text
    parseSectionNum raw =
      let cleaned = fromMaybe raw (T.stripSuffix "." raw)
          parts = T.splitOn "." cleaned
          validPart p = not (T.null p) && T.length p <= 2 && T.all isDigit p
          hasDot = T.any (== '.') raw
      in if hasDot && not (null parts) && all validPart parts
           then Just cleaned
           else Nothing

-- | Highlight a raw @.hs@ file using the same Pandoc + Skylighting pipeline.
haskellSourceCompiler :: Compiler (Item String)
haskellSourceCompiler = do
  item <- getResourceBody
  let fenced = "```haskell\n" ++ stripTrailingNewlines (itemBody item) ++ "\n```\n"
  pandocItem <- readPandocWith plfhReaderOpts (Item (fromFilePath "source.md") fenced)
  pure (item { itemBody = itemBody (writePandoc pandocItem) })
  where
    stripTrailingNewlines = reverse . dropWhile (`elem` ("\r\n" :: String)) . reverse

plfhMarkdownExtensions :: Extensions
plfhMarkdownExtensions =
  disableExtension Ext_tex_math_dollars
    . disableExtension Ext_tex_math_single_backslash
    . disableExtension Ext_tex_math_double_backslash
    . enableExtension Ext_fenced_code_attributes
    . enableExtension Ext_fenced_divs
    . enableExtension Ext_pipe_tables
    . enableExtension Ext_auto_identifiers
    . enableExtension Ext_header_attributes
    . enableExtension Ext_raw_html
    $ githubMarkdownExtensions

pageCtx :: String -> String -> String -> Context String
pageCtx baseUrl wasmRootfsUrl wasmGhcRev =
  constField "baseurl" baseUrl
    <> (if null wasmRootfsUrl then mempty else constField "wasmRootfsUrl" wasmRootfsUrl)
    <> (if null wasmGhcRev then mempty else constField "wasmGhcRev" wasmGhcRev)
    <> constField "siteTitle" "Programming Language Foundations in Haskell"
    <> constField "repoUrl" "https://github.com/TharkunAB/PLFH"
    <> constField "repoBranch" "main"
    <> constField "plfaUrl" "https://plfa.inf.ed.ac.uk/"
    <> constField "licenseName" "Creative Commons Attribution 4.0 International License"
    <> constField "licenseUrl" "https://creativecommons.org/licenses/by/4.0/"
    <> constField "ogImageUrl" (siteOrigin ++ "/images/og-dependent-haskell.png")
    <> field "ogDescription" mkOgDescription
    <> field "canonicalUrl" mkCanonicalUrl
    <> field "showChapterNav" mkShowChapterNav
    <> field "navOverview" (mkNavActive "overview/index.html")
    <> field "navBook" mkNavActiveBook
    <> field "navTour" (mkNavActive "tour/index.html")
    <> field "navPlayground" (mkNavActive "playground/index.html")
    <> field "navPlugins" (mkNavActive "plugins/index.html")
    <> field "navDepBase" (mkNavActive "dependent-libraries/index.html")
    <> field "navSetup" (mkNavActive "setup/index.html")
    <> field "navReference" mkNavActiveReference
    <> field "navRoadmap" (mkNavActive "roadmap/index.html")
    <> field "navCore" (mkNavActive "core/index.html")
    <> field "navSizedTypes" (mkNavActive "sized-types/index.html")
    <> field "navSystemDE" (mkNavActive "system-de/index.html")
    <> field "navAmbiguities" (mkNavActive "ambiguities/index.html")
    <> field "navChangelog" (mkNavActive "changelog/index.html")
    <> field "prevUrl" (mkNavUrl "prev")
    <> field "nextUrl" (mkNavUrl "next")
    <> field "srcUrl" mkSrcUrl
    <> field "moduleSrcUrl" mkModuleSrcUrl
    <> field "wasmInteractive" mkWasmInteractive
    <> field "plfaEditionLabel" (mkDefaultMeta "plfaEdition" "PLFA")
    <> field "plfaAuthorsLabel" (mkDefaultMeta "plfaAuthors" "Philip Wadler, Wen Kokke, and Jeremy G. Siek")
    <> defaultContext

mkCanonicalUrl :: Item a -> Compiler String
mkCanonicalUrl item = do
  mRoute <- getRoute (itemIdentifier item)
  let rel = case mRoute of
        Nothing -> "/"
        Just "index.html" -> "/"
        Just r
          | "/index.html" `isSuffixOf` r -> "/" ++ take (length r - length ("index.html" :: String)) r
          | otherwise                    -> "/" ++ r
  pure (siteOrigin ++ rel)

sourceCtx :: FilePath -> Context String -> Context String
sourceCtx path basePageCtx =
  constField "title" (sourceDisplayTitle path)
    <> constField "relPath" (sourceDisplayPath path)
    <> constField "githubUrl" (sourceGitHubUrl path)
    <> maybe mempty (constField "chapterUrl") (sourceChapterUrl path)
    <> (if "reference/dependent-base/" `isPrefixOf` path
          then constField "depBaseRefUrl" "/dependent-libraries/"
          else mempty)
    <> basePageCtx

sourceDisplayTitle :: FilePath -> String
sourceDisplayTitle path
  | "hs/PLFH/" `isPrefixOf` path =
      intercalate "." (splitDirectories (dropExtension (drop 3 path)))
  | "reference/dependent-base/" `isPrefixOf` path =
      intercalate "." (splitDirectories (dropExtension (drop 25 path)))
  | otherwise = takeFileName path

sourceDisplayPath :: FilePath -> String
sourceDisplayPath path
  | "reference/dependent-base/" `isPrefixOf` path =
      "TharkunAB/dependent-libraries: dependent-base/src/" ++ drop 25 path
  | otherwise = path

sourceGitHubUrl :: FilePath -> String
sourceGitHubUrl path
  | "reference/dependent-base/" `isPrefixOf` path =
      "https://github.com/TharkunAB/dependent-libraries/blob/main/dependent-base/src/" ++ drop 25 path
  | otherwise = "https://github.com/TharkunAB/PLFH/blob/main/" ++ path

-- | Standalone supporting client modules under hs/PLFH/ that are not chapters.
clientModuleNames :: [String]
clientModuleNames =
  [ "AnyWitnessIso"
  , "BigStepFunctional"
  , "BisimulationRenaming"
  , "InductionClient"
  , "ListsProof"
  , "RuntimeSmokeTest"
  ]

sourceChapterUrl :: FilePath -> Maybe String
sourceChapterUrl path
  | "hs/PLFH/Part" `isPrefixOf` path =
      let base = takeBaseName path
      in if base `elem` clientModuleNames
           then Nothing
           else Just ("/" ++ lowerPath base ++ "/")
  | otherwise = Nothing

buildSourceIndexMarkdown :: [FilePath] -> [FilePath] -> String
buildSourceIndexMarkdown chapMods depBaseIds =
  unlines $
    [ "Browse the Haskell modules for each chapter of PLFH and the"
    , "[`dependent-libraries`](https://github.com/TharkunAB/dependent-libraries) standard library monorepo (`dependent-base`)."
    , ""
    , "Compiler plugins live in"
    , "[`TharkunAB/dependent-plugins`](https://github.com/TharkunAB/dependent-plugins)"
    , "(see [Plugins](/plugins/)): `dependent-proof-search`, `dependent-obs-eq`,"
    , "`dependent-eqsat`, `dependent-refined`, and `dependent-productivity`."
    , ""
    , "## Chapter modules (" ++ show (length chapMods) ++ ")"
    , ""
    ]
      ++ map formatChapterRow chapMods
      ++ [ ""
         , "## `dependent-base` modules (" ++ show (length depBaseIds) ++ ")"
         , ""
         , "See [Dependent Libraries](/dependent-libraries/) for all eight packages, `dependent-hackage`, and the searchable `dependent-base` API summary."
         , ""
         ]
      ++ map formatPlainRow depBaseIds
  where
    formatChapterRow p =
      let modName = sourceDisplayTitle p
          chapLink = case sourceChapterUrl p of
            Just u  -> " ([chapter](" ++ u ++ "))"
            Nothing -> ""
      in "- [`" ++ modName ++ "`](" ++ sourceHref p ++ ")" ++ chapLink

    formatPlainRow p =
      "- [`" ++ sourceDisplayTitle p ++ "`](" ++ sourceHref p ++ ")"

mkDefaultMeta :: String -> String -> Item a -> Compiler String
mkDefaultMeta key fallback item = do
  mVal <- getMetadataField (itemIdentifier item) key
  pure (fromMaybe fallback mVal)

-- | Build a per-page OpenGraph description from frontmatter metadata.
mkOgDescription :: Item a -> Compiler String
mkOgDescription item = do
  mDesc <- getMetadataField (itemIdentifier item) "description"
  case mDesc of
    Just d -> pure d
    Nothing -> do
      mTitle <- getMetadataField (itemIdentifier item) "title"
      mMod <- getMetadataField (itemIdentifier item) "module"
      case (mTitle, mMod) of
        (Just t, Just modName) ->
          pure (t ++ " (" ++ modName ++ "): checked Dependent Haskell chapter in Programming Language Foundations in Haskell (PLFH).")
        (Just t, Nothing) ->
          pure (t ++ ": Programming Language Foundations in Haskell (PLFH), checked with GHC -XDependentTypes.")
        _ -> pure defaultDescription

-- | Show chapter navigation on book and reference pages, but omit it on
-- non-linear landing pages.
mkShowChapterNav :: Item a -> Compiler String
mkShowChapterNav item = do
  mPrev <- getMetadataField (itemIdentifier item) "prev"
  mNext <- getMetadataField (itemIdentifier item) "next"
  mMod <- getMetadataField (itemIdentifier item) "module"
  mRoute <- getRoute (itemIdentifier item)
  case (mPrev, mNext, mMod, mRoute) of
    (_, _, _, Just "overview/index.html") -> noResult "Hide nav on overview"
    (_, _, _, Just "tour/index.html") -> noResult "Hide nav on tour"
    (_, _, _, Just "transformers/index.html") -> noResult "Hide nav on transformers"
    (Nothing, Nothing, Nothing, Just "index.html") -> noResult "Hide nav on index"
    (Nothing, Nothing, Nothing, Just "404.html")   -> noResult "Hide nav on 404"
    _ -> pure "true"

-- | Mark a top-bar navigation link as active when its target route matches.
mkNavActive :: FilePath -> Item a -> Compiler String
mkNavActive target item = do
  mRoute <- getRoute (itemIdentifier item)
  if mRoute == Just target then pure "true" else noResult "Not active nav item"

-- | Mark the "Reference" dropdown as active on specification and changelog pages.
mkNavActiveReference :: Item a -> Compiler String
mkNavActiveReference item = do
  mRoute <- getRoute (itemIdentifier item)
  let referenceRoutes =
        [ Just "roadmap/index.html"
        , Just "core/index.html"
        , Just "sized-types/index.html"
        , Just "system-de/index.html"
        , Just "ambiguities/index.html"
        , Just "changelog/index.html"
        ]
  if mRoute `elem` referenceRoutes then pure "true" else noResult "Not reference section"

-- | Mark "The Book" navigation link as active on book chapters and index pages.
mkNavActiveBook :: Item a -> Compiler String
mkNavActiveBook item = do
  mRoute <- getRoute (itemIdentifier item)
  let nonBook =
        [ Just "overview/index.html"
        , Just "tour/index.html"
        , Just "playground/index.html"
        , Just "plugins/index.html"
        , Just "dependent-libraries/index.html"
        , Just "setup/index.html"
        , Just "roadmap/index.html"
        , Just "core/index.html"
        , Just "sized-types/index.html"
        , Just "system-de/index.html"
        , Just "ambiguities/index.html"
        , Just "changelog/index.html"
        , Just "transformers/index.html"
        , Just "404.html"
        ]
  if mRoute `elem` nonBook then noResult "Not book section" else pure "true"

mkNavUrl :: String -> Item a -> Compiler String
mkNavUrl key item = do
  mVal <- getMetadataField (itemIdentifier item) key
  case mVal of
    Nothing -> noResult ("No metadata field: " ++ key)
    Just path -> pure path

mkSrcUrl :: Item a -> Compiler String
mkSrcUrl item = do
  mVal <- getMetadataField (itemIdentifier item) "src"
  case mVal of
    Nothing -> noResult "No metadata field: src"
    Just rel -> pure ("https://github.com/TharkunAB/PLFH/blob/main/" ++ rel)

mkModuleSrcUrl :: Item a -> Compiler String
mkModuleSrcUrl item = do
  mVal <- getMetadataField (itemIdentifier item) "module"
  case mVal of
    Nothing -> noResult "No metadata field: module"
    Just modName ->
      let slug = lowerPath (map (\c -> if c == '.' then '/' else c) modName)
      in pure ("/source/" ++ slug ++ "/")

mkWasmInteractive :: Item a -> Compiler String
mkWasmInteractive item = do
  mMod <- getMetadataField (itemIdentifier item) "module"
  mPlay <- getMetadataField (itemIdentifier item) "playground"
  case (mMod, mPlay) of
    (Just _, _) -> pure "true"
    (_, Just _) -> pure "true"
    _           -> noResult "Not an interactive Wasm page"

-- | Prefix root-relative links with @PLFH_BASEURL@ for GitHub Pages project sites
-- (e.g. @/PLFH@), or relativize URLs when building for local preview.
applyBaseUrl :: String -> Item String -> Compiler (Item String)
applyBaseUrl "" item = relativizeUrls item
applyBaseUrl baseUrl item =
  pure $ fmap (withUrls prefixRoot) item
  where
    prefixRoot url
      | "//" `isPrefixOf` url      = url
      | baseUrl `isPrefixOf` url   = url
      | "/" `isPrefixOf` url       = baseUrl ++ url
      | otherwise                  = url
