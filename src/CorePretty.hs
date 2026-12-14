{-# LANGUAGE FlexibleContexts #-}

-- | Source-level rendering of Core expressions for logs and errors.
module CorePretty
  ( prettyString
  , prettyRaw
  , prettyExpr
  , nameWithMod
  , isDictId
  ) where

import GHC.Core
import GHC.Core.Predicate (isDictTy)
import GHC.Plugins hiding (appPrec)

import Data.List (intercalate)

-- | Like GHC's own display, without unique suffixes on internal names.
prettyString :: Outputable a => a -> String
prettyString = showSDocUnsafe . withPprStyle defaultUserStyle . ppr

-- | 'prettyString' on one line.
prettyRaw :: Outputable a => a -> String
prettyRaw =
  renderWithContext (defaultSDocContext { sdocLineLength = 1000000 })
    . withPprStyle defaultUserStyle . ppr

-- | Occurrence name qualified by its defining module when it has one.
nameWithMod :: Name -> String
nameWithMod n =
  maybe occ (\m -> moduleNameString (moduleName m) ++ "." ++ occ) (nameModule_maybe n)
  where
    occ = occNameString (getOccName n)

appPrec :: Int
appPrec = 10

prettyExpr :: CoreExpr -> String
prettyExpr e = showsE 0 e ""

showsE :: Int -> CoreExpr -> ShowS
showsE p expr = case expr of
  Var v
    | isSymOcc (getOccName v) -> showParen True (showString (prettyString v))
    | otherwise               -> showString (prettyString v)
  Lit l -> showString (prettyString l)
  Cast e _ -> showsE p e
  Tick _ e -> showsE p e
  Type _ -> showString "<type>"
  Coercion _ -> showString "<coercion>"
  App{} ->
    let (h, as) = collectApp expr
        ppH | atom h    = showsE 0 h
            | otherwise = showParen True (showsE 0 h)
    in showParen (p > appPrec) $
         ppH . foldl (.) id [showChar ' ' . ppArg a | a <- as, visibleArg a]
  Lam{} | (bs, body) <- collectValLams expr, not (null bs) ->
    showParen (p > 0) $
      showString ("\\ " ++ unwords (map prettyString bs) ++ " -> ")
        . showsE 0 body
  Lam _ e -> showsE p e
  Let (NonRec b r) body ->
    showParen (p > 0) $
      showString ("let " ++ prettyString b ++ " = ")
        . showsE 0 r . showString " in " . showsE 0 body
  Let (Rec _) _ -> showString (prettyString expr)
  Case scrut _ _ alts ->
    showParen (p > 0) $
      showString ("case " ++ showsE 0 scrut "" ++ " of { ")
        . showString (intercalate "; " (map ppAlt alts))
        . showString " }"
    where
      ppAlt (Alt con bs rhs) =
        unwords (conStr con : [prettyString b | b <- bs, shownBinder b])
          ++ " -> " ++ showsE 0 rhs ""
      conStr DEFAULT = "_"
      conStr (LitAlt l) = prettyString l
      conStr (DataAlt dc)
        | isSymOcc (getOccName dc) = "(" ++ prettyString dc ++ ")"
        | otherwise                = prettyString dc
  where
    ppArg a
      | atomArg a = showsE 0 a
      | otherwise = showParen True (showsE 0 a)

collectApp :: CoreExpr -> (CoreExpr, [CoreExpr])
collectApp (App f a) = (h, as ++ [a]) where (h, as) = collectApp f
collectApp e = (e, [])

atom :: CoreExpr -> Bool
atom Var{} = True
atom Lit{} = True
atom _ = False

stripSpineInvis :: CoreExpr -> CoreExpr
stripSpineInvis (App f a)
  | visibleArg a = App (stripSpineInvis f) a
  | otherwise    = stripSpineInvis f
stripSpineInvis e = e

atomArg :: CoreExpr -> Bool
atomArg a = case stripSpineInvis a of
  Var{} -> True
  Lit{} -> True
  _ -> False

visibleArg :: CoreExpr -> Bool
visibleArg Type{} = False
visibleArg Coercion{} = False
visibleArg a = not (isDictArg a)

collectValLams :: CoreExpr -> ([Id], CoreExpr)
collectValLams (Lam b e)
  | shownBinder b = (b : bs, body) where (bs, body) = collectValLams e
collectValLams e = ([], e)

shownBinder :: Id -> Bool
shownBinder b = not (isTyVar b) && not (isDictId b)

isDictId :: Id -> Bool
isDictId v = isDictTy (idType v)

isDictArg :: CoreExpr -> Bool
isDictArg (Var v) = isDictId v
isDictArg e = case headId e of
  Just v -> isEvidenceOcc (occNameString (getOccName v))
  Nothing -> False
  where
    isEvidenceOcc occ = take 1 occ == "$" && length occ > 1

headId :: CoreExpr -> Maybe Id
headId (Var v) = Just v
headId (App f _) = headId f
headId (Cast e _) = headId e
headId _ = Nothing
