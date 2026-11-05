{-# LANGUAGE RecordWildCards, FlexibleInstances #-}
{-# OPTIONS_GHC -Wno-orphans #-}
{-|
Module      : PrettyString
Description : Creat pretty string for app data types

This module creates string representations for types and data from AstInfo and ProofBase using instance Outputable.
-}
module PrettyString (prettyString, prettyStringReport) where

import GHC.Utils.Outputable
    ( Outputable(..),
      IsLine((<+>), text),
      nest,
      showSDocUnsafe,
      withPprStyle,
      defaultUserStyle,
      defaultSDocContext,
      renderWithContext,
      sdocLineLength,
      IsDoc(($$)) )

import GHC.Core ( CoreExpr, Expr(..), Bind(..), Alt(..), AltCon(..) )
import GHC.Types.Var ( Id, isTyVar )
import GHC.Types.Id ( idType )
import GHC.Types.Name ( getOccName )
import GHC.Types.Name.Occurrence ( isSymOcc, occNameString )
import GHC.Core.Type ( Type, dropForAlls )
import GHC.Core.Predicate ( isDictTy )

import Data.List (intercalate)
import Data.Maybe (isNothing)

import AstInfo



instance Outputable Conversion where
  ppr c =
    text "Conversion"
      $$ nest 2 (
           text "lhs:"  <+> ppr (cn_lhs c)
        $$ text "rhs:"  <+> ppr (cn_rhs c)
        $$ text "ann:"  <+> ppr (cn_ann c)
      )



-- | Print without GHC unique suffixes on internal (local) names.
prettyString :: (Outputable a) => a -> String
prettyString = showSDocUnsafe . withPprStyle defaultUserStyle . ppr

-- | Print a type on the header line: like 'prettyString', but never
-- line-wrapped, with the leading foralls and constraints dropped.
prettyType :: Type -> String
prettyType ty =
  renderWithContext (defaultSDocContext { sdocLineLength = 1000000 }) $
    withPprStyle defaultUserStyle (ppr (dropForAlls ty))

-- | The report: one block per declaration, dependencies first, closed
-- by the summary line.
--
-- > name args :: type
-- >     first form
-- >     ==> final form
-- >     error: reason        (failed declarations only)
--
-- Forms are rendered by 'prettyExpr', the type by 'prettyType'.
prettyStringReport :: Report -> String
prettyStringReport report = concatMap entry report ++ summary
  where
    entry DeclReport{..} =
      header ++ concatMap formLine dr_forms
        ++ maybe "" (labeled 4 "error: ") dr_error
      where
        header = unwords (prettyString dr_name : map prettyString dr_args)
                   ++ " :: " ++ prettyType (idType dr_name) ++ "\n"
        formLine (f, fi) =
          labeled 4 "" (prettyExpr f)
            ++ labeled 4 "==> " (prettyExpr fi)

    proved = length [ () | dr <- report, isNothing (dr_error dr) ]
    failed = length report - proved
    summary = "proved: " ++ show proved ++ ", failed: " ++ show failed ++ "\n"

    -- every line of the string indented under the label: first line
    -- right after it, the rest aligned to the label width; empty
    -- lines stay empty
    labeled indent label s =
      let pad   = replicate (indent + length label) ' '
          align l' = if null l' then "" else pad ++ l'
      in  case lines s of
            []     -> pad ++ "\n"
            (l:ls) -> replicate indent ' ' ++ label ++ l ++ "\n"
                        ++ concatMap ((++ "\n") . align) ls



---- USER-FACING EXPRESSION RENDERING
-- $userexpr
-- Proof-chain endpoints rendered the way they are written in the
-- source: type applications, dictionary arguments and binders, casts
-- and ticks are omitted. The full desugared Core remains in the log
-- (logs\/app.txt).

-- | Application precedence; arguments of an application are rendered
-- atomically, so anything looser gets parenthesized.
appPrec :: Int
appPrec = 10

prettyExpr :: CoreExpr -> String
prettyExpr e = showsE 0 e ""

showsE :: Int -> CoreExpr -> ShowS
showsE p expr = case expr of
  Var v | isSymOcc (getOccName v)
          -> showParen True (showString (prettyString v))
        | otherwise
          -> showString (prettyString v)
  Lit l      -> showString (prettyString l)
  Cast e _   -> showsE p e
  Tick _ e   -> showsE p e
  Type _     -> showString "<type>"
  Coercion _ -> showString "<coercion>"
  App{} ->
    let (h, as) = collectApp expr
        ppH | atom h    = showsE 0 h
            | otherwise = showParen True (showsE 0 h)
    in  showParen (p > appPrec)
          (ppH . foldl (.) id [showChar ' ' . ppArg a | a <- as, visibleArg a])
  Lam{} | (bs, body) <- collectValLams expr
        , not (null bs) ->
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
    -- an argument is shown atomically only if it stays atomic once
    -- its invisible arguments are peeled off
    ppArg a
      | atomArg a = showsE 0 a
      | otherwise = showParen True (showsE 0 a)

-- | Split an application spine into head and arguments.
collectApp :: CoreExpr -> (CoreExpr, [CoreExpr])
collectApp (App f a) = (h, as ++ [a]) where (h, as) = collectApp f
collectApp e         = (e, [])

atom :: CoreExpr -> Bool
atom Var{} = True
atom Lit{} = True
atom _     = False

-- | Peel invisible arguments off an application spine: an expression
-- like @id \@a@ is atomic for the user, it reads as @id@.
stripSpineInvis :: CoreExpr -> CoreExpr
stripSpineInvis (App f a)
  | visibleArg a = App (stripSpineInvis f) a
  | otherwise    = stripSpineInvis f
stripSpineInvis e = e

-- | Is the argument atomic once its invisible arguments are peeled?
atomArg :: CoreExpr -> Bool
atomArg a = case stripSpineInvis a of
  Var{} -> True
  Lit{} -> True
  _     -> False

-- | Arguments invisible at the source level: type and coercion
-- applications ('isDictArg' dictionaries).
visibleArg :: CoreExpr -> Bool
visibleArg Type{}     = False
visibleArg Coercion{} = False
visibleArg a          = not (isDictArg a)

-- | Leading value-lambda binders and the body under them; type and
-- dictionary binders are skipped.
collectValLams :: CoreExpr -> ([Id], CoreExpr)
collectValLams (Lam b e)
  | shownBinder b = (b : bs, body) where (bs, body) = collectValLams e
collectValLams e = ([], e)

-- | Is the binder shown to the user? Type and dictionary binders are
-- implicit at the source level.
shownBinder :: Id -> Bool
shownBinder b = not (isTyVar b) && not (isDictId b)

isDictId :: Id -> Bool
isDictId v = isDictTy (idType v)

-- | Is the argument invisible at the source level? Either a
-- dictionary variable, or an application of a compiler-generated
-- evidence function (instances @$f…@, superclass selectors @$p1…@,
-- method defaults @$c…@).
isDictArg :: CoreExpr -> Bool
isDictArg (Var v) = isDictId v
isDictArg e = case headId e of
  Just v  -> isEvidenceOcc (occNameString (getOccName v))
  Nothing -> False
  where
    isEvidenceOcc occ = take 1 occ == "$" && length occ > 1

headId :: CoreExpr -> Maybe Id
headId (Var v)    = Just v
headId (App f _)  = headId f
headId (Cast e _) = headId e
headId _          = Nothing
