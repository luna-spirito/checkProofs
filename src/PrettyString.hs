{-# LANGUAGE RecordWildCards, FlexibleInstances #-}
{-# OPTIONS_GHC -Wno-orphans #-}
{-|
Module      : PrettyString
Description : Creat pretty string for app data types

This module creates string representations for types and data from AstInfo and ProofBase using instance Outputable. Expression rendering lives in "Kernel" ('prettyString', 'prettyExpr') and is re-exported here.
-}
module PrettyString (prettyString, prettyStringReport, prettyType) where

import GHC.Utils.Outputable
    ( Outputable(..),
      IsLine((<+>), text),
      nest,
      withPprStyle,
      defaultUserStyle,
      defaultSDocContext,
      renderWithContext,
      sdocLineLength,
      IsDoc(($$)) )

import GHC.Types.Id ( idType )
import GHC.Core.Type ( Type, splitForAllTyVar_maybe, splitFunTy_maybe, mkFunTy )
import GHC.Core.Predicate ( isDictTy )

import Data.Maybe (isNothing, fromMaybe)

import AstInfo
import Kernel ( prettyString, prettyExpr )



instance Outputable Conversion where
  ppr c =
    text "Conversion"
      $$ nest 2 (
           text "lhs:"  <+> ppr (cn_lhs c)
        $$ text "rhs:"  <+> ppr (cn_rhs c)
        $$ text "ann:"  <+> ppr (cn_ann c)
      )



-- | Print a type on the header line: like 'prettyString', but never
-- line-wrapped, with the leading foralls dropped (a class method is
-- quantified over its class variable, then over the dictionary, then
-- again over its own variables).
prettyType :: Type -> String
prettyType ty =
  renderWithContext (defaultSDocContext { sdocLineLength = 1000000 }) $
    withPprStyle defaultUserStyle (ppr (dropLeading ty))
  where
    dropLeading t = case splitForAllTyVar_maybe t of
      Just (_, body) -> dropLeading body
      Nothing -> case splitFunTy_maybe t of
        Just (flag, mult, arg, res) | isDictTy arg ->
          mkFunTy flag mult arg (dropLeading res)
        _ -> t

-- | The report: one block per declaration, dependencies first, closed
-- by the summary line.
--
-- > name args :: type
-- >     first form
-- >     ==> final form
-- >     error: reason        (failed declarations only)
--
-- A law of a class is marked @(law)@; a method proving a law for an
-- instance is titled by the law and its instance instead of the
-- compiler-generated method name ('dr_owner'). Forms are rendered by
-- 'prettyExpr', the type by 'prettyType'.
prettyStringReport :: Report -> String
prettyStringReport report = concatMap entry report ++ summary
  where
    entry DeclReport{..} =
      header ++ concatMap formLine dr_forms
        ++ maybe "" (labeled 4 "error: ") dr_error
      where
        header = fromMaybe
          (unwords (prettyString dr_name : map prettyString dr_args)
             ++ " :: " ++ prettyType (idType dr_name))
          dr_owner
          ++ (if dr_law then " (law)" else "") ++ "\n"
        formLine (f, fi) =
          labeled 4 "" (prettyExpr f)
            ++ labeled 4 "==> " (prettyExpr fi)

    -- a law is not a proof: it is stated, and counted on its own
    laws   = length [ () | dr <- report, dr_law dr, isNothing (dr_error dr) ]
    proved = length [ () | dr <- report, isNothing (dr_error dr), not (dr_law dr) ]
    failed = length report - proved - laws
    summary = "proved: " ++ show proved ++ ", failed: " ++ show failed
              ++ (if laws > 0 then ", laws: " ++ show laws else "") ++ "\n"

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
