{-# LANGUAGE RecordWildCards, FlexibleInstances #-}
{-# OPTIONS_GHC -Wno-orphans #-}
{-|
Module      : PrettyString
Description : Creat pretty string for app data types

This module creates string representations for types and data from AstInfo and ProofBase using instance Outputable. Expression rendering lives in "Kernel" ('prettyString', 'prettyExpr') and is re-exported here.
-}
module PrettyString (prettyString, prettyStringReport) where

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
import GHC.Core.Type ( Type, dropForAlls )

import Data.Maybe (isNothing)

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
