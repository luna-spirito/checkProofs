{-|
Module      : SortDecls
Description : Topologicaly sort DeclConversions

Topologicaly sort DeclConversions and check for cyrcle dependencies
-}
module SortDecls (sorteDeclConvrs) where

import GHC.Plugins ( Id, idName, nameSrcSpan )
import GHC.Types.SrcLoc ( srcSpanToRealSrcSpan, srcSpanStartLine, srcSpanStartCol )
import Data.Graph
import Data.Function (on)
import Data.List (find, minimumBy)
import Data.List.NonEmpty (toList)
import Data.Maybe (mapMaybe)

import AstInfo

sorteDeclConvrs :: [DeclConversions] -> Either Cyrcles [DeclConversions]
sorteDeclConvrs declConvrs = topoSort $ toNodes declConvrs

--            (value,              key, depend_on)
type EdgeDC = (DeclConversions,    Id,  [Id])
type Cyrcles = [[Id]]

toNodes :: [DeclConversions] -> [EdgeDC]
toNodes decls = map (\dc@(decl_id, cnvrs) -> (dc, decl_id, cnInfoStr cnvrs)) decls
  where
    -- Dependencies for the topological order: every declaration whose
    -- identifier is quoted in an annotation (e.g. @T.prop 'lemma1@)
    -- must be proved first, so its rule is registered.
    cnInfoStr :: [Conversion] -> [Id]
    cnInfoStr = concatMap (mapMaybe findIdByName . maybe [] annNameRefs . cn_ann)
    findIdByName nm = find (nameMatchesId nm) (map fst decls)



topoSort :: [EdgeDC] -> Either Cyrcles [DeclConversions]
topoSort dc_edges =
  case stronglyConnComp dc_edges of
    cyclic@(_:_)
      | any isCycle cyclic -> Left (collectCycles cyclic)
    _ -> Right (kahnOrder dc_edges)
  where
    isCycle :: SCC DeclConversions -> Bool
    isCycle (AcyclicSCC _) = False
    isCycle _ = True

    collectCycles :: [SCC DeclConversions] -> Cyrcles
    collectCycles = foldr go []
      where
        go :: SCC DeclConversions -> Cyrcles -> Cyrcles
        go (NECyclicSCC vs) acc = map fst (toList vs) : acc
        go _ acc = acc

-- | Deterministic dependency order: dependencies first; among the
-- declarations made available at the same time the earliest declared
-- (by source span) goes first. GHC's bind order may vary between
-- runs, and 'stronglyConnComp' propagates it, so the traversal order
-- is fixed here by source spans.
kahnOrder :: [EdgeDC] -> [DeclConversions]
kahnOrder edges = go [] (map keyOf edges)
  where
    keyOf (_, k, _)    = k
    declOf k           = head [d | (d, k', _) <- edges, k' == k]
    depsOf k           = concat [ds | (_, k', ds) <- edges, k' == k]
    go _     []        = []
    go placed waiting  =
      let ready = [kv | kv <- waiting, all (`elem` placed) (depsOf kv)]
          k     = minimumBy (compare `on` (spanKey . declOf)) ready
      in declOf k : go (k : placed) (filter (/= k) waiting)

-- | Source position of a declaration. All declarations come from the
-- analyzed file, so line and column are enough.
spanKey :: DeclConversions -> (Int, Int)
spanKey (decl_id, _) = case srcSpanToRealSrcSpan (nameSrcSpan (idName decl_id)) of
  Just rsp -> (srcSpanStartLine rsp, srcSpanStartCol rsp)
  Nothing  -> (maxBound, maxBound)
