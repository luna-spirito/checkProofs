{-|
Module      : SortDecls
Description : Topologicaly sort DeclConversions

Topologicaly sort DeclConversions and check for cyrcle dependencies
-}
module SortDecls (sorteDeclConvrs) where

import GHC (Id)
import Data.Graph
import Data.Maybe (mapMaybe)
import Data.List (find)
import Data.List.NonEmpty (toList)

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
    cnInfoStr = concatMap (mapMaybe findIdByName . annNameRefs . cn_ann)
    findIdByName nm = find (nameMatchesId nm) (map fst decls)



topoSort :: [EdgeDC] -> Either Cyrcles [DeclConversions]
topoSort dc_edges =
  case stronglyConnComp dc_edges of
    cyclic@(_:_)
      | any isCycle cyclic -> Left (collectCycles cyclic)
    sccs -> Right [ v | AcyclicSCC v <- sccs ]
  where

    isCycle :: SCC DeclConversions -> Bool
    isCycle (AcyclicSCC _) = False
    isCycle _              = True

    collectCycles :: [SCC DeclConversions] -> Cyrcles
    collectCycles =
      foldr go []
      where
        go :: SCC DeclConversions -> Cyrcles -> Cyrcles
        go (NECyclicSCC vs) acc = map fst (toList vs) : acc
        go _ acc                = acc
