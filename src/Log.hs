{-|
Module      : Log
Description : Tree-shaped debug log shared by the kernel and the checker
License     : MIT

The log is a forest accumulated newest-first and rendered oldest-first.
A region of computation becomes one node with children ('LogScope'),
anything emitted inside it nests under it — so a failing conversion is
read as its own subtree instead of a flat firehose. Rendering goes
through difference lists ('ShowS'): the tree is assembled once, with
no quadratic (++)
-}
module Log
  ( LogNode(..)
  , renderLog
  ) where

-- | One log entry: a leaf line or a scope with the entries emitted
-- inside it.
data LogNode
  = LogLine String
  | LogScope String [LogNode]

-- | Render a newest-first forest into a box-drawing tree, oldest
-- entry first. Plain text: the output must stay greppable.
renderLog :: [LogNode] -> String
renderLog forest = level "" (reverse forest) ""

level :: String -> [LogNode] -> ShowS
level _   []     = id
level ind [x]    = node ind True x
level ind (x:xs) = node ind False x . level ind xs

node :: String -> Bool -> LogNode -> ShowS
node ind last_ (LogLine msg) =
  wrap firstP contP msg . nl
  where (firstP, contP) = prefixes ind last_
node ind last_ (LogScope hdr xs) =
  wrap firstP contP hdr . nl . level contPs xs
  where
    (firstP, contP) = prefixes ind last_
    contPs = ind ++ pipe last_

-- an entry: its first line hangs from the twig, continuation lines
-- from the vertical line of the entry
wrap :: String -> String -> String -> ShowS
wrap firstP contP msg = case lines msg of
  []     -> id
  (l:ls) -> showString firstP . showString l
              . foldr (\l' k -> nl . showString contP . showString l' . k) id ls

nl :: ShowS
nl = showChar '\n'

prefixes :: String -> Bool -> (String, String)
prefixes ind True  = (ind ++ "└─ ", ind ++ "   ")
prefixes ind False = (ind ++ "├─ ", ind ++ "│  ")

pipe :: Bool -> String
pipe True  = "   "
pipe False = "│  "
