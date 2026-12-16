# checkProofs

Minimalistic equational reasoning proof-checker in Haskell, for Haskell. Developed by [Arina Ivanova](https://github.com/Arishkamu) (as part of the bachelor thesis for AIM'26, HSE SPB) and [Yuriy Sobolev](https://github.com/luna-spirito) (MSE, ITMO University).

Goal of the project: developing a minimalistic (GHC-API-based) proof-checker for proving properties/laws of pure Haskell functions via step-by-step equational reasoning.

For example:
- `fmap id (fmap id xs) = xs` for any Functor:

  ```hs
  fmapIdTwice :: FunctorL f => f a -> f a
  fmapIdTwice xs =
       fmap id (fmap id xs) --. T.law 'functorId
   === fmap id xs           --. T.law 'functorId
   === xs
  ```
- `map id xs = xs`:
```hs
mapIdEqId :: [a] -> [a]
mapIdEqId a =
     map id a
 === case a of
      -- `case`-of over constructors of a positive data type
      -- allows to prove a step by IH
      [] ->
            map id []            --. T.def 'map
         === []
       x:xs ->
            map id (x:xs)        --. T.def 'map
         === (id x) : map id xs  --. T.rec
         === (id x) : xs         --. T.def 'id
         === x : xs
 === a
```

See `examples/` for more use cases (WIP), and at `test/golden/` to see the results of checking them.

Not a general-purpose theorem prover.

## How it works

1. The checked file is loaded through GHC API, type-checked, desugared to Core.
2. The untrusted tactic layer (`CheckProofs.hs`) recognizes `===` chains and `--.` tactic annotations. Tactic expressions are compiled and run in the interpreted GHC session, allowing the use of user-defined tactics (see `examples/CustomTactic.hs`).
3. Untrusted tactics generate proofs by interacting via safe Kernel API (`src/Kernel.hs`). Invalid transitions are rejected.

## Running

```bash
cabal build
```

Run the default example file [examples/AllGoodExamples.hs](examples/AllGoodExamples.hs):

```bash
cabal run
```

Run the checker on a specific file:

```bash
cabal run checkProofs -- examples/ProofsInduction.hs
```

## Writing proofs

A proof is written as an chain of steps, lines joined via "===" operator. Tactic annotations are attached wit `--.`

```haskell
composeLeftNeutral :: (a -> b) -> a -> b
composeLeftNeutral f =
     (id . f)          --. T.def '(.)
 === (\x -> id (f x))  --. T.def 'id
 === (\x -> f x)       --. T.eta
 === f                 --. T.qed
```

The first line and the last line are the theorem's endpoints. The definition above is a proof that `id . f = f`.

Unannotated steps are checked automatically by the normalizer.

### Standard tactics

- `T.def 'f` — unfold the definition of `f` at the first difference. The quoted name must be the function applied at that site.
- `T.defRec 'f n` — unfold the `n`-th appearance (1-based) of `f` instead of the first difference.
- `T.prop 'lemma` — fire a previously proved lemma as a rewrite rule at the first difference.
- `T.extProp 'lemma` — funExt variation of `prop`. Applies eta-contraction to both sides of the lemma before rewriting.
- Variations for typeclasses:
  - `T.inst 'method` — `T.def` for typeclass methods; resolves & applies.
  - `T.law 'method` — `T.prop` for typeclass laws. Rewrites by a law of a type class at a dictionary of the class in scope, or at an instance whose proof of the law was checked.
  - `T.extLaw 'method` — funExt variation of `T.law`
- `T.eta` — eta-reduction at the first difference.
- `T.beta` — prove a transition by the trusted normalizer (normalizes both endpoints and checks equality).
- `T.reversed t` — use the mirror image of tactic `t`.
- `T.postulate` — accept the current transition as an axiom.
- `T.qed` — end-of-chain marker.
- `T.rec` — use an available induction hypothesis matching the first difference.
- `T.recNamed "xs"` — use the induction hypothesis belonging to binder `xs`.

### Custom tactics

A tactic has type:
```hs
type Tactic = CoreExpr -> CoreExpr -> KernelM (Maybe Theorem)
```

User tactics are regular functions. For example:

```hs
byNormalization :: Tactic
byNormalization l r = attempt (kernelBeta l r)

byNormalizationR :: Tactic
byNormalizationR = T.reversed byNormalization

betaChar :: Char
betaChar =
  (\x -> x) 'b'  --. byNormalization
 === 'b'         --. T.qed
```

(See `examples/CustomTactic.hs`)

 ### Case-splits

 `CheckProofs` recognizes `case`-matching as a step of the chain:

 ```hs
mono3LawMaybe :: Maybe a -> Maybe b -> Maybe c -> Maybe ((a, b), c)
mono3LawMaybe as bs cs =
     fmap r2l (as *&* (bs *&* cs))
 === case (as, bs, cs) of
       (Nothing, _, _) ->
            fmap r2l (Nothing *&* (bs *&* cs))
        === ... -- omitted
        === (Nothing *&* bs) *&* cs
        
       (Just a, Nothing, _) ->
            fmap r2l (Just a *&* (Nothing *&* cs))
        === ... -- omitted
        === (Just a *&* Nothing) *&* cs
        
       (Just a, Just b, Nothing) ->
            fmap r2l (as *&* (bs *&* Nothing))
        === ... -- omitted
        === (as *&* bs) *&* Nothing
        
       (Just a, Just b, Just c) ->
            fmap r2l (Just a *&* (Just b *&* Just c))
        === ... -- omitted
        === (Just a *&* Just b) *&* Just c
  === (as *&* bs) *&* cs
```

### Induction

`case` statement, used as a step in a chain `L === L1 === case ... === R1 === R`, can also be used to prove `L1 == R1` using induction hypothesis on a datatype accepted by the checker’s positivity check

```hs
idMapId :: [a] -> [a]
idMapId xs =
      id (map id xs)           --. T.def 'id
  === map id xs
  === case xs of
          [] ->
                map id []      --. T.def 'map
            === []
          x:xs ->
                map id (x:xs)  --. T.def 'map
            === id x:map id xs --. T.def 'id
            === x:map id xs    --. T.rec
            === x:xs
  === xs                       --. T.reversed (T.def 'id)
  === id xs
```

- The split must be a single case on a value parameter of the declaration that occurs in the goal.
- The type of the variable must e a positive data type.
- Every constructor must be listed once, as-is.
  - Nested patterns (`x:y:zs`), `_`, literals, newtypes, GADTs are currently rejected for induction.

Nested recursion also supported:
```hs
data Rose a = Rose a [Rose a]
```
In general, handling such recursive types requires using recursors of form:
```
-- TWO separate motives!
{motive_1 : Rose α → Sort u} → {motive_2 : List (Rose α) → Sort u} →
      -- Motive 1, handling the top-level constructor
      (rose : (a : α) → (rs : List (Rose α)) → motive_2 rs → motive_1 (Rose.rose a rs)) →
      -- Motive 2, handling the list:
      motive_2 [] → (head → tail → motive_1 head → motive_2 tail → motive_2 (head :: tail)) →
    (t : Rose α) → motive_1 t

```

We implement this mechanism by using nested `case`:
```hs
mapRose :: (a -> b) -> Rose a -> Rose b
mapRose f (Rose x rs) = Rose (f x) (map (mapRose f) rs)

roseId :: Rose a -> Rose a
roseId r =
     mapRose id r
 === case r of -- "Main" case
      Rose x rs ->
           mapRose id (Rose x rs)                        --. T.def 'mapRose
        === Rose (id x) (map (mapRose id) rs)
        === Rose (id x) (case rs of -- "Auxiliary" case
             []   -> map (mapRose id) []                 --. T.def 'map
                 === []
             y:ys -> map (mapRose id) (y:ys)             --. T.def 'map
                 === mapRose id y : map (mapRose id) ys  --. T.rec
                 === y : map (mapRose id) ys             --. T.rec
                 === y : ys)
        === Rose (id x) rs                               --. T.def 'id
        === Rose x rs
 === r
```
In this example, the "auxiliary" case complements the plan introduced by the "main" case.

(See `examples/ProofsInduction.hs`)

## Laws

Just like regular properties, typeclass laws are introduced as methods of a typeclass.

```hs
class Functor f => FunctorL f where
  functorId :: f a -> f a
  functorId xs = fmap id xs === xs -- Declaration of the law
```

All instances of the typeclass must provide explicit proof for the stated law.

Typeclass laws can later be used in polymorphic code:
```hs
fmapIdTwice :: FunctorL f => f a -> f a
fmapIdTwice xs =
      fmap id (fmap id xs) --. T.law 'functorId
  === fmap id xs           --. T.law 'functorId
  === xs
```

(See `examples/ProofsLaws.hs`)
