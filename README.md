# checkProofs

This is the project containing bachelor thesis AIM'26 HSE SPB
Main goal:
Creating application for verifying proofs in equational reasoning style in Haskell

---

## Features

- This project is runned by Cabal
- To process default file [AllGoodExamples.hs](examples/AllGoodExamples.hs) or pass your own to arguments
- File [src\ProofBase.hs](src/ProofBase.hs) contains description of annotation language and
- [info.md](info.md) contains notes about developing process

---

## Basic defenitions

For implementation puorposes all the function defenitions should be consistent. We use [haskell report 2010](https://www.haskell.org/onlinereport/haskell2010/)

- To succesfully execute you own module please use provided annotation options and use module [src/ProofBase.hs](src/ProofBase.hs)
``` bash
ghc <file path> <path to the repo>/src/ProofBase.hs
```
- To process default file [AllGoodExamples.hs](examples/AllGoodExamples.hs) or pass your own to arguments

---

## Experiments

- GHC = 9.12.2
- Cabal = 3.14.2.0
- Directory examples contains number of theorems with proofs to run experiments. Incuding
    * Instances for class types Functor, Applicative and Monad for basic types like: Maybe, Either, Arrow (->)
    * Theorems of Monad equality to AltMonad defenition
    * Prooves of liftM and liftA is fmap

---

## Build

``` bash
cabal run
```
or

``` bash
cabal run checkProofs -- <file path>
```

### Induction

A bare `case` on a declaration parameter with every constructor listed
enables structural induction. Inside a branch, `T.rec` uses the hypothesis
for the recursive field matching the first difference, and
`T.recNamed "xs"` selects it by binder name. Nested patterns (`x:y:zs`),
default alternatives and non-positive recursion are rejected in this
version. A nested recursive field (`rs` in `data Rose a = Rose a [Rose a]`)
gets its hypothesis from a `case` on it inside the branch, at the position of
the field; the branches of that nested `case` prove the same goal for the
nested type. See [examples/ProofsInduction.hs](examples/ProofsInduction.hs).

### Instance laws

State a law as the default definition of a class method, written as a
single `===` chain:

```haskell
class Functor f => FunctorL f where
  functorId :: f a -> f a
  functorId xs = fmap id xs === xs
```

Every instance of the class must define the method with a proof chain
from the law's left-hand side to its right-hand side. In polymorphic
code, `T.law 'functorId` rewrites by the law, and `T.extLaw 'functorId`
also applies it to the bare function. See
[examples/ProofsLaws.hs](examples/ProofsLaws.hs) and
[examples/ProofsLawsFailure.hs](examples/ProofsLawsFailure.hs).

### Unfolding external definitions

By default the checker only unfolds definitions from the checked module and
its home-module imports. To unfold definitions from installed packages, point
`CHECKPROOFS_PKG_DB` at a package db whose units were built with
`-fexpose-all-unfoldings` (recursive functions need it; non-recursive ones
usually have an unfolding already):

``` bash
CHECKPROOFS_PKG_DB=/path/to/package.db cabal run checkProofs -- <file path>
```

The db is searched before the global one, so a rebuilt `ghc-internal` of the
same unit id shadows the installed one.

---

## Haddock
run
``` bash
cabal haddock --haddock-executables
```
to create fresh Haddock or you can look into [papers\haddock-21052026](papers/haddock-21052026) to see version for thesis

---

## Papers

You can check final version of thesis paper in russian language

---
Arina Ivanova
