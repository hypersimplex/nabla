<p align="center">
  <img src="images/nabla.svg" alt="Nabla logo" width="150">
</p>

<h1 align="center">$\nabla$</h1>

Experimenting with lazy functional language from first principles, with inspiration from Miranda, Haskell, Rust. End-goal: usable as an lightweight embeddable functional language for use in games and other apps.

Planned features & non-features:
- simple forward sequenced pipeline for now
- not optimizing for efficient compilation for now (yes, I'm abusing `clone` for now)
- no support for polymorphic recursion
- support for parametric polymorphism
- inferred types, optional type annotation
- variable shadowing
- scoped type variable
future work (todo/experimental):
- support for type classes
- user opt-in strictness
- builtin tabular(arrays/matrices) support
- finite iterations on tabular data + strictness opt-in => enabling better iteration space analysis

## Remaining Todo

- middle-end optimizations on functional Core IR
- STG IR: [some notes on operational semantics](http://github.com/hypersimplex/notes_stg/blob/main/notebook.pdf), [notes on design of STG runtime for this project](http://github.com/hypersimplex/nabla/blob/main/doc/stg.pdf)
- code generation
  - instructions for VM (focus on ease of debugging and instrumentation)
  - todo: native code gen for partial parts of the program (eg: convert to CFG + optimize it + code gen via something like Cranelift)
- runtime support
  - VM implementation for now
- provide a common standard library
- add support for modules
- support fully self-contained compiler and interpreter in individual context

## Sample Snippets

```
data Point {
  x :: Int64,
  y :: Int64,
}

data Circle {
  center :: Point,
  radius :: Int64,
}

classify :: Circle -> String
classify circle = case circle of
  Circle { center = Point { x = Int64 0, y = Int64 0 }, radius = Int64 (1..10) } -> String "Small and centered at (0, 0)"
  Circle { center = Point { x = cx, y = cy }, radius = r } | r > Int64 100 && cx == Int64 10 && cy == Int64 10 -> String "Large and centered at (10, 10)"
  _                                                           -> String "Other"

// built-in ADTs (such as Maybe, Bool, Unit/*currently doesn't support `()`*/, Int64, Float64) are predefined
// data Maybe T = Just T | Nothing
// data Int64 = Int64 Int64#
// data Float64 = Float64 Float64#

scaleCircle factor circle =
  let f :: Int64 = factor
  in case circle of
    Circle { center, radius } -> case radius of
      r | r > Int64 0 -> Maybe.Just (Circle { center = center, radius = r * f })
      _               -> Maybe.Nothing

// data Bool = True | False

isEven :: Int64 -> Bool
isEven n = case n of
  Int64 0 -> Bool.True
  _ -> isOdd (n - Int64 1)

isOdd :: Int64 -> Bool
isOdd n = case n of
  Int64 0 -> Bool.False
  _ -> isEven (n - Int64 1)

add x y = x + y

addTen = add (Float64 10.0)

addFloat :: Float64 -> Float64 -> Float64
addFloat x y = x + y

// explicit annotation
makeAdder :: Int64 -> Int64 -> Int64
makeAdder base =
  let adder x = add base x
  in adder
```

## References used for experimentation and learning in this project

[1] Peyton Jones, S. L. (1987). The implementation of functional programming languages. Prentice Hall International (UK) Ltd.

[2] Peyton Jones, S. L. (1992). Implementing lazy functional languages on stock hardware: The spineless tagless G-machine. Journal of Functional Programming, 2(2), 127-202.

[3] Marlow, S., & Peyton Jones, S. L. (2006). Making a fast curry: Push/enter vs. eval/apply for higher-order languages. Journal of Functional Programming, 16(4-5), 415–449.

[4] Wolfe, M. (1995). High-performance compilers for parallel computing. Addison-Wesley.

[5] Banerjee, U. (1993). Loop transformations for restructuring compilers: The foundations. Kluwer Academic Publishers.
