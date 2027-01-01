<p align="center">
  <img src="images/nabla.svg" alt="Nabla logo" width="150">
</p>

<h1 align="center">$\nabla^2$</h1>

Experimenting with lazy functional language from first principles, with inspiration from Miranda, Haskell [1,2,3], Rust. End-goal: usable as an lightweight embeddable functional language.

Planned features & non-features:
- nabla: the compiler
  - simple forward sequenced pipeline for now
  - no support for polymorphic recursion
  - support for parametric polymorphism
  - inferred types, optional type annotation
  - variable shadowing
  - scoped type variable
  - replacing the equivalent of cmm in GHC with VM bytecodes for interpreted STG for the initial MVP
- div: the managed runtime system
  - GC (todo: fine grained control by host application)
  - embeddable in applications (design for co-operation with host application)
  - possibly no-std (todo)

## Remaining Todo (in priority order)

- STG IR: [some notes on operational semantics](http://github.com/hypersimplex/notes_stg/blob/main/notebook.pdf), [notes on design of STG runtime for this project](http://github.com/hypersimplex/nabla/blob/main/doc/stg.pdf)
- lowering transformations from the Core to STG representation prior to code gen
- code generation: target high level VM opcodes (focus on ease of debugging and instrumentation)
- add essential middle-end optimizations in the Core
- optimize for efficient compilation (right now, I'm abusing `clone` quite a bit)
- support self-contained context for compilation and runtime (I'll be dogfooding the project by embedding it in games)
- various improvements to runtime GC, using ideas from well-known references such https://v8.dev/blog/concurrent-marking, https://v8.dev/blog/orinoco-parallel-scavenger
- make unboxed literals more explicit via `#` suffix (eg: `0# :: Int64#`), add sugaring for making boxed literals in the front-end (eg: make `0` equivalent to `(Int64 0#) :: Int64`)
- add debug info to map generated code back to parts of source program
- augment runtime for observability in order to provide fine grained peformance feedback on sections of program
- add support for modules
- provide a common standard library
- builtin tabular(arrays/matrices) support
- code generation: native code gen for partial portions of program (convert to CFG + optimize it + code gen via something like Cranelift)
- oxidize the code more; some references: https://google.github.io/comprehensive-rust/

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

## Future Wishes
- support for type classes, effect system (brainstorm more on these designs)
- user opt-in strictness
- finite iterations on tabular data + strictness opt-in => enabling better iteration space analysis [4,5]

## References used for experimentation and learning in this project

[1] Peyton Jones, S. L. (1987). The implementation of functional programming languages. Prentice Hall International (UK) Ltd.

[2] Peyton Jones, S. L. (1992). Implementing lazy functional languages on stock hardware: The spineless tagless G-machine. Journal of Functional Programming, 2(2), 127-202.

[3] Marlow, S., & Peyton Jones, S. L. (2006). Making a fast curry: Push/enter vs. eval/apply for higher-order languages. Journal of Functional Programming, 16(4-5), 415–449.

[4] Wolfe, M. (1995). High-performance compilers for parallel computing. Addison-Wesley.

[5] Banerjee, U. (1993). Loop transformations for restructuring compilers: The foundations. Kluwer Academic Publishers.

## Extra Notes

Let the input source program be called $f$. Then, compiling and executing on the runtime is $\text{div}(\nabla f) = \nabla^2 f$ :]
