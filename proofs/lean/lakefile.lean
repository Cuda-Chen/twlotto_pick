import Lake
open Lake DSL

package «twlottopick» where
  -- Pure Lean 4 formal proof package with zero external dependencies.

@[default_target]
lean_lib «TwLottoPick» where
  roots := #[`TwLottoPick]
