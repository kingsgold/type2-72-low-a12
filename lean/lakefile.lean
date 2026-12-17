import Lake
open Lake DSL

package "Code72" where
  version := v!"0.1.0"

@[default_target]
lean_lib «Code72» where
  -- add library configuration options here
