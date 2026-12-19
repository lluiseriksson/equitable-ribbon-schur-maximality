import Lake
open Lake DSL

package «equitable-ribbons» where
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target]
lean_lib EquitableRibbons where
  roots := #[`EquitableRibbons]