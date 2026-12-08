import Lake
open Lake DSL

package «equiangular-snf» where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib EquiangularSNF where
  roots := #[`EquiangularSNF]
