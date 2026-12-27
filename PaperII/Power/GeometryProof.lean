module

public import PaperII.Power.GeoAssembly
public import IndependentBridge

@[expose] public section

/-! Unconditional geometry for the exact R02 B03 interface. -/
namespace PaperII.Power
universe v

theorem geometric_input : GeometricInput.{v} :=
  Geo.geometric_of_box (fun {_} _ _ => IndependentAudit.global_word_box_quasipoly)

end PaperII.Power
