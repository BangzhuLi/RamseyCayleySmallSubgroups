module

public import PaperII.Assembly
public import IndependentBridge

@[expose] public section

namespace PaperII.IID

theorem independent_bits : IndependentBits :=
  from_word_box (@IndependentAudit.global_word_box_quasipoly)

end PaperII.IID
