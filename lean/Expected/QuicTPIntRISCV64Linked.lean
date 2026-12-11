import Expected.QuicTPIntRISCV64Call
import Expected.QuicTPIntRISCV64LinkedFetch

noncomputable section
namespace Quic.TPInt.RISCV64

open Linked (Profile sites Edge)

def LinuxLinkedExpected : Prop :=
  let image := Linked.sites Profile.linuxRV
  LinkedFetchExpected ∧ CallAtExpected image.entry ∧
  (∀ i : Fin 4, let edge := image.nested[i.val]'(by exact i.isLt)
    callPC image.entry i = edge.site ∧ callTarget image.entry i = edge.dest ∧
    callResume image.entry i = edge.resume)

end Quic.TPInt.RISCV64
