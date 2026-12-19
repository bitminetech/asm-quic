import Expected.QuicTPReadExecution
import Expected.QuicCopyBaseline

namespace Quic.TPRead.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.Copy.Registered (imageSize)

abbrev CopyTrace := List Quic.Copy.Registered.Access

def copies {S : Type} (call : S → S → Prop)
    (check : S → S → CopyTrace → Prop) : Children S where
  Log := CopyTrace
  run k s t := match k with
    | .copy => call s t
    | _ => False
  witness k s t log := match k with
    | .copy => check s t log
    | _ => False

def copyText (p : Profile) (b : Buffers) : Region :=
  ⟨b.child .copy,imageSize p + if p = .linuxRV then 2 else 0⟩

structure CopyCode (p : Profile) (b : Buffers) (resume : Address) : Prop where
  valid : (copyText p b).Valid
  separate : (b.stack p).Disjoint (copyText p b)
  outside : ¬ (copyText p b).Contains resume

end Quic.TPRead.Registered
