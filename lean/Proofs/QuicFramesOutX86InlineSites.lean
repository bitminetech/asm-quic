import Proofs.QuicFramesOutX86FastCopy
import Proofs.QuicFramesOutCryptoPlan

namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.X86_64 (read_word)
variable {n : Nat}

variable {q : Quic.FramesOut.State}


theorem inlineREP (e : Loaded l a) {t : Cpu} {start : Nat} (h : Active a s 952 start)
    (exec : step moveByte s = t) : Path engine os.profile a.b [observe s moveByte] s t :=
  wrapperAt e.geometry (size os _) 952 moveByte (by decide +kernel)
    (Framed.text e h.frame).wrapper h.pc h.live (by decide +kernel) exec (.nil _)

end Quic.FramesOut.X86_64
