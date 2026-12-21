import Proofs.QuicPacketBuildX86LoopSites

namespace Quic.PacketBuild.X86_64
open X86
open Quic.Baseline Quic.PacketBuild.Registered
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

variable {q : Transfer}


inductive MoveSite where
  | long | token | short | size

def MoveSite.off : MoveSite → Nat
  | .long => 173
  | .token => 353
  | .short => 418
  | .size => 314

theorem inlineREP (e : Loaded l a) {t : Cpu} {start : Address} (j : MoveSite)
    (h : Active a s j.off start) (exec : step moveByte s = t) :
    Path engine os.profile a.b [observe s moveByte] s t :=
  wrapperAt e.geometry (size os _) _ moveByte (show j.off ∈ x86Sites from by cases j <;> decide +kernel)
    (Framed.text e h.frame).wrapper h.pc h.live (by cases j <;> decide +kernel) exec (.nil _)

end Quic.PacketBuild.X86_64
