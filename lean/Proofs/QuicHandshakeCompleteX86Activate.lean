import Proofs.QuicHandshakeCompleteX86Select

namespace Quic.HandshakeComplete.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.HandshakeComplete.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

open Quic.HeapFree.X86_64 (ambient)

variable {os : OS} {a : Invocation os} {l : Load os.profile} {d : Children l} {s t : Cpu}

abbrev activateTrace (a : Invocation os) := selectTrace a
theorem activate_run (e : Loaded l a) (h : Tested a s) :
    ∃ t, Steps (buffers a).entry (activateTrace a) s t ∧
      Routing a t := select_run e h

end Quic.HandshakeComplete.Machine.X86_64
