import Proofs.QuicTPWriteReload
import Proofs.QuicTPWriteX86CopyRun

namespace Quic.TPWrite.X86_64

open X86
open Quic.Baseline Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}
    {k : Fin 6} {key v : EthLib.Networking.Quic.Varint}

variable {off : Nat}

def resumeOffset (k : Fin 6) : Nat := ([82, 164, 246, 328, 410, 492] : List Nat)[k.val]

theorem resumeCopy (k : Fin 6) : resumeOffset k + 24 = moveBase (integerIndex k) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem resumeAt0 (e : Loaded l a) (h : At a s (resumeOffset k + 0)) :
   Runs a [observe s ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩] s (op85c0 s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site20 e h
  · exact site40 e h
  · exact site60 e h
  · exact site80 e h
  · exact site100 e h
  · exact site120 e h

theorem resumeAt2 (e : Loaded l a) (h : At a s (resumeOffset k + 2)) :
   Runs a [observe s ⟨.jcc .e 2, 2⟩] s (op7402 s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site21 e h
  · exact site41 e h
  · exact site61 e h
  · exact site81 e h
  · exact site101 e h
  · exact site121 e h

theorem resumeAt6 (e : Loaded l a) (h : At a s (resumeOffset k + 6)) :
   Runs a [observe s ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 56}), 5⟩] s (op488b7c2438 s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site23 e h
  · exact site43 e h
  · exact site63 e h
  · exact site83 e h
  · exact site103 e h
  · exact site123 e h

theorem resumeAt11 (e : Loaded l a) (h : At a s (resumeOffset k + 11)) :
   Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 72}, 5⟩] s (op488d742448 s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site24 e h
  · exact site44 e h
  · exact site64 e h
  · exact site84 e h
  · exact site104 e h
  · exact site124 e h

theorem resumeAt16 (e : Loaded l a) (h : At a s (resumeOffset k + 16)) :
   Runs a [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 64}), 5⟩] s (op488b542440 s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site25 e h
  · exact site45 e h
  · exact site65 e h
  · exact site85 e h
  · exact site105 e h
  · exact site125 e h

theorem resumeAt21 (e : Loaded l a) (h : At a s (resumeOffset k + 21)) :
   Runs a [observe s ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩] s (op4889d1 s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site26 e h
  · exact site46 e h
  · exact site66 e h
  · exact site86 e h
  · exact site106 e h
  · exact site126 e h

end Quic.TPWrite.X86_64
