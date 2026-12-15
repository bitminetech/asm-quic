import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceX86Retire
import Expected.QuicStreamAdvanceX86Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveX86Baseline


namespace Quic.StreamAdvance.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAdvance.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)
set_option maxRecDepth 32000
set_option maxHeartbeats 4400000
set_option linter.unusedSimpArgs false


variable {os : OS} {a : Invocation os} {l d : Load os.profile} {s : Cpu}

open Quic.HeapAlloc (Heap Write readLE)
open Quic.RangesAdd (Interval readWord)
open Quic.HeapFree.Registered (Access)
open Quic.HeapFree.X86_64 (ambient preserved)
variable {p : Buffers} {t : Cpu} {m : Bytes} {i : Nat}

theorem sign_flag (s : Cpu) (x : Address) :
    (Quic.HeapFree.X86_64.cmp s .q x 0).flags.sf = x.getLsbD 63 := by
  simp [Quic.HeapFree.X86_64.cmp,Flags.sub,Flags.fromResult,Flags.subResult,
    Value.msb,Value.trunc,Size.mask,Size.bits,show x &&& 18446744073709551615#64 = x from BitVec.and_allOnes]
  rfl

end Quic.StreamAdvance.X86_64
