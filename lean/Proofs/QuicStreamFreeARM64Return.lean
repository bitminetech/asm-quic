import Proofs.QuicStreamFreeARM64Grant
import Proofs.QuicStreamFreeARM64Fetch
import Proofs.QuicStreamFreeARM64Bound
import Proofs.QuicStreamAdvanceARM64Memory
import Proofs.QuicStreamFreeFence

namespace Quic.StreamFree.ARM64

open Arm64
open Quic.Baseline Quic.StreamFree.Registered
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

variable {ret value : Address}

structure Looked (a : Invocation os) (s t : State) (ret value : Address) : Prop where
  pc : t.pc = ret
  sp : t.sp = s.sp
  live : t.status = .Running
  kept : ∀ i : BitVec 5, i ≠ 0 → i ≠ 3 → i ≠ 4 → i ≠ 5 → t.regs.read i = s.regs.read i
  ambient : Quic.ConnAt.ARM64.ambient t = Quic.ConnAt.ARM64.ambient s
  mem : t.mem = s.mem.write64 (outputCell (buffers a)) value

theorem Looked.frame (e : Loaded load a) (h : Looked a s t ret value)
    (f : Framed a s) :
    Framed a t ∧ bytes t.mem = written (bytes s.mem) (outputCell (buffers a)) value :=
  store_at e f (.inr (outputCell_fit e).write) h.mem

end Quic.StreamFree.ARM64
