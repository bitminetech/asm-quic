import Proofs.QuicStreamFreeX86Grant
import Proofs.QuicStreamFreeX86Fetch
import Proofs.QuicStreamFreeX86Bound
import Proofs.QuicStreamAdvanceX86Memory
import Proofs.QuicStreamFreeFence

namespace Quic.StreamFree.X86_64

open X86
open Quic.Baseline Quic.StreamFree.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {ret value : Address}

structure Looked (a : Invocation os) (s t : Cpu) (ret value : Address) : Prop where
  pc : t.rip = ret
  sp : t.regs.rsp = s.regs.rsp + 8
  live : t.ms = none
  kept : Quic.ConnAt.X86_64.nonvolatile t = Quic.ConnAt.X86_64.nonvolatile s
  ambient : Quic.ConnAt.X86_64.ambient t = Quic.ConnAt.X86_64.ambient s
  mem : t.mem = s.mem.writeSize .q (outputCell (buffers a)) value

theorem Looked.same (h : Looked a s t ret value) :
    Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient s := by
  have eq := h.ambient
  simp only [Quic.ConnAt.X86_64.ambient,Prod.mk.injEq] at eq
  simp only [Quic.HeapFree.X86_64.ambient,Prod.mk.injEq]
  exact ⟨eq.2.2.2.2.2,eq.1,eq.2.1,eq.2.2.1,eq.2.2.2.1,eq.2.2.2.2.1⟩

theorem Looked.frame (e : Loaded load a) (h : Looked a s t ret value)
    (f : Framed a s) :
    Framed a t ∧ bytes t.mem = written (bytes s.mem) (outputCell (buffers a)) value :=
  store_at e f (.inr (outputCell_fit e).write) h.mem

end Quic.StreamFree.X86_64
