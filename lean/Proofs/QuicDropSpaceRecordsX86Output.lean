import Proofs.QuicRingTidyX86
import Proofs.QuicDropSpaceRecordsX86Tidy
import Expected.QuicDropSpaceRecordsX86Baseline
import Proofs.QuicDropSpaceRecordsScan

namespace Quic.DropSpaceRecords.X86_64
open X86
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 460000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

open Registered (Input Buffers Loan Valid Loaded Mirrors Fits view offset conn Public)
open Quic.RecordAt.X86_64 (OS ambient nonvolatile)
open Registered (w wn fits separate position)
variable {os : OS} {c : Call os} {s t : Cpu} {m : Mem} {d : Bytes} {k : Public} {i : Nat}

open Quic.RingTidy.X86_64 (referenceMemory referenceHead referenceCount slotLive)
open Registered (tidyFrom)

theorem Last.output (h : Last c s) :
    Context c (tidy (complete c.a.data c.a.q c.a.r) c.a.q c.a.r) 6 (referenceMemory s) := by
  obtain ⟨cap,hd,num⟩ := h.dimensions
  obtain ⟨hb,nb⟩ := c.valid.nextBounds h.positive (slotLive s)
  have room := c.valid.room
  have ptr (j : Nat) : connection c.key + w j = offset c.a.b.state (c.a.q.connection+j) :=
    Registered.add _ _ _
  have p1 : connection c.key+2200+8 = offset c.a.b.state (c.a.q.connection+2208) := by
    rw [BitVec.add_assoc];exact ptr 2208
  have p2 : connection c.key+2200+16 = offset c.a.b.state (c.a.q.connection+2216) := by
    rw [BitVec.add_assoc];exact ptr 2216
  rw [tidyFrom _ h.surviving h.positive,referenceMemory,referenceHead,referenceCount,cap,hd,num,
    h.metaPtr,p1,p2]
  exact (h.ctx.mem.store (i := c.a.q.connection+2208) (by omega) hb).store
    (i := c.a.q.connection+2216) (by omega) nb


end Quic.DropSpaceRecords.X86_64
