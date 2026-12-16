import Expected.QuicDiscardSpaceX86RecordEnv
import Proofs.QuicDiscardSpaceX86RecordResume
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)



variable {d : Children l}

def recordData (a : Invocation os) (d : Children l) :=
  recordInput (buffers a) d (arena a a.initial) (requestBytes (bytes a.initial.mem) (buffers a))

def recordTrace (a : Invocation os) (d : Children l) :=
  DropSpaceRecords.X86_64.schedule.events (recordData a d).key

structure Retired (a : Invocation os) (t : Cpu) : Prop extends Control a t where
  pc : t.rip = linkPC (buffers a) .records
  success : t.regs.rax = 0
  base : t.regs.r15 = (buffers a).state
  connPtr : t.regs.rbx = connection a
  ptr : t.regs.r12 = pn a
  state : Same (buffers a).extent (arena a t)
    (DropSpaceRecords.run (mark (arena a a.initial) (req a))
      (requestBytes (bytes a.initial.mem) (buffers a))).1

end Quic.DiscardSpace.Machine.X86_64
