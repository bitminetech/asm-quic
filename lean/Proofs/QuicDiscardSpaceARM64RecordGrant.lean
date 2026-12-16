import Expected.QuicDiscardSpaceARM64RecordEnv
import Proofs.QuicDiscardSpaceARM64RecordResume
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}



variable {d : Children l}

def recordData (a : Invocation os) (d : Children l) :=
  recordInput (buffers a) d (arena a a.initial) (requestBytes (bytes a.initial.mem) (buffers a))

def recordTrace (a : Invocation os) (d : Children l) :=
  DropSpaceRecords.ARM64.schedule.events (recordData a d).key

structure Retired (a : Invocation os) (t : State) : Prop extends Control a t where
  pc : t.pc = linkPC (buffers a) .records
  success : reg t 0 = 0
  base : reg t 27 = (buffers a).state
  connPtr : reg t 19 = connection a
  ptr : reg t 21 = pn a
  state : Same (buffers a).extent (arena a t)
    (DropSpaceRecords.run (mark (arena a a.initial) (req a))
      (requestBytes (bytes a.initial.mem) (buffers a))).1

end Quic.DiscardSpace.Machine.ARM64
