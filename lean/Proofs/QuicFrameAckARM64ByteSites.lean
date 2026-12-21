import Proofs.QuicFrameAckARM64FirstSites
import Proofs.QuicFrameAckARM64PairSites
import Proofs.QuicFrameAckRounds
import Proofs.QuicFrameAckARM64Sent

namespace Quic.FrameAck.ARM64

open Arm64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s : Arm64.State}


def byteIndex : ReadKind → Nat
  | .first => 56
  | .extra => 93

def byteOffset (k : ReadKind) := 4 * byteIndex k

def byte0 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 6 ((s.mem.read8 (reg s 0+reg s 5)).setWidth 64),pc := s.pc+4}

theorem bytePath0 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (byteOffset k + 0))
    (access : s.mem.canRead (reg s 0+reg s 5) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry (byteIndex k + 0) s] s (byte0 s) := by
  cases k
  · exact at_inst224 e f live pc access
  · exact at_inst372 e f live pc access

def byte1 (s : Arm64.State) : Arm64.State :=
  {s with mem := s.mem.write8 (reg s 4+reg s 5) ((reg s 6).setWidth 8),pc := s.pc+4}

theorem bytePath1 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (byteOffset k + 4))
    (access : s.mem.canWrite (reg s 4+reg s 5) 1 = true) :
    Path engine os.profile a.b [observe a.b.entry (byteIndex k + 1) s] s (byte1 s) := by
  cases k
  · exact at_inst228 e f live pc access
  · exact at_inst376 e f live pc access

def byte2 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 5 (reg s 5+1),pc := s.pc+4}

theorem bytePath2 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (byteOffset k + 8)) :
    Path engine os.profile a.b [observe a.b.entry (byteIndex k + 2) s] s (byte2 s) := by
  cases k
  · exact at_inst232 e f live pc
  · exact at_inst380 e f live pc

def byte3 (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 5) (~~~reg s 3) true).2,pc := s.pc+4}

theorem bytePath3 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (byteOffset k + 12)) :
    Path engine os.profile a.b [observe a.b.entry (byteIndex k + 3) s] s (byte3 s) := by
  cases k
  · exact at_inst236 e f live pc
  · exact at_inst384 e f live pc

def byte4 (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .CC s.pstate then {s with pc := s.pc+(-16)} else {s with pc := s.pc+4}

theorem bytePath4 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (byteOffset k + 16)) :
    Path engine os.profile a.b [observe a.b.entry (byteIndex k + 4) s] s (byte4 s) := by
  cases k
  · exact at_inst240 e f live pc
  · exact at_inst388 e f live pc

end Quic.FrameAck.ARM64
