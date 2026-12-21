import Proofs.QuicFrameAckX86FirstSites
import Proofs.QuicFrameAckX86PairSites
import Proofs.QuicFrameAckRounds
import Proofs.QuicFrameAckX86Sent

namespace Quic.FrameAck.X86_64

open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s : Cpu}


def byteOffset : ReadKind → Nat
  | .first => 263
  | .extra => 444

def byte0 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := Value.writeView .b s.regs.rax (s.mem.readSize .b (s.regs.rdi+s.regs.r9))},rip := s.rip+4}

theorem bytePath0 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (byteOffset k + 0)) :
    Path engine os.profile a.b [observe s ⟨.mov .b (.reg .rax) (.mem {base := some .rdi, index := some .r9}), 4⟩] s (byte0 s) := by
  cases k
  · exact at_inst263 e f live pc
  · exact at_inst444 e f live pc

def byte1 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b (s.regs.rsp+s.regs.r9+32) (Value.trunc .b s.regs.rax),rip := s.rip+5}

theorem bytePath1 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (byteOffset k + 4)) :
    Path engine os.profile a.b [observe s ⟨.mov .b (.mem {base := some .rsp, index := some .r9, disp := 32}) (.reg .rax), 5⟩] s (byte1 s) := by
  cases k
  · exact at_inst267 e f live pc
  · exact at_inst448 e f live pc

def byte2 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r9 := s.regs.r9+1},flags := Flags.inc .q s.regs.r9 s.flags,rip := s.rip+3}

theorem bytePath2 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (byteOffset k + 9)) :
    Path engine os.profile a.b [observe s ⟨.un .inc .q (.reg .r9), 3⟩] s (byte2 s) := by
  cases k
  · exact at_inst272 e f live pc
  · exact at_inst453 e f live pc

def byte3 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r9 s.regs.r8 s.flags,rip := s.rip+3}

theorem bytePath3 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (byteOffset k + 12)) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .r9) (.reg .r8), 3⟩] s (byte3 s) := by
  cases k
  · exact at_inst275 e f live pc
  · exact at_inst456 e f live pc

def byte4 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+2+(-17)) else {s with rip := s.rip+2}

theorem bytePath4 (k : ReadKind) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (byteOffset k + 15)) :
    Path engine os.profile a.b [observe s ⟨.jcc .b (-17), 2⟩] s (byte4 s) := by
  cases k
  · exact at_inst278 e f live pc
  · exact at_inst459 e f live pc

end Quic.FrameAck.X86_64
