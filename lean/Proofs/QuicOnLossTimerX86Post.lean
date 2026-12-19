import Proofs.QuicOnLossTimerX86KeyPick
import Proofs.QuicOnLossTimerPost
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}

variable {m : Bytes} {v w : Address}

theorem Saved.stateStore (h : Saved a m) (e : Loaded load a) (area : inside a.b.arena v 8)
    (value : Address) : Saved a (written m v value) := by
  apply Spill.keep h
  intro i hi
  exact wordPreserved _ _ _ _ (e.geometry.keep_stack area (save_cell e i hi).read)

structure Updated (a : Invocation os) (s : Cpu) (pc : Nat) (m : Bytes) : Prop
    extends Base a s pc where
  view : View a.b (bytes s.mem) m
  state : s.regs.r15 = a.b.state
  conn : s.regs.rbx = a.b.connection

structure Pending (a : Invocation os) (q : Space) (pc : Nat) (m : Bytes) (s : Cpu) : Prop where
  current : Updated a s pc m
  index : s.regs.r13 = q.id
  saved : wordAt (bytes s.mem) (frameBase a.b) = spaceBase a.b.connection q

end Quic.OnLossTimer.X86_64
