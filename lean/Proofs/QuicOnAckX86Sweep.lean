import Proofs.QuicOnAckX86BeforeHistory
import Proofs.QuicOnAckX86HistoryProbeLoop
import Proofs.QuicOnAckX86HistorySites
import Proofs.QuicOnAckRows

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid)

variable {s : Cpu}


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

def localSlots (a : Invocation os) (q : Request) (k : SpaceID) (m : Bytes) (z : Evidence) :=
  match z.stamp with
  | none => stageSlots a q k m z.flags
  | some w => (32,w)::stageSlots a q k m z.flags

structure Sweep (a : Invocation os) (q : Request) (k : SpaceID) (m u : Bytes)
    (z : Evidence) (s : Cpu) (i : Nat) : Prop where
  active : Active a q s i
  bank : Installed os.profile a.b u (bytes s.mem) (localSlots a q k m z)

variable {u : Bytes} {z : Evidence} {i : Nat} {v n : Address}

theorem Staged.sweep {f : Address} (h : Staged a q k m u f s i) :
    Sweep a q k m u ⟨f,none⟩ s i :=
  ⟨h.active,h.bank⟩

structure Walking (a : Invocation os) (q : Request) (k : SpaceID) (m u : Bytes)
    (z : Evidence) (v n : Address) (s : Cpu) (i : Nat) : Prop where
  sweep : Sweep a q k m u z s i
  ptr : s.regs.rax = v
  left : s.regs.rdi = n

end Quic.OnAck.X86_64
