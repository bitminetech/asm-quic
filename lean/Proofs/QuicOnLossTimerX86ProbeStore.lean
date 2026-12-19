import Proofs.QuicOnLossTimerX86ProbeBump
import Proofs.QuicOnLossTimerX86ProbeLookup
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

variable {f : Space → Address}

structure Gate (a : Invocation os) (f : Space → Address) (q : Space) (best : Option Space)
    (pc : Nat) (s : Cpu) : Prop where
  ready : Ready a s pc
  lead : ProbeLeader f s q.id best
  saved : wordAt (bytes s.mem) (frameBase a.b) = spaceBase a.b.connection q

  pointer : s.regs.rax = spaceBase a.b.connection q

def probeStoreLog (p : Buffers) : List Event :=
  [⟨p.entry + 200, 4, [(.write, frameBase p,8)]⟩]

theorem probeStoreScope (e : Loaded load a) :
    Scoped os.profile a.b (probeStoreLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 527 := size os a.b
  refine Scoped.cons (g.observed (d := 200) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, frameBase a.b,8) from .inr (slotCell e).write))) ?_
  exact Scoped.empty

theorem probeStore {u : Cpu} (e : Loaded load a) (hit : Found a q.id 200 u s)
    (h : ProbeLeader f s q.id best) :
    ∃ z, Runs a (probeStoreLog a.b) s z ∧ Gate a f q best 204 z := by
  have c := hit.ready
  have p := c.here
  have value := hit.base
  let z := op48890424 s
  have path := site52 e p
  have loc : s.regs.rsp + 0 = frameBase a.b := by rw [c.sp];exact BitVec.add_zero _
  have st : z.mem = s.mem.writeSize .q (frameBase a.b) (spaceBase a.b.connection q) := by
    change s.mem.writeSize .q (s.regs.rsp+0) s.regs.rax = _
    rw [loc,value]
  have cell := slotCell e
  obtain ⟨fr,bytes0⟩ := store_at e p.frame (.inr cell.write) st
  have bank : Saved a (bytes s.mem) := c.bank
  have localSlot : Local a (frameBase a.b) := by unfold Local;omega
  have pc : At a z 204 := by
    refine ⟨?_,p.live,fr⟩
    change s.rip + 4 = _
    rw [p.pc,BitVec.add_assoc];rfl
  simp only [observe,p.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,Bool.false_eq_true,if_false,
    show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _,c.sp] at path
  refine ⟨z,path,⟨⟨⟨pc,c.sp,?_,c.ambient⟩,?_,c.state,c.conn⟩,⟨h.index,h.minimum,h.chosen⟩,?_,value⟩⟩
  · rw [bytes0];exact bank.store e localSlot _
  · rw [bytes0];exact c.view.stack e.geometry cell.read _
  · rw [bytes0,wordWritten]

end Quic.OnLossTimer.X86_64
