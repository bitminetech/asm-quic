import Proofs.QuicOnLossTimerX86Post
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

def focusLog (p : Buffers) : List Event :=
  [⟨p.entry + 416, 4, [(.write, frameBase p,8)]⟩]

theorem focusScope (e : Loaded load a) :
    Scoped os.profile a.b (focusLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 527 := size os a.b
  refine Scoped.cons (g.observed (d := 416) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, frameBase a.b,8) from .inr (slotCell e).write))) ?_
  exact Scoped.empty

theorem focus (e : Loaded load a) (c : Ready a s 416)
    (ptr : s.regs.rax = spaceBase a.b.connection q)
    (idx : s.regs.r13 = q.id) :
    ∃ t, Runs a (focusLog a.b) s t ∧ Pending a q 420 (original a) t ∧ t.regs.rax = spaceBase a.b.connection q := by
  have p := c.here
  have value := ptr
  let z := op48890424 s
  have path := site105 e p
  have loc : s.regs.rsp + 0 = frameBase a.b := by rw [c.sp];exact BitVec.add_zero _
  have st : z.mem = s.mem.writeSize .q (frameBase a.b) (spaceBase a.b.connection q) := by
    change s.mem.writeSize .q (s.regs.rsp+0) s.regs.rax = _
    rw [loc,value]
  have cell := slotCell e
  obtain ⟨fr,bytes0⟩ := store_at e p.frame (.inr cell.write) st
  have bank : Saved a (bytes s.mem) := c.bank
  have localSlot : Local a (frameBase a.b) := by unfold Local;omega
  have pc : At a z 420 := by
    refine ⟨?_,p.live,fr⟩
    change s.rip + 4 = _
    rw [p.pc,BitVec.add_assoc];rfl
  simp only [observe,p.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,Bool.false_eq_true,if_false,
    show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _,c.sp] at path
  refine ⟨z,path,⟨⟨⟨pc,c.sp,?_,c.ambient⟩,?_,c.state,c.conn⟩,idx,?_⟩,value⟩
  · rw [bytes0];exact bank.store e localSlot _
  · rw [bytes0];exact c.view.stack e.geometry cell.read _
  · rw [bytes0,wordWritten]


end Quic.OnLossTimer.X86_64
