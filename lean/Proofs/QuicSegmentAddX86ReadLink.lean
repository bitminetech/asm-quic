import Proofs.QuicSegmentAddX86Local
import Proofs.QuicSegmentAddChain


namespace Quic.SegmentAdd.X86_64

open X86
open Quic.Baseline Quic.SegmentAdd.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {m : Bytes} {pos anchor node : Nat} {ns : List Nat}

def linkLog (b : Buffers) (anchor : Nat) : List Event :=
  [⟨b.entry + 57,4,[(.read,b.state + BitVec.ofNat 64 (anchor),8)]⟩,
   ⟨b.entry + 61,5,[(.write,frameBase b + 16,8)]⟩]

theorem linkScope (e : Loaded load a) (cur : Cursor a.x m pos anchor ns) :
    Scoped os.profile a.b (linkLog a.b anchor) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 276 := size os a.b
  have h := linkCell g e.input.extent cur
  refine Scoped.cons (g.observed (d := 57) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.state + BitVec.ofNat 64 (anchor),8) from .inr (.inr (.inl h))))) ?_
  have cell := localCell e (d := 16) (by decide) (by decide)
  refine Scoped.cons (g.observed (d := 61) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,frameBase a.b + 16,8) from .inr (.inr cell.write)))) ?_
  exact Scoped.empty

theorem readLink (e : Loaded load a) (cur : Cursor a.x m pos anchor ns)
    (c : Iteration a s 57 m pos anchor) :
    ∃ t, Runs a (linkLog a.b anchor) s t ∧
      Linked a t m pos anchor (StreamDropRx.first ns) 66 := by
  have h := c.active
  have w := linkWord e.geometry e.input.extent cur c.arena
  have p := h.atPC
  let u19 := op488b4d00 s
  have r18 := site18 e p
  have p19 : At a u19 61 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have val : u19.regs.rcx = BitVec.ofNat 64 (StreamDropRx.first ns) := by
    change s.mem.readSize .q (s.regs.rbp+0#64) = _
    rw [BitVec.add_zero,c.link]
    exact (read_word _ _ w.fit).trans w.value
  let u20 := op48894c2410 u19
  have r19 := site19 e p19
  have sp : u19.regs.rsp = frameBase a.b := h.stack
  obtain ⟨frame,bank,same,saved⟩ := localWrite (s := u19) (t := u20) (d := 16)
    (word := BitVec.ofNat 64 (StreamDropRx.first ns)) e (by decide) (by decide)
    p19.frame h.bank c.arena (by rw [← val,← sp];rfl)
  have p20 : At a u20 66 := by
    refine ⟨?_,p19.live,frame⟩
    change u19.rip + 5 = _
    rw [p19.pc,BitVec.add_assoc];rfl
  have run := r18.append r19
  simp only [observe,p.pc,p19.pc,List.cons_append,List.nil_append,Ea.addr,Ea.offset,Regs.get,
    Size.bytes,c.link,sp,show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _,Bool.false_eq_true,if_false] at run
  exact ⟨u20,run,⟨⟨p20,h.stack,bank,h.ambient,h.out⟩,c.state,c.limit,c.position,c.source,c.link,same⟩,val,saved⟩

end Quic.SegmentAdd.X86_64
