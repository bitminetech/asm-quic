import Proofs.QuicOnLossTimerX86Focus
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


theorem readModifyWord (e : Loaded load a) {v : Address} (area : inside a.b.arena v 8) :
    ∀ op ∈ [(HeapFree.Registered.Access.read,v,8),(.write,v,8)], Allowed os.profile a.b op := by
  intro op h
  rcases List.mem_cons.mp h with rfl|tail
  · exact .inr (.inl area)
  · cases List.mem_singleton.mp tail
    exact .inl area

def setFlagLog (p : Buffers) (q : Space) : List Event :=
  [⟨p.entry + 420, 4, [(.read, spaceBase p.connection q,8),(.write, spaceBase p.connection q,8)]⟩]

theorem setFlagScope (e : Loaded load a) (q : Space) :
    Scoped os.profile a.b (setFlagLog a.b q) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 527 := size os a.b
  refine Scoped.cons (g.observed (d := 420) (w := 4) (by rw [len];decide) (by decide) (readModifyWord e (g.flag q))) ?_
  exact Scoped.empty

theorem setFlag (e : Loaded load a) (h : Pending a q 420 (original a) s) (ptr : s.regs.rax = spaceBase a.b.connection q) :
    ∃ t, Runs a (setFlagLog a.b q) s t ∧ Pending a q 424 (posted a.b (original a) q) t := by
  have c := h.current
  have g := e.geometry
  have area := g.flag q
  have w := c.view.flag g q
  have bank : Saved a (bytes s.mem) := c.bank
  let value := flagWord a.b (original a) q ||| 8
  have writtenBank := bank.stateStore e area value
  have writtenView := c.view.written_both (spaceBase a.b.connection q) value
  have p := c.here

  have r106 := site106 e p
  let t := op48830808 s
  have next : s.mem.readSize .q s.regs.rax ||| 8 = value := by
    rw [ptr,read_word _ _ w.fit,w.value]
  have store : t.mem = s.mem.writeSize .q (spaceBase a.b.connection q) value := by
    change s.mem.writeSize .q s.regs.rax (s.mem.readSize .q s.regs.rax ||| 8) = _
    rw [next,ptr]
  have path := r106
  simp only [observe,p.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,ptr,Bool.false_eq_true,if_false,
    show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at path

  obtain ⟨fr,eq⟩ := store_at e p.frame (.inl area) store
  rw [←eq] at writtenBank writtenView
  have pc : At a t 424 := by
    refine ⟨?_,p.live,fr⟩
    change s.rip + 4 = _
    rw [p.pc,BitVec.add_assoc];rfl
  refine ⟨t,path,⟨⟨pc,c.sp,writtenBank,c.ambient⟩,writtenView,c.state,c.conn⟩,h.index,?_⟩

  rw [eq,wordPreserved _ _ _ _ (g.keep_stack area (slotCell e).read)]
  exact h.saved

end Quic.OnLossTimer.X86_64
