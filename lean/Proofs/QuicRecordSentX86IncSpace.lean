import Proofs.QuicRecordSentX86SelectSpace

namespace Quic.RecordSent.X86_64

open X86
open Quic.Baseline Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def incSpaceLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 219, 7, [(.read,p.selected x + 488,8)]⟩,
   ⟨p.entry + 226, 4, []⟩,
   ⟨p.entry + 230, 7, [(.write,p.selected x + 488,8)]⟩]

theorem incSpace (e : Loaded load a) (c : Control a (placed a.b (original a) a.x.accounted) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 219)
    (ptr : s.regs.rax = a.b.selected a.x) (yes : a.x.eliciting) :
    ∃ t, Runs a (incSpaceLog a.b a.x) s t ∧ Control a (placed a.b (original a) a.x.incremented) t ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 237 ∧
      t.regs.rax = a.b.selected a.x := by
  have g := e.geometry
  have field : Field a.b (a.b.selected a.x + 488) (a.x.base + 488) :=
    e.input.spaceField g (d := 488) (by decide) (by decide)
  have input := field
  have read : wordAt (bytes s.mem) (a.b.selected a.x + 488) = BitVec.ofNat 64 a.x.outstanding := by
    rw [input.read g c.view,outstandingRead e.input.valid]
  have fit : (a.b.selected a.x + 488).toNat + 8 ≤ 2^64 := input.fit g
  have p51 := c.atPC (off := 219) pc
  let u52 := op488b88e8010000 s
  have r51 := site51 e p51
  have p52 : At a u52 226 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 7 = _
    rw [p51.pc,BitVec.add_assoc]
    rfl
  let u53 := op4883c101 u52
  have r52 := site52 e p52
  have p53 : At a u53 230 := by
    refine ⟨?_,c.live,c.frame⟩
    change u52.rip + 4 = _
    rw [p52.pc,BitVec.add_assoc]
    rfl
  let u54 := op488988e8010000 u53
  have r53 := site53 e p53
  have value : s.mem.readSize .q (s.regs.rax + 488) + 1 = BitVec.ofNat 64 (a.x.outstanding + 1) := by
    rw [ptr,read_word _ _ fit,read,BitVec.ofNat_add]
    rfl
  have store : u54.mem = s.mem.writeSize .q (a.b.selected a.x + 488) (BitVec.ofNat 64 (a.x.outstanding + 1)) := by
    change s.mem.writeSize .q (s.regs.rax + 488) (s.mem.readSize .q (s.regs.rax + 488) + 1) = _
    rw [value,ptr]
  have frame := Framed.word e c.frame (.inl field.hit) store
  have mem := (congrArg bytes store).trans (store8_bytes _ _ _ (field.fit g))
  obtain ⟨view,spill⟩ := stateWrite (t := u54) e c field (e.input.valid.roomEliciting yes) mem
  have p54 : At a u54 237 := by
    refine ⟨?_,c.live,frame⟩
    change u53.rip + 7 = _
    rw [p53.pc,BitVec.add_assoc]
    rfl
  have writePtr : u53.regs.rax = a.b.selected a.x := ptr
  refine ⟨u54,?_,⟨frame,view,spill,c.live,c.ambient,c.reserved,c.sp,c.state,c.request,c.conn⟩,p54.pc,ptr⟩
  have run := ((r51.append r52).append r53)
  simp only [observe,p51.pc,p52.pc,p53.pc,Ea.addr,Ea.offset,Regs.get,show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _,Bool.false_eq_true,if_false,ptr,writePtr,List.cons_append,List.nil_append] at run
  exact run

end Quic.RecordSent.X86_64
