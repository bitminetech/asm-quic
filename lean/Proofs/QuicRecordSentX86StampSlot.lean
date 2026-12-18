import Proofs.QuicRecordSentX86NumberSlot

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
set_option maxHeartbeats 320000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def stampSlotLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 79, 7, [(.read,p.state + 208,8)]⟩,
   ⟨p.entry + 86, 4, [(.write,p.slot x + 8,8)]⟩]

theorem stampSlot (e : Loaded load a) (c : Control a (placed a.b (original a) a.x.numbered) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 79)
    (ptr : s.regs.rax = a.b.slot a.x) :
    ∃ t, Runs a (stampSlotLog a.b a.x) s t ∧ Control a (placed a.b (original a) a.x.stamped) t ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 90 ∧
      t.regs.rax = a.b.slot a.x := by
  have g := e.geometry
  have field := e.input.slotField g (d := 8) (by decide) (by decide)
  have input := e.input.clockField g
  have read : wordAt (bytes s.mem) (a.b.state + 208) = BitVec.ofNat 64 a.x.now := by
    rw [input.read g c.view, clockNumbered e.input.valid]
  have fit : (a.b.state + 208).toNat + 8 ≤ 2^64 := input.fit g
  have p20 := c.atPC (off := 79) pc
  let u21 := op488b8bd0000000 s
  have r20 := site20 e p20
  have p21 : At a u21 86 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 7 = _
    rw [p20.pc,BitVec.add_assoc]
    rfl
  let u22 := op48894808 u21
  have r21 := site21 e p21
  have value : s.mem.readSize .q (s.regs.rbx + 208) = BitVec.ofNat 64 (a.x.now) := by
    rw [c.state,read_word _ _ fit,read]
  have store : u22.mem = s.mem.writeSize .q (a.b.slot a.x + 8) (BitVec.ofNat 64 (a.x.now)) := by
    change s.mem.writeSize .q (s.regs.rax + 8) (s.mem.readSize .q (s.regs.rbx + 208)) = _
    rw [value,ptr]
  have frame := Framed.word e c.frame (.inl field.hit) store
  have mem := (congrArg bytes store).trans (store8_bytes _ _ _ (field.fit g))
  obtain ⟨view,spill⟩ := stateWrite (t := u22) e c field (StreamDropRx.readLE_bound _ _ 8) mem
  have p22 : At a u22 90 := by
    refine ⟨?_,c.live,frame⟩
    change u21.rip + 4 = _
    rw [p21.pc,BitVec.add_assoc]
    rfl
  have writePtr : u21.regs.rax = a.b.slot a.x := ptr
  refine ⟨u22,?_,⟨frame,view,spill,c.live,c.ambient,c.reserved,c.sp,c.state,c.request,c.conn⟩,p22.pc,ptr⟩
  have run := (r20.append r21)
  simp only [observe,p20.pc,p21.pc,Ea.addr,Ea.offset,Regs.get,show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _,Bool.false_eq_true,if_false,c.state,writePtr,List.cons_append,List.nil_append] at run
  exact run

end Quic.RecordSent.X86_64
