import Proofs.QuicRecordSentX86IncSpace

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

def timeSpaceLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 237, 7, [(.read,p.state + 208,8)]⟩,
   ⟨p.entry + 244, 4, [(.write,p.selected x + 64,8)]⟩]

theorem timeSpace (e : Loaded load a) (c : Control a (placed a.b (original a) a.x.incremented) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 237)
    (ptr : s.regs.rax = a.b.selected a.x) :
    ∃ t, Runs a (timeSpaceLog a.b a.x) s t ∧ Control a (placed a.b (original a) a.x.sent) t ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 248 ∧
      t.regs.rax = a.b.selected a.x := by
  have g := e.geometry
  have field : Field a.b (a.b.selected a.x + 64) (a.x.base + 64) :=
    e.input.spaceField g (d := 64) (by decide) (by decide)
  have input := e.input.clockField g
  have read : wordAt (bytes s.mem) (a.b.state + 208) = BitVec.ofNat 64 a.x.now := by
    rw [input.read g c.view,nowRead e.input.valid]
  have fit : (a.b.state + 208).toNat + 8 ≤ 2^64 := input.fit g
  have p54 := c.atPC (off := 237) pc
  let u55 := op488b8bd0000000 s
  have r54 := site54 e p54
  have p55 : At a u55 244 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 7 = _
    rw [p54.pc,BitVec.add_assoc]
    rfl
  let u56 := op48894840 u55
  have r55 := site55 e p55
  have value : s.mem.readSize .q (s.regs.rbx + 208) = BitVec.ofNat 64 (a.x.now) := by
    rw [c.state,read_word _ _ fit,read]
  have store : u56.mem = s.mem.writeSize .q (a.b.selected a.x + 64) (BitVec.ofNat 64 (a.x.now)) := by
    change s.mem.writeSize .q (s.regs.rax + 64) (s.mem.readSize .q (s.regs.rbx + 208)) = _
    rw [value,ptr]
  have frame := Framed.word e c.frame (.inl field.hit) store
  have mem := (congrArg bytes store).trans (store8_bytes _ _ _ (field.fit g))
  obtain ⟨view,spill⟩ := stateWrite (t := u56) e c field (StreamDropRx.readLE_bound _ _ 8) mem
  have p56 : At a u56 248 := by
    refine ⟨?_,c.live,frame⟩
    change u55.rip + 4 = _
    rw [p55.pc,BitVec.add_assoc]
    rfl
  have writePtr : u55.regs.rax = a.b.selected a.x := ptr
  refine ⟨u56,?_,⟨frame,view,spill,c.live,c.ambient,c.reserved,c.sp,c.state,c.request,c.conn⟩,p56.pc,ptr⟩
  have run := (r54.append r55)
  simp only [observe,p54.pc,p55.pc,Ea.addr,Ea.offset,Regs.get,show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _,Bool.false_eq_true,if_false,c.state,writePtr,List.cons_append,List.nil_append] at run
  exact run

end Quic.RecordSent.X86_64
