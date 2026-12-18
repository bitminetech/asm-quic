import Proofs.QuicRecordSentARM64IncSpace

namespace Quic.RecordSent.ARM64

open Arm64
open Quic.Baseline Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def timeSpaceLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 212, 4, [(.read,p.state + 208,8)]⟩,
   ⟨p.entry + 216, 4, [(.write,p.selected x + 64,8)]⟩]

theorem timeSpace (e : Loaded load a) (c : Control a (placed a.b (original a) a.x.incremented) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 212)
    (ptr : reg s 10 = a.b.selected a.x) :
    ∃ t, Runs a (timeSpaceLog a.b a.x) s t ∧ Control a (placed a.b (original a) a.x.sent) t ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 220 ∧
      reg t 10 = a.b.selected a.x := by
  have g := e.geometry
  have field : Field a.b (a.b.selected a.x + 64) (a.x.base + 64) :=
    e.input.spaceField g (d := 64) (by decide) (by decide)
  have input := e.input.clockField g
  have read : wordAt (bytes s.mem) (a.b.state + 208) = BitVec.ofNat 64 a.x.now := by
    rw [input.read g c.view,nowRead e.input.valid]
  have fit : (a.b.state + 208).toNat + 8 ≤ 2^64 := input.fit g
  have allow : s.mem.canRead (reg s 19 + 208) 8 = true := by
    rw [c.state]
    exact Framed.read e c.frame _ _ (.inr (.inl input.hit))
  have permit : s.mem.canWrite (reg s 10 + 64) 8 = true := by
    rw [ptr]
    exact Framed.write e c.frame _ _ (.inl field.hit)
  have p53 := c.atPC (off := 212) pc
  let u54 := opf9406a69 s
  have r53 := site53 e p53 allow
  have p54 : At a u54 216 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p53.pc,BitVec.add_assoc]
    rfl
  let u55 := opf9002149 u54
  have r54 := site54 e p54 permit
  have value : s.mem.read64 (reg s 19 + 208) = BitVec.ofNat 64 (a.x.now) := by
    rw [c.state,read_word _ _ fit,read]
  have store : u55.mem = s.mem.write64 (a.b.selected a.x + 64) (BitVec.ofNat 64 (a.x.now)) := by
    change s.mem.write64 (reg s 10 + 64) (s.mem.read64 (reg s 19 + 208)) = _
    rw [value,ptr]
  have frame := Framed.word e c.frame (.inl field.hit) store
  have mem := (congrArg bytes store).trans (store8_bytes _ _ _ (field.fit g))
  obtain ⟨view,spill⟩ := stateWrite (t := u55) e c field (StreamDropRx.readLE_bound _ _ 8) mem
  have p55 : At a u55 220 := by
    refine ⟨?_,c.live,frame⟩
    change u54.pc + 4 = _
    rw [p54.pc,BitVec.add_assoc]
    rfl
  have writePtr : reg u54 10 = a.b.selected a.x := ptr
  refine ⟨u55,?_,⟨frame,view,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.request,c.conn⟩,p55.pc,ptr⟩
  have run := (r53.append r54)
  simp only [observe,c.state,writePtr,List.cons_append,List.nil_append] at run
  exact run

end Quic.RecordSent.ARM64
