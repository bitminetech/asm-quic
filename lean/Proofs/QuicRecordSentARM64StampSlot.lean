import Proofs.QuicRecordSentARM64NumberSlot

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
set_option maxHeartbeats 320000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def stampSlotLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 80, 4, [(.read,p.state + 208,8)]⟩,
   ⟨p.entry + 84, 4, [(.write,p.slot x + 8,8)]⟩]

theorem stampSlot (e : Loaded load a) (c : Control a (placed a.b (original a) a.x.numbered) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 80)
    (ptr : reg s 10 = a.b.slot a.x) :
    ∃ t, Runs a (stampSlotLog a.b a.x) s t ∧ Control a (placed a.b (original a) a.x.stamped) t ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 88 ∧
      reg t 10 = a.b.slot a.x := by
  have g := e.geometry
  have field := e.input.slotField g (d := 8) (by decide) (by decide)
  have input := e.input.clockField g
  have read : wordAt (bytes s.mem) (a.b.state + 208) = BitVec.ofNat 64 a.x.now := by
    rw [input.read g c.view, clockNumbered e.input.valid]
  have fit : (a.b.state + 208).toNat + 8 ≤ 2^64 := input.fit g
  have allow : s.mem.canRead (reg s 19 + 208) 8 = true := by
    rw [c.state]
    exact Framed.read e c.frame _ _ (.inr (.inl input.hit))
  have permit : s.mem.canWrite (reg s 10 + 8) 8 = true := by
    rw [ptr]
    exact Framed.write e c.frame _ _ (.inl field.hit)
  have p20 := c.atPC (off := 80) pc
  let u21 := opf9406a69 s
  have r20 := site20 e p20 allow
  have p21 : At a u21 84 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p20.pc,BitVec.add_assoc]
    rfl
  let u22 := opf9000549 u21
  have r21 := site21 e p21 permit
  have value : s.mem.read64 (reg s 19 + 208) = BitVec.ofNat 64 (a.x.now) := by
    rw [c.state,read_word _ _ fit,read]
  have store : u22.mem = s.mem.write64 (a.b.slot a.x + 8) (BitVec.ofNat 64 (a.x.now)) := by
    change s.mem.write64 (reg s 10 + 8) (s.mem.read64 (reg s 19 + 208)) = _
    rw [value,ptr]
  have frame := Framed.word e c.frame (.inl field.hit) store
  have mem := (congrArg bytes store).trans (store8_bytes _ _ _ (field.fit g))
  obtain ⟨view,spill⟩ := stateWrite (t := u22) e c field (StreamDropRx.readLE_bound _ _ 8) mem
  have p22 : At a u22 88 := by
    refine ⟨?_,c.live,frame⟩
    change u21.pc + 4 = _
    rw [p21.pc,BitVec.add_assoc]
    rfl
  have writePtr : reg u21 10 = a.b.slot a.x := ptr
  refine ⟨u22,?_,⟨frame,view,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.request,c.conn⟩,p22.pc,ptr⟩
  have run := (r20.append r21)
  simp only [observe,c.state,writePtr,List.cons_append,List.nil_append] at run
  exact run

end Quic.RecordSent.ARM64
