import Proofs.QuicRecordSentARM64SelectSpace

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

def incSpaceLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 200, 4, [(.read,p.selected x + 488,8)]⟩,
   ⟨p.entry + 204, 4, []⟩,
   ⟨p.entry + 208, 4, [(.write,p.selected x + 488,8)]⟩]

theorem incSpace (e : Loaded load a) (c : Control a (placed a.b (original a) a.x.accounted) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 200)
    (ptr : reg s 10 = a.b.selected a.x) (yes : a.x.eliciting) :
    ∃ t, Runs a (incSpaceLog a.b a.x) s t ∧ Control a (placed a.b (original a) a.x.incremented) t ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 212 ∧
      reg t 10 = a.b.selected a.x := by
  have g := e.geometry
  have field : Field a.b (a.b.selected a.x + 488) (a.x.base + 488) :=
    e.input.spaceField g (d := 488) (by decide) (by decide)
  have input := field
  have read : wordAt (bytes s.mem) (a.b.selected a.x + 488) = BitVec.ofNat 64 a.x.outstanding := by
    rw [input.read g c.view,outstandingRead e.input.valid]
  have fit : (a.b.selected a.x + 488).toNat + 8 ≤ 2^64 := input.fit g
  have allow : s.mem.canRead (reg s 10 + 488) 8 = true := by
    rw [ptr]
    exact Framed.read e c.frame _ _ (.inr (.inl input.hit))
  have permit : s.mem.canWrite (reg s 10 + 488) 8 = true := by
    rw [ptr]
    exact Framed.write e c.frame _ _ (.inl field.hit)
  have p50 := c.atPC (off := 200) pc
  let u51 := opf940f549 s
  have r50 := site50 e p50 allow
  have p51 : At a u51 204 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p50.pc,BitVec.add_assoc]
    rfl
  let u52 := op91000529 u51
  have r51 := site51 e p51
  have p52 : At a u52 208 := by
    refine ⟨?_,c.live,c.frame⟩
    change u51.pc + 4 = _
    rw [p51.pc,BitVec.add_assoc]
    rfl
  let u53 := opf900f549 u52
  have r52 := site52 e p52 permit
  have value : s.mem.read64 (reg s 10 + 488) + 1 = BitVec.ofNat 64 (a.x.outstanding + 1) := by
    rw [ptr,read_word _ _ fit,read,BitVec.ofNat_add]
    rfl
  have store : u53.mem = s.mem.write64 (a.b.selected a.x + 488) (BitVec.ofNat 64 (a.x.outstanding + 1)) := by
    change s.mem.write64 (reg s 10 + 488) (s.mem.read64 (reg s 10 + 488) + 1) = _
    rw [value,ptr]
  have frame := Framed.word e c.frame (.inl field.hit) store
  have mem := (congrArg bytes store).trans (store8_bytes _ _ _ (field.fit g))
  obtain ⟨view,spill⟩ := stateWrite (t := u53) e c field (e.input.valid.roomEliciting yes) mem
  have p53 : At a u53 212 := by
    refine ⟨?_,c.live,frame⟩
    change u52.pc + 4 = _
    rw [p52.pc,BitVec.add_assoc]
    rfl
  have writePtr : reg u52 10 = a.b.selected a.x := ptr
  refine ⟨u53,?_,⟨frame,view,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.request,c.conn⟩,p53.pc,ptr⟩
  have run := ((r50.append r51).append r52)
  simp only [observe,ptr,writePtr,List.cons_append,List.nil_append] at run
  exact run

end Quic.RecordSent.ARM64
