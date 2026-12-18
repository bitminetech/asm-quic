import Proofs.QuicRecordSentARM64ReserveSlot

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

def numberSlotLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 72, 4, [(.read,p.request + 8,8)]⟩,
   ⟨p.entry + 76, 4, [(.write,p.slot x,8)]⟩]

theorem numberSlot (e : Loaded load a) (c : Control a (placed a.b (original a) a.x.reserve) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 72)
    (ptr : reg s 10 = a.b.slot a.x) :
    ∃ t, Runs a (numberSlotLog a.b a.x) s t ∧ Control a (placed a.b (original a) a.x.numbered) t ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 80 ∧
      reg t 10 = a.b.slot a.x := by
  have g := e.geometry
  have field : Field a.b (a.b.slot a.x) a.x.record :=
    e.input.firstField g
  have input := g.requestWord (d := 8) (by decide) (by decide)
  have read : wordAt (bytes s.mem) (a.b.request + 8) = BitVec.ofNat 64 a.x.pn :=
    e.input.requestRead g c.view (d := 8) (by decide) (by decide)
  have fit : (a.b.request + 8).toNat + 8 ≤ 2^64 := subvalid g.event input.hit
  have allow : s.mem.canRead (reg s 20 + 8) 8 = true := by
    rw [c.request]
    exact Framed.read e c.frame _ _ (.inl input.hit)
  have permit : s.mem.canWrite (reg s 10 + 0) 8 = true := by
    rw [show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _,ptr]
    exact Framed.write e c.frame _ _ (.inl field.hit)
  have p18 := c.atPC (off := 72) pc
  let u19 := opf9400689 s
  have r18 := site18 e p18 allow
  have p19 : At a u19 76 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p18.pc,BitVec.add_assoc]
    rfl
  let u20 := opf9000149 u19
  have r19 := site19 e p19 permit
  have value : s.mem.read64 (reg s 20 + 8) = BitVec.ofNat 64 (a.x.pn) := by
    rw [c.request,read_word _ _ fit,read]
  have store : u20.mem = s.mem.write64 (a.b.slot a.x) (BitVec.ofNat 64 (a.x.pn)) := by
    change s.mem.write64 (reg s 10 + 0) (s.mem.read64 (reg s 20 + 8)) = _
    rw [value,show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _,ptr]
  have frame := Framed.word e c.frame (.inl field.hit) store
  have mem := (congrArg bytes store).trans (store8_bytes _ _ _ (field.fit g))
  obtain ⟨view,spill⟩ := stateWrite (t := u20) e c field (Nat.lt_trans e.input.valid.packet (by decide)) mem
  have p20 : At a u20 80 := by
    refine ⟨?_,c.live,frame⟩
    change u19.pc + 4 = _
    rw [p19.pc,BitVec.add_assoc]
    rfl
  have writePtr : reg u19 10 = a.b.slot a.x := ptr
  refine ⟨u20,?_,⟨frame,view,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.request,c.conn⟩,p20.pc,ptr⟩
  have run := (r18.append r19)
  simp only [observe,c.request,writePtr,List.cons_append,List.nil_append] at run
  exact run

end Quic.RecordSent.ARM64
