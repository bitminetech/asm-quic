import Proofs.QuicRecordSentARM64StampSlot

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
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def packSlotLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 88, 4, [(.read,p.request + 24,8)]⟩,
   ⟨p.entry + 92, 4, [(.read,p.request + 32,8)]⟩,
   ⟨p.entry + 96, 4, [(.read,p.request + 16,8)]⟩,
   ⟨p.entry + 100, 4, [(.read,p.request + 40,8)]⟩,
   ⟨p.entry + 104, 4, []⟩,
   ⟨p.entry + 108, 4, []⟩,
   ⟨p.entry + 112, 4, []⟩,
   ⟨p.entry + 116, 4, []⟩,
   ⟨p.entry + 120, 4, [(.write,p.slot x + 16,8)]⟩]

theorem packSlot (e : Loaded load a) (c : Control a (placed a.b (original a) a.x.stamped) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 88)
    (ptr : reg s 10 = a.b.slot a.x) :
    ∃ t, Runs a (packSlotLog a.b a.x) s t ∧ Control a (placed a.b (original a) a.x.header) t ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 124 ∧
      reg t 10 = a.b.slot a.x ∧
      reg t 22 = BitVec.ofNat 64 a.x.flags ∧ reg t 11 = BitVec.ofNat 64 a.x.count := by
  have g := e.geometry
  have field := e.input.slotField g (d := 16) (by decide) (by decide)
  have small : a.x.info < 2^64 := Nat.lt_trans e.input.valid.infoFits (by decide)
  have f22 := g.requestWord (d := 24) (by decide) (by decide)
  have fit22 : (a.b.request + 24).toNat + 8 ≤ 2^64 := subvalid g.event f22.hit
  have read22 : wordAt (bytes s.mem) (a.b.request + 24) = BitVec.ofNat 64 a.x.flags :=
    e.input.requestRead g c.view (d := 24) (by decide) (by decide)
  have v22 : s.mem.read64 (reg s 20+24) = BitVec.ofNat 64 a.x.flags := by
    rw [c.request,read_word _ _ fit22,read22]
  have allow22 : s.mem.canRead (reg s 20 + 24) 8 = true := by
    rw [c.request]
    exact Framed.read e c.frame _ _ (.inl f22.hit)
  have f23 := g.requestWord (d := 32) (by decide) (by decide)
  have fit23 : (a.b.request + 32).toNat + 8 ≤ 2^64 := subvalid g.event f23.hit
  have read23 : wordAt (bytes s.mem) (a.b.request + 32) = BitVec.ofNat 64 a.x.count :=
    e.input.requestRead g c.view (d := 32) (by decide) (by decide)
  have v23 : s.mem.read64 (reg s 20+32) = BitVec.ofNat 64 a.x.count := by
    rw [c.request,read_word _ _ fit23,read23]
  have allow23 : s.mem.canRead (reg s 20 + 32) 8 = true := by
    rw [c.request]
    exact Framed.read e c.frame _ _ (.inl f23.hit)
  have f24 := g.requestWord (d := 16) (by decide) (by decide)
  have fit24 : (a.b.request + 16).toNat + 8 ≤ 2^64 := subvalid g.event f24.hit
  have read24 : wordAt (bytes s.mem) (a.b.request + 16) = BitVec.ofNat 64 a.x.space :=
    e.input.requestRead g c.view (d := 16) (by decide) (by decide)
  have v24 : s.mem.read64 (reg s 20+16) = BitVec.ofNat 64 a.x.space := by
    rw [c.request,read_word _ _ fit24,read24]
  have allow24 : s.mem.canRead (reg s 20 + 16) 8 = true := by
    rw [c.request]
    exact Framed.read e c.frame _ _ (.inl f24.hit)
  have f25 := g.requestWord (d := 40) (by decide) (by decide)
  have fit25 : (a.b.request + 40).toNat + 8 ≤ 2^64 := subvalid g.event f25.hit
  have read25 : wordAt (bytes s.mem) (a.b.request + 40) = BitVec.ofNat 64 a.x.size :=
    e.input.requestRead g c.view (d := 40) (by decide) (by decide)
  have v25 : s.mem.read64 (reg s 20+40) = BitVec.ofNat 64 a.x.size := by
    rw [c.request,read_word _ _ fit25,read25]
  have allow25 : s.mem.canRead (reg s 20 + 40) 8 = true := by
    rw [c.request]
    exact Framed.read e c.frame _ _ (.inl f25.hit)
  have permit : s.mem.canWrite (reg s 10 + 16) 8 = true := by
    rw [ptr]
    exact Framed.write e c.frame _ _ (.inl field.hit)
  have p22 := c.atPC (off := 88) pc
  let u23 := opf9400e96 s
  have r22 := site22 e p22 allow22
  have p23 : At a u23 92 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p22.pc,BitVec.add_assoc]
    rfl
  let u24 := opf940128b u23
  have r23 := site23 e p23 allow23
  have p24 : At a u24 96 := by
    refine ⟨?_,c.live,c.frame⟩
    change u23.pc + 4 = _
    rw [p23.pc,BitVec.add_assoc]
    rfl
  let u25 := opf9400a8c u24
  have r24 := site24 e p24 allow24
  have p25 : At a u25 100 := by
    refine ⟨?_,c.live,c.frame⟩
    change u24.pc + 4 = _
    rw [p24.pc,BitVec.add_assoc]
    rfl
  let u26 := opf940168d u25
  have r25 := site25 e p25 allow25
  have p26 : At a u26 104 := by
    refine ⟨?_,c.live,c.frame⟩
    change u25.pc + 4 = _
    rw [p25.pc,BitVec.add_assoc]
    rfl
  let u27 := op910006c9 u26
  have r26 := site26 e p26
  have p27 : At a u27 108 := by
    refine ⟨?_,c.live,c.frame⟩
    change u26.pc + 4 = _
    rw [p26.pc,BitVec.add_assoc]
    rfl
  let u28 := op8b0b2129 u27
  have r27 := site27 e p27
  have p28 : At a u28 112 := by
    refine ⟨?_,c.live,c.frame⟩
    change u27.pc + 4 = _
    rw [p27.pc,BitVec.add_assoc]
    rfl
  let u29 := op8b092189 u28
  have r28 := site28 e p28
  have p29 : At a u29 116 := by
    refine ⟨?_,c.live,c.frame⟩
    change u28.pc + 4 = _
    rw [p28.pc,BitVec.add_assoc]
    rfl
  let u30 := op8b0941a9 u29
  have r29 := site29 e p29
  have p30 : At a u30 120 := by
    refine ⟨?_,c.live,c.frame⟩
    change u29.pc + 4 = _
    rw [p29.pc,BitVec.add_assoc]
    rfl
  let u31 := opf9000949 u30
  have r30 := site30 e p30 permit
  have value : reg u30 9 = BitVec.ofNat 64 a.x.info := by
    change s.mem.read64 (reg s 20+40) + ((s.mem.read64 (reg s 20+16) +
      ((s.mem.read64 (reg s 20+24) + 1 + (s.mem.read64 (reg s 20+32) <<< 8)) <<< 8)) <<< 16) = _
    rw [v22,v23,v24,v25]
    exact packedWord _
  have store : u31.mem = s.mem.write64 (a.b.slot a.x + 16) (BitVec.ofNat 64 (a.x.info)) := by
    change s.mem.write64 (reg s 10 + 16) (reg u30 9) = _
    rw [value,ptr]
  have frame := Framed.word e c.frame (.inl field.hit) store
  have mem := (congrArg bytes store).trans (store8_bytes _ _ _ (field.fit g))
  obtain ⟨view,spill⟩ := stateWrite (t := u31) e c field (small) mem
  have p31 : At a u31 124 := by
    refine ⟨?_,c.live,frame⟩
    change u30.pc + 4 = _
    rw [p30.pc,BitVec.add_assoc]
    rfl
  have writePtr : reg u30 10 = a.b.slot a.x := ptr
  have req23 : reg u23 20 = a.b.request := c.request
  have req24 : reg u24 20 = a.b.request := c.request
  have req25 : reg u25 20 = a.b.request := c.request
  refine ⟨u31,?_,⟨frame,view,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.request,c.conn⟩,p31.pc,ptr,v22,v23⟩
  have run := ((((((((r22.append r23).append r24).append r25).append r26).append r27).append r28).append r29).append r30)
  simp only [observe,c.request,writePtr,req23,req24,req25,List.cons_append,List.nil_append] at run
  exact run

end Quic.RecordSent.ARM64
