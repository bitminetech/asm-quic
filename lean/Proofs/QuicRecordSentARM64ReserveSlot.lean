import Proofs.QuicRecordSentARM64LoadSlot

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
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def reserveSlotLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 60, 4, [(.read,p.conn x + 2216,8)]⟩,
   ⟨p.entry + 64, 4, []⟩,
   ⟨p.entry + 68, 4, [(.write,p.conn x + 2216,8)]⟩]

theorem reserveSlot (e : Loaded load a) (c : Control a (placed a.b (original a) a.x.arena) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 60)
    (ptr : reg s 10 = a.b.slot a.x) :
    ∃ t, Runs a (reserveSlotLog a.b a.x) s t ∧ Control a (placed a.b (original a) a.x.reserve) t ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 72 ∧
      reg t 10 = a.b.slot a.x := by
  have g := e.geometry
  have field := e.input.usedWord g
  have input := field
  have read : wordAt (bytes s.mem) (a.b.conn a.x + 2216) = BitVec.ofNat 64 a.x.used :=
    input.read g c.view
  have fit : (a.b.conn a.x + 2216).toNat + 8 ≤ 2^64 := input.fit g
  have allow : s.mem.canRead (reg s 21 + 2216) 8 = true := by
    rw [c.conn]
    exact Framed.read e c.frame _ _ (.inr (.inl input.hit))
  have permit : s.mem.canWrite (reg s 21 + 2216) 8 = true := by
    rw [c.conn]
    exact Framed.write e c.frame _ _ (.inl field.hit)
  have p15 := c.atPC (off := 60) pc
  let u16 := opf94456a9 s
  have r15 := site15 e p15 allow
  have p16 : At a u16 64 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p15.pc,BitVec.add_assoc]
    rfl
  let u17 := op91000529 u16
  have r16 := site16 e p16
  have p17 : At a u17 68 := by
    refine ⟨?_,c.live,c.frame⟩
    change u16.pc + 4 = _
    rw [p16.pc,BitVec.add_assoc]
    rfl
  let u18 := opf90456a9 u17
  have r17 := site17 e p17 permit
  have value : s.mem.read64 (reg s 21 + 2216) + 1 = BitVec.ofNat 64 (a.x.used + 1) := by
    rw [c.conn,read_word _ _ fit,read,BitVec.ofNat_add]
    rfl
  have store : u18.mem = s.mem.write64 (a.b.conn a.x + 2216) (BitVec.ofNat 64 (a.x.used + 1)) := by
    change s.mem.write64 (reg s 21 + 2216) (s.mem.read64 (reg s 21 + 2216) + 1) = _
    rw [value,c.conn]
  have frame := Framed.word e c.frame (.inl field.hit) store
  have mem := (congrArg bytes store).trans (store8_bytes _ _ _ (field.fit g))
  obtain ⟨view,spill⟩ := stateWrite (t := u18) e c field (reservedSmall e.input.valid) mem
  have p18 : At a u18 72 := by
    refine ⟨?_,c.live,frame⟩
    change u17.pc + 4 = _
    rw [p17.pc,BitVec.add_assoc]
    rfl
  have writePtr : reg u17 21 = a.b.conn a.x := c.conn
  refine ⟨u18,?_,⟨frame,view,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.request,c.conn⟩,p18.pc,ptr⟩
  have run := ((r15.append r16).append r17)
  simp only [observe,c.conn,writePtr,List.cons_append,List.nil_append] at run
  exact run

end Quic.RecordSent.ARM64
