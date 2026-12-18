import Proofs.QuicRecordSentARM64FlagTests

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
set_option maxHeartbeats 350000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def chargeLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 156, 4, [(.read,p.conn x + 2224,8)]⟩,
   ⟨p.entry + 160, 4, [(.read,p.request + 40,8)]⟩,
   ⟨p.entry + 164, 4, []⟩,
   ⟨p.entry + 168, 4, [(.write,p.conn x + 2224,8)]⟩]

theorem charge (e : Loaded load a) (c : Control a (placed a.b (original a) a.x.copied) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 156)
    (flags : reg s 22 = BitVec.ofNat 64 a.x.flags) (yes : a.x.inFlight) :
    ∃ t, Runs a (chargeLog a.b a.x) s t ∧ Control a (placed a.b (original a) ((Write.mk (a.x.conn + 2224) 8 (a.x.flight + a.x.size)).apply a.x.copied)) t ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 172 ∧
      reg t 22 = BitVec.ofNat 64 a.x.flags := by
  have g := e.geometry
  have field : Field a.b (a.b.conn a.x + 2224) (a.x.conn + 2224) := e.input.connField g (d := 2224) (by decide) (by decide)
  have input := g.requestWord (d := 40) (by decide) (by decide)
  have read : wordAt (bytes s.mem) (a.b.conn a.x + 2224) = BitVec.ofNat 64 a.x.flight := by
    rw [field.read g c.view,flightRead e.input.valid]
  have packet : wordAt (bytes s.mem) (a.b.request + 40) = BitVec.ofNat 64 a.x.size :=
    e.input.requestRead g c.view (d := 40) (by decide) (by decide)
  have fit : (a.b.request + 40).toNat + 8 ≤ 2^64 := subvalid g.event input.hit
  have bound := e.input.valid.room yes
  have allow : s.mem.canRead (reg s 21+2224) 8 = true := by
    rw [c.conn]
    exact Framed.read e c.frame _ _ (.inr (.inl field.hit))
  have req : s.mem.canRead (reg s 20+40) 8 = true := by
    rw [c.request]
    exact Framed.read e c.frame _ _ (.inl input.hit)
  have permit : s.mem.canWrite (reg s 21+2224) 8 = true := by
    rw [c.conn]
    exact Framed.write e c.frame _ _ (.inl field.hit)
  have p39 := c.atPC (off := 156) pc
  let u40 := opf9445aa9 s
  have r39 := site39 e p39 allow
  have p40 : At a u40 160 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p39.pc,BitVec.add_assoc]
    rfl
  let u41 := opf940168a u40
  have r40 := site40 e p40 req
  have p41 : At a u41 164 := by
    refine ⟨?_,c.live,c.frame⟩
    change u40.pc + 4 = _
    rw [p40.pc,BitVec.add_assoc]
    rfl
  let u42 := op8b0a0129 u41
  have r41 := site41 e p41
  have p42 : At a u42 168 := by
    refine ⟨?_,c.live,c.frame⟩
    change u41.pc + 4 = _
    rw [p41.pc,BitVec.add_assoc]
    rfl
  let u43 := opf9045aa9 u42
  have r42 := site42 e p42 permit
  have value : s.mem.read64 (reg s 21 + 2224) + s.mem.read64 (reg s 20 + 40) = BitVec.ofNat 64 (a.x.flight+a.x.size) := by
    rw [c.conn,c.request,read_word _ _ (field.fit g),read,read_word _ _ fit,packet,BitVec.ofNat_add]
  have sum : reg u42 9 = reg u41 9 + reg u41 10 := rfl
  have left : reg u41 9 = s.mem.read64 (reg s 21 + 2224) := rfl
  have right : reg u41 10 = s.mem.read64 (reg s 20 + 40) := rfl
  have base : reg u42 21 = a.b.conn a.x := c.conn
  have store : u43.mem = s.mem.write64 (a.b.conn a.x + 2224) (BitVec.ofNat 64 (a.x.flight + a.x.size)) := by
    change u42.mem.write64 (reg u42 21 + 2224) (reg u42 9) = _
    rw [base,sum,left,right,value]
    rfl
  have frame := Framed.word e c.frame (.inl field.hit) store
  have mem := (congrArg bytes store).trans (store8_bytes _ _ _ (field.fit g))
  obtain ⟨view,spill⟩ := stateWrite (t := u43) e c field (bound) mem
  have p43 : At a u43 172 := by
    refine ⟨?_,c.live,frame⟩
    change u42.pc + 4 = _
    rw [p42.pc,BitVec.add_assoc]
    rfl
  have writePtr : reg u42 21 = a.b.conn a.x := c.conn
  have reqPtr : reg u40 20 = a.b.request := c.request
  refine ⟨u43,?_,⟨frame,view,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.request,c.conn⟩,p43.pc,flags⟩
  have run := (((r39.append r40).append r41).append r42)
  simp only [observe,c.conn,reqPtr,writePtr,List.cons_append,List.nil_append] at run
  exact run

end Quic.RecordSent.ARM64
