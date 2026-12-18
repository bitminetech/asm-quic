import Proofs.QuicRecordSentX86FlagTests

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
set_option maxHeartbeats 700000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def chargeLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 168, 8, [(.read,p.conn x + 2224,8)]⟩,
   ⟨p.entry + 176, 4, [(.read,p.request + 40,8)]⟩,
   ⟨p.entry + 180, 8, [(.write,p.conn x + 2224,8)]⟩]

theorem charge (e : Loaded load a) (c : Control a (placed a.b (original a) a.x.copied) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 168)
    (flags : s.regs.r13 = BitVec.ofNat 64 a.x.flags) (yes : a.x.inFlight) :
    ∃ t, Runs a (chargeLog a.b a.x) s t ∧ Control a (placed a.b (original a) ((Write.mk (a.x.conn + 2224) 8 (a.x.flight + a.x.size)).apply a.x.copied)) t ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 188 ∧
      t.regs.r13 = BitVec.ofNat 64 a.x.flags := by
  have g := e.geometry
  have field : Field a.b (a.b.conn a.x + 2224) (a.x.conn + 2224) := e.input.connField g (d := 2224) (by decide) (by decide)
  have input := g.requestWord (d := 40) (by decide) (by decide)
  have read : wordAt (bytes s.mem) (a.b.conn a.x + 2224) = BitVec.ofNat 64 a.x.flight := by
    rw [field.read g c.view,flightRead e.input.valid]
  have packet : wordAt (bytes s.mem) (a.b.request + 40) = BitVec.ofNat 64 a.x.size :=
    e.input.requestRead g c.view (d := 40) (by decide) (by decide)
  have fit : (a.b.request + 40).toNat + 8 ≤ 2^64 := subvalid g.event input.hit
  have bound := e.input.valid.room yes
  have p41 := c.atPC (off := 168) pc
  let u42 := op498b8c24b0080000 s
  have r41 := site41 e p41
  have p42 : At a u42 176 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 8 = _
    rw [p41.pc,BitVec.add_assoc]
    rfl
  let u43 := op48034d28 u42
  have r42 := site42 e p42
  have p43 : At a u43 180 := by
    refine ⟨?_,c.live,c.frame⟩
    change u42.rip + 4 = _
    rw [p42.pc,BitVec.add_assoc]
    rfl
  let u44 := op49898c24b0080000 u43
  have r43 := site43 e p43
  have value : s.mem.readSize .q (s.regs.r12 + 2224) + s.mem.readSize .q (s.regs.rbp + 40) = BitVec.ofNat 64 (a.x.flight+a.x.size) := by
    rw [c.conn,c.request,read_word _ _ (field.fit g),read,read_word _ _ fit,packet,BitVec.ofNat_add]
  have store : u44.mem = s.mem.writeSize .q (a.b.conn a.x + 2224) (BitVec.ofNat 64 (a.x.flight + a.x.size)) := by
    change s.mem.writeSize .q (s.regs.r12 + 2224) (s.mem.readSize .q (s.regs.r12 + 2224) + s.mem.readSize .q (s.regs.rbp + 40)) = _
    rw [value,c.conn]
  have frame := Framed.word e c.frame (.inl field.hit) store
  have mem := (congrArg bytes store).trans (store8_bytes _ _ _ (field.fit g))
  obtain ⟨view,spill⟩ := stateWrite (t := u44) e c field (bound) mem
  have p44 : At a u44 188 := by
    refine ⟨?_,c.live,frame⟩
    change u43.rip + 8 = _
    rw [p43.pc,BitVec.add_assoc]
    rfl
  have writePtr : u43.regs.r12 = a.b.conn a.x := c.conn
  have reqPtr : u42.regs.rbp = a.b.request := c.request
  refine ⟨u44,?_,⟨frame,view,spill,c.live,c.ambient,c.reserved,c.sp,c.state,c.request,c.conn⟩,p44.pc,flags⟩
  have run := ((r41.append r42).append r43)
  simp only [observe,p41.pc,p42.pc,p43.pc,Ea.addr,Ea.offset,Regs.get,show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _,Bool.false_eq_true,if_false,c.conn,reqPtr,writePtr,List.cons_append,List.nil_append] at run
  exact run

end Quic.RecordSent.X86_64
