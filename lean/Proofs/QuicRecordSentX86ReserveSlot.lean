import Proofs.QuicRecordSentX86LoadSlot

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
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def reserveSlotLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 52, 8, [(.read,p.conn x + 2216,8)]⟩,
   ⟨p.entry + 60, 4, []⟩,
   ⟨p.entry + 64, 8, [(.write,p.conn x + 2216,8)]⟩]

theorem reserveSlot (e : Loaded load a) (c : Control a (placed a.b (original a) a.x.arena) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 52)
    (ptr : s.regs.rax = a.b.slot a.x) :
    ∃ t, Runs a (reserveSlotLog a.b a.x) s t ∧ Control a (placed a.b (original a) a.x.reserve) t ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 72 ∧
      t.regs.rax = a.b.slot a.x := by
  have g := e.geometry
  have field := e.input.usedWord g
  have input := field
  have read : wordAt (bytes s.mem) (a.b.conn a.x + 2216) = BitVec.ofNat 64 a.x.used :=
    input.read g c.view
  have fit : (a.b.conn a.x + 2216).toNat + 8 ≤ 2^64 := input.fit g
  have p15 := c.atPC (off := 52) pc
  let u16 := op498b8c24a8080000 s
  have r15 := site15 e p15
  have p16 : At a u16 60 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 8 = _
    rw [p15.pc,BitVec.add_assoc]
    rfl
  let u17 := op4883c101 u16
  have r16 := site16 e p16
  have p17 : At a u17 64 := by
    refine ⟨?_,c.live,c.frame⟩
    change u16.rip + 4 = _
    rw [p16.pc,BitVec.add_assoc]
    rfl
  let u18 := op49898c24a8080000 u17
  have r17 := site17 e p17
  have value : s.mem.readSize .q (s.regs.r12 + 2216) + 1 = BitVec.ofNat 64 (a.x.used + 1) := by
    rw [c.conn,read_word _ _ fit,read,BitVec.ofNat_add]
    rfl
  have store : u18.mem = s.mem.writeSize .q (a.b.conn a.x + 2216) (BitVec.ofNat 64 (a.x.used + 1)) := by
    change s.mem.writeSize .q (s.regs.r12 + 2216) (s.mem.readSize .q (s.regs.r12 + 2216) + 1) = _
    rw [value,c.conn]
  have frame := Framed.word e c.frame (.inl field.hit) store
  have mem := (congrArg bytes store).trans (store8_bytes _ _ _ (field.fit g))
  obtain ⟨view,spill⟩ := stateWrite (t := u18) e c field (reservedSmall e.input.valid) mem
  have p18 : At a u18 72 := by
    refine ⟨?_,c.live,frame⟩
    change u17.rip + 8 = _
    rw [p17.pc,BitVec.add_assoc]
    rfl
  have writePtr : u17.regs.r12 = a.b.conn a.x := c.conn
  refine ⟨u18,?_,⟨frame,view,spill,c.live,c.ambient,c.reserved,c.sp,c.state,c.request,c.conn⟩,p18.pc,ptr⟩
  have run := ((r15.append r16).append r17)
  simp only [observe,p15.pc,p16.pc,p17.pc,Ea.addr,Ea.offset,Regs.get,show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _,Bool.false_eq_true,if_false,c.conn,writePtr,List.cons_append,List.nil_append] at run
  exact run

end Quic.RecordSent.X86_64
