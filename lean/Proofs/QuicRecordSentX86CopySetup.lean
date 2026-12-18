import Proofs.QuicRecordSentX86Length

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
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def copySetupLog (p : Buffers) : List Event :=
  [⟨p.entry + 132, 4, []⟩,
   ⟨p.entry + 136, 4, []⟩,
   ⟨p.entry + 140, 4, []⟩,
   ⟨p.entry + 144, 5, [(.write,frameBase p + 16,8)]⟩,
   ⟨p.entry + 149, 5, []⟩]

theorem copySetup (e : Loaded load a) (c : Control a (placed a.b (original a) a.x.header) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 132)
    (ptr : s.regs.rax = a.b.slot a.x)
    (flags : s.regs.r13 = BitVec.ofNat 64 a.x.flags)
    (count : s.regs.rdx = BitVec.ofNat 64 a.x.count) :
    ∃ t, Runs a (copySetupLog a.b) s t ∧ Control a (placed a.b (original a) a.x.header) t ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 154 ∧
      t.regs.r13 = BitVec.ofNat 64 a.x.flags ∧
      t.regs.rdi = a.b.slot a.x + 24 ∧
      t.regs.rsi = a.b.request + 48 ∧
      t.regs.rdx = a.b.length os.profile ∧
      wordAt (bytes t.mem) (a.b.length os.profile) = BitVec.ofNat 64 a.x.refBytes := by
  have g := e.geometry
  have len := g.length
  have addr := lenPos a.b os
  have p33 := c.atPC (off := 132) pc
  let u34 := op488d7818 s
  have r33 := site33 e p33
  have p34 : At a u34 136 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 4 = _
    rw [p33.pc,BitVec.add_assoc]
    rfl
  let u35 := op488d7530 u34
  have r34 := site34 e p34
  have p35 : At a u35 140 := by
    refine ⟨?_,c.live,c.frame⟩
    change u34.rip + 4 = _
    rw [p34.pc,BitVec.add_assoc]
    rfl
  let u36 := op48c1e204 u35
  have r35 := site35 e p35
  have p36 : At a u36 144 := by
    refine ⟨?_,c.live,c.frame⟩
    change u35.rip + 4 = _
    rw [p35.pc,BitVec.add_assoc]
    rfl
  let u37 := op4889542410 u36
  have r36 := site36 e p36
  have value : s.regs.rdx * BitVec.twoPow 64 4 = BitVec.ofNat 64 a.x.refBytes := by
    rw [count,←refWord,BitVec.shiftLeft_eq_mul_twoPow]
  have store : u37.mem = s.mem.writeSize .q (a.b.length os.profile)
      (BitVec.ofNat 64 a.x.refBytes) := by
    change s.mem.writeSize .q (s.regs.rsp+16) (s.regs.rdx * BitVec.twoPow 64 4) = _
    rw [value,c.sp,lenPos _ os]
  have frame := Framed.word e c.frame (.inr len.1) store
  have mem := (congrArg bytes store).trans (store8_bytes _ _ _ (subvalid g.scratch len.1))
  obtain ⟨view,spill,result⟩ := lengthEffects e c.view c.spill mem
  have p37 : At a u37 149 := by
    refine ⟨?_,c.live,frame⟩
    change u36.rip + 5 = _
    rw [p36.pc,BitVec.add_assoc]
    rfl
  let u38 := op488d542410 u37
  have r37 := site37 e p37
  have p38 : At a u38 154 := by
    refine ⟨?_,c.live,frame⟩
    change u37.rip + 5 = _
    rw [p37.pc,BitVec.add_assoc]
    rfl
  have p : u36.regs.rsp = frameBase a.b := c.sp
  have ret : s.regs.rsp + 16 = a.b.length os.profile := by rw [c.sp,lenPos _ os]
  refine ⟨u38,?_,⟨frame,view,spill,c.live,c.ambient,c.reserved,c.sp,c.state,c.request,c.conn⟩,p38.pc,flags,
    congrArg (· + 24) ptr,congrArg (· + 48) c.request,ret,result⟩
  have run := ((((r33.append r34).append r35).append r36).append r37)
  simp only [observe,p33.pc,p34.pc,p35.pc,p36.pc,p37.pc,Ea.addr,Ea.offset,Regs.get,show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _,Bool.false_eq_true,if_false,p,List.cons_append,List.nil_append] at run
  exact run

end Quic.RecordSent.X86_64
