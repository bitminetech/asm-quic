import Proofs.QuicStreamNewX86Request

namespace Quic.StreamNew.X86_64

open X86
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

def tableLog (p : Buffers) : List Event :=
  [⟨p.entry + 20, 3, [(.read, p.offset, 8)]⟩,
   ⟨p.entry + 23, 7, [(.read, p.state + 928, 8)]⟩,
   ⟨p.entry + 30, 3, []⟩,
   ⟨p.entry + 33, 7, []⟩]

theorem read_table (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 20) (req : s.regs.rbp = (buffers a).offset) (si : s.regs.rsi = (buffers a).offset)
    (di : s.regs.rdi = (buffers a).state) :
    ∃ t, Runs a (tableLog (buffers a)) s t ∧ Control a (original a) t ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 40 ∧ t.regs.rbp = (buffers a).offset ∧
      t.regs.r13 = ptr (buffers a) a.input.layout.base.table ∧
      t.regs.rdi = ptr (buffers a) a.input.layout.base.table ∧
      t.regs.rsi = (buffers a).state + 936 ∧ t.regs.rbx = BitVec.ofNat 64 a.input.layout.base.conn := by
  have fit : 928 + 8 ≤ (buffers a).extent := Nat.le_trans (by decide) (Resources.room (p := buffers a) a.input).metadata
  have hdr : readLE (original a) 928 8 = a.input.layout.base.table :=
    by exact (show Input a.input.layout (buffers a).extent (original a) (request a) a.input.members from a.input.input).header.streamTable
  have p9 := c.atPC (off := 20) pc
  have read := c.read e fit
  rw [hdr] at read
  let u10 : Cpu := {s with regs := {s.regs with rbx := s.mem.readSize .q (s.regs.rsi+0)}, rip := s.rip+3}
  have r9 := site9 e p9
  have p10 : At a u10 23 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 3 = _
    rw [p9.pc,BitVec.add_assoc]
    rfl
  let u11 : Cpu := {u10 with regs := {u10.regs with rdi := u10.regs.rdi+(u10.mem.readSize .q (u10.regs.r15+928))}, flags := Flags.add .q u10.regs.rdi (u10.mem.readSize .q (u10.regs.r15+928)) u10.flags, rip := u10.rip+7}
  have r10 := site10 e p10
  have p11 : At a u11 30 := by
    refine ⟨?_,c.live,c.frame⟩
    change u10.rip + 7 = _
    rw [p10.pc,BitVec.add_assoc]
    rfl
  let u12 : Cpu := {u11 with regs := {u11.regs with r13 := u11.regs.rdi}, rip := u11.rip+3}
  have r11 := site11 e p11
  have p12 : At a u12 33 := by
    refine ⟨?_,c.live,c.frame⟩
    change u11.rip + 3 = _
    rw [p11.pc,BitVec.add_assoc]
    rfl
  let u13 : Cpu := {u12 with regs := {u12.regs with rsi := u12.regs.r15 + 936}, rip := u12.rip+7}
  have r12 := site12 e p12
  have p13 : At a u13 40 := by
    refine ⟨?_,c.live,c.frame⟩
    change u12.rip + 7 = _
    rw [p12.pc,BitVec.add_assoc]
    rfl
  have path := (((r9.append r10).append r11).append r12)

  have base : u13.regs.r13 = ptr (buffers a) a.input.layout.base.table := by
    change s.regs.rdi + s.mem.readSize .q (s.regs.r15+928) = _
    rw [di,c.state]
    exact congrArg ((buffers a).state + ·) read
  have pos : u13.regs.rbx = BitVec.ofNat 64 a.input.layout.base.conn := by
    change s.mem.readSize .q (s.regs.rsi + 0) = _
    rw [si,show (buffers a).offset + 0 = (buffers a).offset by simp]
    exact offset_input e c.frame
  have base10 : u10.regs.r15 = (buffers a).state := c.state
  simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes] at path
  erw [p9.pc,p10.pc,p11.pc,p12.pc,si,base10] at path
  exact ⟨u13,path,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp,c.state⟩,
    p13.pc,req,base,base,congrArg (· + 936) c.state,pos⟩

end Quic.StreamNew.X86_64
