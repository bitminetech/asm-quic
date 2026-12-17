import Proofs.QuicStreamNewX86Call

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

def allocLog (p : Buffers) : List Event :=
  [⟨p.entry + 49, 5, []⟩,
   ⟨p.entry + 54, 5, []⟩,
   ⟨p.entry + 59, 5, [(.write, frameBase p - 8, 8)]⟩]

structure AllocCall (a : Invocation os) (s : Cpu) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes s.mem) (original a)
  spill : Spill (saveBase (buffers a)) (saved a) (bytes s.mem)
  live : s.ms = none
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial
  sp : s.regs.rsp = (buffers a).stackBase os.profile
  state : s.regs.r15 = (buffers a).state
  pc : s.rip = (buffers a).allocEntry
  req : s.regs.rbp = (buffers a).offset
  base : s.regs.r13 = ptr (buffers a) a.input.layout.base.table
  a0 : s.regs.rdi = ptr (buffers a) a.input.layout.base.table
  a1 : s.regs.rsi = (buffers a).state + 936
  conn : s.regs.rbx = BitVec.ofNat 64 a.input.layout.base.conn
  a2 : s.regs.rdx = inputCell (buffers a)
  a3 : s.regs.rcx = outputCell (buffers a)
  link : s.mem.readSize .q s.regs.rsp = resume os.profile (buffers a) (allocOff os.profile)
  stride : wordAt (bytes s.mem) (inputCell (buffers a)) = 352#64

theorem call_alloc (e : Loaded load a) (h : Staged a (original a) s 49 352#64)
    (req : s.regs.rbp = (buffers a).offset)
    (base : s.regs.r13 = ptr (buffers a) a.input.layout.base.table)
    (a0 : s.regs.rdi = ptr (buffers a) a.input.layout.base.table)
    (a1 : s.regs.rsi = (buffers a).state + 936)
    (conn : s.regs.rbx = BitVec.ofNat 64 a.input.layout.base.conn) :
    ∃ t, Runs a (allocLog (buffers a)) s t ∧ AllocCall a t := by
  let c := h.control
  have p14 : At a s 49 := c.atPC h.pc
  let u15 : Cpu := {s with regs := {s.regs with rdx := s.regs.rsp + 32}, rip := s.rip+5}
  have r14 := site14 e p14
  have p15 : At a u15 54 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 5 = _
    rw [p14.pc,BitVec.add_assoc]
    rfl
  let u16 : Cpu := {u15 with regs := {u15.regs with rcx := u15.regs.rsp + 40}, rip := u15.rip+5}
  have r15 := site15 e p15
  have p16 : At a u16 59 := by
    refine ⟨?_,c.live,c.frame⟩
    change u15.rip + 5 = _
    rw [p15.pc,BitVec.add_assoc]
    rfl
  let u17 : Cpu := {u16 with regs := {u16.regs with rsp := u16.regs.rsp-8}, mem := u16.mem.writeSize .q (u16.regs.rsp-8) (u16.rip+5), rip := u16.rip+5+(-45568)}
  have dest : u16.rip + 5 + (-45568) = (buffers a).allocEntry := by
    rw [p16.pc]; exact alloc_target e
  have r16 := site16 e p16 (by
    rw [dest]
    have h := (e.codeExecutable _ (Part.member .alloc _ _) _
      (e.geometry.site .alloc (d := 0) (by rw [(sizes os (buffers a)).alloc]; decide))).2
    simpa [Part.region,Buffers.alloc] using h)
  have ctl : Control a (original a) u16 :=
    ⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp,c.state⟩
  obtain ⟨f,view,spill,link,keep⟩ := nested_return e ctl (t := u17) (u16.rip + 5) rfl
  have sp : u17.regs.rsp = (buffers a).stackBase os.profile := by
    change s.regs.rsp - 8 = _
    rw [c.sp]; unfold frameBase Buffers.stackBase
    rw [(sizes os (buffers a)).stack]; bv_omega
  have lr : u17.mem.readSize .q u17.regs.rsp = resume os.profile (buffers a) (allocOff os.profile) := by
    refine link.trans ?_
    rw [p16.pc,BitVec.add_assoc]
    cases os <;> rfl
  have path := ((r14.append r15).append r16)
  have rsp : u16.regs.rsp = frameBase (buffers a) := c.sp
  simp only [observe,p14.pc,p15.pc,p16.pc,rsp,List.cons_append,List.nil_append] at path
  exact ⟨u17,path,⟨f,view,spill,c.live,c.ambient,sp,c.state,dest,req,base,a0,a1,conn,
    congrArg (· + 32) c.sp,congrArg (· + 40) c.sp,lr,
    (congrArg (BitVec.ofNat 64) keep).trans h.arg⟩⟩

end Quic.StreamNew.X86_64
