import Proofs.QuicFrameStreamRequest
import Proofs.QuicFrameStreamX86Push

namespace Quic.FrameStream.X86_64

open X86
open Quic.Baseline Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

structure Epilogue (a : Invocation os) (m : Bytes) (s : Cpu) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes s.mem) m
  spill : Spill (saveBase (buffers a)) (saved a) (bytes s.mem)
  live : s.ms = none
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial
  r14 : s.regs.r14 = a.initial.regs.r14
  r15 : s.regs.r15 = a.initial.regs.r15
  sp : s.regs.rsp = frameBase (buffers a)

variable {m : Bytes}

theorem Epilogue.atPC (c : Epilogue a m s) {off : Nat}
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 off) : At a s off :=
  ⟨pc,c.live,c.frame⟩

structure Unpacked (a : Invocation os) (s : Cpu) : Prop where
  base : Epilogue a (original a) s
  state : s.regs.rbx = a.b.state
  packet : s.regs.rbp = a.b.packet
  output : s.regs.r12 = a.b.output
  kind : s.regs.r13 = BitVec.ofNat 64 a.input.q.kind
  stop : s.regs.rsi = BitVec.ofNat 64 a.input.q.stop
  conn : s.regs.rax = BitVec.ofNat 64 a.input.q.conn
  first : s.regs.r10 = BitVec.ofNat 64 a.input.q.first

def unpackLog (p : Buffers) : List Event :=
  [⟨p.entry + 6, 4, []⟩,
   ⟨p.entry + 10, 3, []⟩,
   ⟨p.entry + 13, 3, []⟩,
   ⟨p.entry + 16, 3, []⟩,
   ⟨p.entry + 19, 3, [(.read, p.request, 8)]⟩,
   ⟨p.entry + 22, 4, [(.read, p.request + 8, 8)]⟩,
   ⟨p.entry + 26, 4, [(.read, p.request + 24, 8)]⟩,
   ⟨p.entry + 30, 4, [(.read, p.request + 16, 8)]⟩]

theorem unpack (e : Loaded load a) (c : Pushed a s 0 6) :
    ∃ t, Runs a (unpackLog (buffers a)) s t ∧ Unpacked a t ∧ At a t 34 := by
  obtain ⟨view,spill⟩ := c.saving.done
  have w0 := requestCell e.geometry 0 (by decide) (by decide)
  have connVal : s.mem.readSize .q (a.b.request+0) = BitVec.ofNat 64 a.input.q.conn :=
    (read_word _ _ w0.fit).trans (view.connWord a.input e.geometry)
  have w8 := requestCell e.geometry 8 (by decide) (by decide)
  have firstVal : s.mem.readSize .q (a.b.request+8) = BitVec.ofNat 64 a.input.q.first :=
    (read_word _ _ w8.fit).trans (view.firstWord a.input e.geometry)
  have w16 := requestCell e.geometry 16 (by decide) (by decide)
  have stopVal : s.mem.readSize .q (a.b.request+16) = BitVec.ofNat 64 a.input.q.stop :=
    (read_word _ _ w16.fit).trans (view.stopWord a.input e.geometry)
  have w24 := requestCell e.geometry 24 (by decide) (by decide)
  have kindVal : s.mem.readSize .q (a.b.request+24) = BitVec.ofNat 64 a.input.q.kind :=
    (read_word _ _ w24.fit).trans (view.kindWord a.input e.geometry)
  have state : s.regs.rdi = a.b.state := by rw [c.regs]; exact e.state
  have req : s.regs.rsi = a.b.request := by rw [c.regs]; exact e.request
  have data : s.regs.rdx = a.b.packet := by rw [c.regs]; exact e.packet
  have dest : s.regs.rcx = a.b.output := by rw [c.regs]; exact e.output
  have p4 := c.atPC
  let u5 := op4883ec58 s
  have r4 := site4 e p4
  have p5 : At a u5 10 := by
    refine ⟨?_,p4.live,p4.frame⟩
    change s.rip + 4 = _
    rw [p4.pc,BitVec.add_assoc]
    rfl
  let u6 := op4889fb u5
  have r5 := site5 e p5
  have p6 : At a u6 13 := by
    refine ⟨?_,p5.live,p5.frame⟩
    change u5.rip + 3 = _
    rw [p5.pc,BitVec.add_assoc]
    rfl
  let u7 := op4889d5 u6
  have r6 := site6 e p6
  have p7 : At a u7 16 := by
    refine ⟨?_,p6.live,p6.frame⟩
    change u6.rip + 3 = _
    rw [p6.pc,BitVec.add_assoc]
    rfl
  let u8 := op4989cc u7
  have r7 := site7 e p7
  have p8 : At a u8 19 := by
    refine ⟨?_,p7.live,p7.frame⟩
    change u7.rip + 3 = _
    rw [p7.pc,BitVec.add_assoc]
    rfl
  let u9 := op488b06 u8
  have r8 := site8 e p8
  have p9 : At a u9 22 := by
    refine ⟨?_,p8.live,p8.frame⟩
    change u8.rip + 3 = _
    rw [p8.pc,BitVec.add_assoc]
    rfl
  let u10 := op4c8b5608 u9
  have r9 := site9 e p9
  have p10 : At a u10 26 := by
    refine ⟨?_,p9.live,p9.frame⟩
    change u9.rip + 4 = _
    rw [p9.pc,BitVec.add_assoc]
    rfl
  let u11 := op4c8b6e18 u10
  have r10 := site10 e p10
  have p11 : At a u11 30 := by
    refine ⟨?_,p10.live,p10.frame⟩
    change u10.rip + 4 = _
    rw [p10.pc,BitVec.add_assoc]
    rfl
  let u12 := op488b7610 u11
  have r11 := site11 e p11
  have p12 : At a u12 34 := by
    refine ⟨?_,p11.live,p11.frame⟩
    change u11.rip + 4 = _
    rw [p11.pc,BitVec.add_assoc]
    rfl
  have run := r4.append (r5.append (r6.append (r7.append (r8.append (r9.append (r10.append (r11)))))))
  simp only [observe,p4.pc,p5.pc,p6.pc,p7.pc,p8.pc,p9.pc,p10.pc,p11.pc,List.cons_append,List.nil_append] at run
  refine ⟨u12,?_,⟨⟨c.atPC.frame,view,spill,c.atPC.live,c.ambient,
    congrArg (·.r14) c.regs,congrArg (·.r15) c.regs,?_⟩,state,data,dest,?_,?_,?_,?_⟩,p12⟩
  · have pa : u8.regs.rsi = (buffers a).request := req
    have pb : u9.regs.rsi = (buffers a).request := req
    have pc : u10.regs.rsi = (buffers a).request := req
    have pd : u11.regs.rsi = (buffers a).request := req
    simpa [unpackLog,Ea.addr,Ea.offset,Regs.get,pa,pb,pc,pd,Size.bytes] using run
  · change s.regs.rsp - 88 = _
    rw [c.sp]
    unfold frameBase
    bv_omega
  · change s.mem.readSize .q (s.regs.rsi+24) = _
    rw [req,kindVal]
  · change s.mem.readSize .q (s.regs.rsi+16) = _
    rw [req,stopVal]
  · change s.mem.readSize .q (s.regs.rsi+0) = _
    rw [req,connVal]
  · change s.mem.readSize .q (s.regs.rsi+8) = _
    rw [req,firstVal]

end Quic.FrameStream.X86_64
