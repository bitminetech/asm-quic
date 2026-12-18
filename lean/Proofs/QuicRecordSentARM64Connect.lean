import Proofs.QuicRecordSentRequest
import Proofs.QuicRecordSentARM64Push

namespace Quic.RecordSent.ARM64

open Arm64
open Quic.Baseline Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

structure Control (a : Invocation os) (m : Bytes) (s : State) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes s.mem) m
  spill : Spill (saveBase (buffers a)) (saved a) (bytes s.mem)
  live : s.status = .Running
  vector : s.vregs = a.initial.vregs
  thread : s.tpidrEl0 = a.initial.tpidrEl0
  fpsr : s.fpsr = a.initial.fpsr
  reserved : s.regs.read 18 = a.initial.regs.read 18 ∧
    s.regs.read 25 = a.initial.regs.read 25 ∧
    s.regs.read 26 = a.initial.regs.read 26 ∧
    s.regs.read 27 = a.initial.regs.read 27 ∧
    s.regs.read 28 = a.initial.regs.read 28 ∧
    s.regs.read 31 = a.initial.regs.read 31
  sp : s.sp = frameBase (buffers a)
  state : reg s 19 = (buffers a).state
  request : reg s 20 = (buffers a).request
  conn : reg s 21 = a.b.conn a.x

variable {m : Bytes}

theorem Control.atPC (c : Control a m s) {off : Nat}
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 off) : At a s off :=
  ⟨pc,c.live,c.frame⟩

def connectLog (p : Buffers) : List Event :=
  [⟨p.entry + 20, 4, []⟩,
   ⟨p.entry + 24, 4, []⟩,
   ⟨p.entry + 28, 4, [(.read,p.request,8)]⟩,
   ⟨p.entry + 32, 4, []⟩,
   ⟨p.entry + 36, 4, []⟩,
   ⟨p.entry + 40, 4, []⟩,
   ⟨p.entry + 44, 4, []⟩]

theorem connect (e : Loaded load a) (c : Pushed a s 8 20) :
    ∃ t, Runs a (connectLog (buffers a)) s t ∧ Control a (original a) t ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 48 ∧
      reg t 0 = a.b.conn a.x ∧
      reg t 1 = a.b.conn a.x + 2216 ∧
      reg t 2 = frameBase a.b + 64 := by
  obtain ⟨view,spill⟩ := c.saving.done
  have input := e.geometry.zeroWord
  have fit : a.b.request.toNat + 8 ≤ 2^64 := subvalid e.geometry.event input.hit
  have read : wordAt (bytes s.mem) a.b.request = BitVec.ofNat 64 a.x.conn :=
    input.read e.geometry e.input (fun v h => view v (.inl h))
  have state : reg s 0 = (buffers a).state := Eq.trans (c.kept 0 (by decide)) e.state
  have req : reg s 1 = (buffers a).request := Eq.trans (c.kept 1 (by decide)) e.request
  have sp := c.sp
  have allow : s.mem.canRead (reg s 1 + 0) 8 = true := by
    rw [req,show (buffers a).request + 0 = (buffers a).request by bv_omega]
    exact Framed.read e c.atPC.frame _ _ (.inl input.hit)
  have p5 := c.atPC
  let u6 := opaa0003f3 s
  have r5 := site5 e p5
  have p6 : At a u6 24 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change s.pc + 4 = _
    rw [p5.pc,BitVec.add_assoc]
    rfl
  let u7 := opaa0103f4 u6
  have r6 := site6 e p6
  have p7 : At a u7 28 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change u6.pc + 4 = _
    rw [p6.pc,BitVec.add_assoc]
    rfl
  let u8 := opf9400289 u7
  have r7 := site7 e p7 allow
  have p8 : At a u8 32 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change u7.pc + 4 = _
    rw [p7.pc,BitVec.add_assoc]
    rfl
  let u9 := op8b090275 u8
  have r8 := site8 e p8
  have p9 : At a u9 36 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change u8.pc + 4 = _
    rw [p8.pc,BitVec.add_assoc]
    rfl
  let u10 := opaa1503e0 u9
  have r9 := site9 e p9
  have p10 : At a u10 40 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change u9.pc + 4 = _
    rw [p9.pc,BitVec.add_assoc]
    rfl
  let u11 := op9122a2a1 u10
  have r10 := site10 e p10
  have p11 : At a u11 44 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change u10.pc + 4 = _
    rw [p10.pc,BitVec.add_assoc]
    rfl
  let u12 := op910103e2 u11
  have r11 := site11 e p11
  have p12 : At a u12 48 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change u11.pc + 4 = _
    rw [p11.pc,BitVec.add_assoc]
    rfl
  have conn : reg u9 21 = a.b.conn a.x := by
    change reg s 0 + s.mem.read64 (reg s 1 + 0) = _
    rw [state,req,show (buffers a).request + 0 = (buffers a).request by bv_omega,read_word _ _ fit,read]
    rfl
  have addr : reg u7 20 = (buffers a).request := req
  refine ⟨u12,?_,⟨p12.frame,view,spill,p12.live,c.vector,c.thread,c.fpsr,
      ⟨c.kept 18 (by decide),c.kept 25 (by decide),c.kept 26 (by decide),c.kept 27 (by decide),c.kept 28 (by decide),c.kept 31 (by decide)⟩,
      sp,state,req,conn⟩,p12.pc,conn,congrArg (· + 2216) conn,congrArg (· + 64) sp⟩
  have run := ((((((r5.append r6).append r7).append r8).append r9).append r10).append r11)
  simp only [observe,addr,List.cons_append,List.nil_append] at run
  exact run

end Quic.RecordSent.ARM64
