import Proofs.QuicFrameStreamRequest
import Proofs.QuicFrameStreamARM64Push

namespace Quic.FrameStream.ARM64

open Arm64
open Quic.Baseline Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

structure Epilogue (a : Invocation os) (m : Bytes) (s : State) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes s.mem) m
  spill : Spill (saveBase (buffers a)) (saved a) (bytes s.mem)
  live : s.status = .Running
  vector : s.vregs = a.initial.vregs
  thread : s.tpidrEl0 = a.initial.tpidrEl0
  fpsr : s.fpsr = a.initial.fpsr
  reserved : s.regs.read 18 = a.initial.regs.read 18 ∧
    reg s 31 = reg a.initial 31
  x25 : reg s 25 = reg a.initial 25
  x26 : reg s 26 = reg a.initial 26
  x27 : reg s 27 = reg a.initial 27
  x28 : reg s 28 = reg a.initial 28
  sp : s.sp = frameBase (buffers a)

variable {m : Bytes}

theorem Epilogue.atPC (c : Epilogue a m s) {off : Nat}
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 off) : At a s off :=
  ⟨pc,c.live,c.frame⟩

structure Unpacked (a : Invocation os) (s : State) : Prop where
  base : Epilogue a (original a) s
  state : reg s 19 = a.b.state
  packet : reg s 20 = a.b.packet
  output : reg s 21 = a.b.output
  kind : reg s 22 = BitVec.ofNat 64 a.input.q.kind
  stop : reg s 1 = BitVec.ofNat 64 a.input.q.stop
  conn : reg s 8 = BitVec.ofNat 64 a.input.q.conn
  first : reg s 9 = BitVec.ofNat 64 a.input.q.first

def unpackLog (p : Buffers) : List Event :=
  [⟨p.entry + 20, 4, []⟩,
   ⟨p.entry + 24, 4, []⟩,
   ⟨p.entry + 28, 4, []⟩,
   ⟨p.entry + 32, 4, [(.read, p.request, 16)]⟩,
   ⟨p.entry + 36, 4, [(.read, p.request + 16, 16)]⟩]

theorem unpack (e : Loaded load a) (c : Pushed a s 8 20) :
    ∃ t, Runs a (unpackLog (buffers a)) s t ∧ Unpacked a t ∧ At a t 40 := by
  obtain ⟨view,spill⟩ := c.saving.done
  have w0 := requestCell e.geometry 0 (by decide) (by decide)
  have connVal : s.mem.read64 (a.b.request+0) = BitVec.ofNat 64 a.input.q.conn :=
    (read_word _ _ w0.fit).trans (view.connWord a.input e.geometry)
  have w8 := requestCell e.geometry 8 (by decide) (by decide)
  have firstVal : s.mem.read64 (a.b.request+8) = BitVec.ofNat 64 a.input.q.first :=
    (read_word _ _ w8.fit).trans (view.firstWord a.input e.geometry)
  have w16 := requestCell e.geometry 16 (by decide) (by decide)
  have stopVal : s.mem.read64 (a.b.request+16) = BitVec.ofNat 64 a.input.q.stop :=
    (read_word _ _ w16.fit).trans (view.stopWord a.input e.geometry)
  have w24 := requestCell e.geometry 24 (by decide) (by decide)
  have kindVal : s.mem.read64 (a.b.request+24) = BitVec.ofNat 64 a.input.q.kind :=
    (read_word _ _ w24.fit).trans (view.kindWord a.input e.geometry)
  have state : reg s 0 = a.b.state := (c.kept 0 (by decide)).trans e.state
  have req : reg s 1 = a.b.request := (c.kept 1 (by decide)).trans e.request
  have data : reg s 2 = a.b.packet := (c.kept 2 (by decide)).trans e.packet
  have dest : reg s 3 = a.b.output := (c.kept 3 (by decide)).trans e.output
  have p5 := c.atPC
  have span : a.b.request+16+8 = a.b.request+24 := by rw [BitVec.add_assoc]; rfl
  have load0 := c.atPC.frame.read e _ _ (.inl w0.hit)
  have load8 := c.atPC.frame.read e _ _ (.inl w8.hit)
  have load16 := c.atPC.frame.read e _ _ (.inl w16.hit)
  have load24 := c.atPC.frame.read e _ _ (.inl w24.hit)
  change s.mem.canRead (a.b.request+0) 8 = true at load0
  have z : a.b.request + 0 = a.b.request := BitVec.add_zero _
  rw [z] at load0 connVal
  let u6 := opaa0003f3 s
  have r5 := site5 e p5
  have p6 : At a u6 24 := by
    refine ⟨?_,p5.live,p5.frame⟩
    change s.pc + 4 = _
    rw [p5.pc,BitVec.add_assoc]
    rfl
  let u7 := opaa0203f4 u6
  have r6 := site6 e p6
  have p7 : At a u7 28 := by
    refine ⟨?_,p6.live,p6.frame⟩
    change u6.pc + 4 = _
    rw [p6.pc,BitVec.add_assoc]
    rfl
  let u8 := opaa0303f5 u7
  have r7 := site7 e p7
  have p8 : At a u8 32 := by
    refine ⟨?_,p7.live,p7.frame⟩
    change u7.pc + 4 = _
    rw [p7.pc,BitVec.add_assoc]
    rfl
  let u9 := opa9402428 u8
  have r8 := site8 e p8 (by change s.mem.canRead (reg s 1) 8 = true; rw [req]; exact load0) (by change s.mem.canRead (reg s 1+8) 8 = true; rw [req]; exact load8)
  have p9 : At a u9 36 := by
    refine ⟨?_,p8.live,p8.frame⟩
    change u8.pc + 4 = _
    rw [p8.pc,BitVec.add_assoc]
    rfl
  let u10 := opa9415821 u9
  have r9 := site9 e p9 (by change s.mem.canRead (reg s 1+16) 8 = true; rw [req]; exact load16) (by change s.mem.canRead (reg s 1+16+8) 8 = true; rw [req,span]; exact load24)
  have p10 : At a u10 40 := by
    refine ⟨?_,p9.live,p9.frame⟩
    change u9.pc + 4 = _
    rw [p9.pc,BitVec.add_assoc]
    rfl
  have run := r5.append (r6.append (r7.append (r8.append (r9))))
  refine ⟨u10,?_,⟨⟨c.atPC.frame,view,spill,c.atPC.live,c.vector,c.thread,c.fpsr,
    ⟨c.kept 18 (by decide),rfl⟩,c.kept 25 (by decide),c.kept 26 (by decide),
    c.kept 27 (by decide),c.kept 28 (by decide),c.sp⟩,state,data,dest,?_,?_,?_,?_⟩,p10⟩
  · have pa : reg u8 1 = (buffers a).request := req
    have pb : reg u9 1 = (buffers a).request := req
    simpa only [unpackLog,observe,pa,pb,BitVec.add_zero,List.cons_append,List.nil_append] using run
  · change s.mem.read64 (reg s 1+16+8) = _
    rw [req,span,kindVal]
  · change s.mem.read64 (reg s 1+16) = _
    rw [req,stopVal]
  · change s.mem.read64 (reg s 1) = _
    rw [req,connVal]
  · change s.mem.read64 (reg s 1+8) = _
    rw [req,firstVal]

end Quic.FrameStream.ARM64
