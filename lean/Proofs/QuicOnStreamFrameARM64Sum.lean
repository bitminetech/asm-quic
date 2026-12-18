import Proofs.QuicOnStreamFrameARM64Arithmetic

namespace Quic.OnStreamFrame.ARM64

open Arm64
open Quic.Baseline Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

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
  sp : s.sp = frameBase (buffers a)

variable {m : Bytes}

theorem Epilogue.atPC (c : Epilogue a m s) {off : Nat}
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 off) : At a s off :=
  ⟨pc,c.live,c.frame⟩

structure Prepared (a : Invocation os) (s : State) : Prop where
  base : Epilogue a (original a) s
  state : reg s 19 = a.b.state
  output : reg s 22 = a.b.output
  inputAddr : reg s 20 = a.b.request
  payload : reg s 21 = a.b.data
  offset : reg s 23 = first a.input
  stop : reg s 24 = Registered.stop a.input
  arg : reg s 0 = a.b.state
  req : reg s 1 = a.b.request

def sumLog (p : Buffers) : List Event :=
  [⟨p.entry + 28, 4, []⟩,
   ⟨p.entry + 32, 4, []⟩,
   ⟨p.entry + 36, 4, []⟩,
   ⟨p.entry + 40, 4, []⟩,
   ⟨p.entry + 44, 4, [(.read, p.request + 16, 16)]⟩,
   ⟨p.entry + 48, 4, []⟩]

theorem sum (e : Loaded load a) (c : Pushed a s 12 28) :
    ∃ t, Runs a (sumLog (buffers a)) s t ∧ Prepared a t ∧ At a t 52 ∧
      ConditionHolds .CS t.pstate = decide (2^64 ≤ a.input.size.stop) := by
  obtain ⟨view,spill⟩ := c.saving.done
  have lo := requestCell e.geometry 16 (by decide) (by decide)
  have hi := requestCell e.geometry 24 (by decide) (by decide)
  have pos : s.mem.read64 (a.b.request+16) = first a.input :=
    (read_word _ _ lo.fit).trans (firstRead a.input view e.geometry)
  have len : s.mem.read64 (a.b.request+24) = count a.input :=
    (read_word _ _ hi.fit).trans (countRead a.input view e.geometry)
  have state : reg s 0 = a.b.state := (c.kept 0 (by decide)).trans e.state
  have req : reg s 1 = a.b.request := (c.kept 1 (by decide)).trans e.request
  have data : reg s 2 = a.b.data := (c.kept 2 (by decide)).trans e.data
  have dest : reg s 3 = a.b.output := (c.kept 3 (by decide)).trans e.output
  have p7 := c.atPC
  have load1 := c.atPC.frame.read e _ _ (.inl lo.hit)
  have load2 := c.atPC.frame.read e _ _ (.inl hi.hit)
  have span : a.b.request+16+8 = a.b.request+24 := by rw [BitVec.add_assoc]; rfl
  let u8 := opaa0003f3 s
  have r7 := site7 e p7
  have p8 : At a u8 32 := by
    refine ⟨?_,p7.live,p7.frame⟩
    change s.pc + 4 = _
    rw [p7.pc,BitVec.add_assoc]
    rfl
  let u9 := opaa0103f4 u8
  have r8 := site8 e p8
  have p9 : At a u9 36 := by
    refine ⟨?_,p8.live,p8.frame⟩
    change u8.pc + 4 = _
    rw [p8.pc,BitVec.add_assoc]
    rfl
  let u10 := opaa0203f5 u9
  have r9 := site9 e p9
  have p10 : At a u10 40 := by
    refine ⟨?_,p9.live,p9.frame⟩
    change u9.pc + 4 = _
    rw [p9.pc,BitVec.add_assoc]
    rfl
  let u11 := opaa0303f6 u10
  have r10 := site10 e p10
  have p11 : At a u11 44 := by
    refine ⟨?_,p10.live,p10.frame⟩
    change u10.pc + 4 = _
    rw [p10.pc,BitVec.add_assoc]
    rfl
  let u12 := opa9412697 u11
  have r11 := site11 e p11 (by change s.mem.canRead (reg s 1+16) 8 = true; rw [req]; exact load1)
    (by change s.mem.canRead (reg s 1+16+8) 8 = true; rw [req,span]; exact load2)
  have p12 : At a u12 48 := by
    refine ⟨?_,p11.live,p11.frame⟩
    change u11.pc + 4 = _
    rw [p11.pc,BitVec.add_assoc]
    rfl
  let u13 := opab0902f8 u12
  have r12 := site12 e p12
  have p13 : At a u13 52 := by
    refine ⟨?_,p12.live,p12.frame⟩
    change u12.pc + 4 = _
    rw [p12.pc,BitVec.add_assoc]
    rfl
  have run := r7.append (r8.append (r9.append (r10.append (r11.append (r12)))))
  have start : reg u12 23 = first a.input := by
    change s.mem.read64 (reg s 1+16) = _
    rw [req,pos]
  have n : reg u12 9 = count a.input := by
    change s.mem.read64 (reg s 1+16+8) = _
    rw [req,span,len]
  refine ⟨u13,?_,⟨⟨c.atPC.frame,view,spill,c.atPC.live,c.vector,c.thread,c.fpsr,
    ⟨c.kept 18 (by decide),rfl⟩,c.sp⟩,state,dest,req,data,start,?_,state,req⟩,p13,?_⟩
  · have ptr : reg u11 20 = (buffers a).request := req
    simp only [observe,ptr,List.cons_append,List.nil_append] at run
    exact run
  · change (AddWithCarry64 (reg u12 23) (reg u12 9) false).1 = _
    rw [addWord,start,n,stopEq]
  · change (AddWithCarry64 (reg u12 23) (reg u12 9) false).2.c = _
    rw [addCarry,start,n,firstNat,countNat]
    rfl

end Quic.OnStreamFrame.ARM64
