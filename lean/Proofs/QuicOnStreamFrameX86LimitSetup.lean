import Proofs.QuicOnStreamFrameLocal
import Proofs.QuicOnStreamFrameX86Guard
import Proofs.QuicOnStreamFrameLimitWords


namespace Quic.OnStreamFrame.X86_64

open X86
open Quic.Baseline Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

theorem limit_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 126 + 5 + (-291) = (buffers a).limitsEntry := by
  have h := call_target e e.link.limits (-160) (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc,BitVec.add_assoc]
  exact h.trans e.located.limits.symm

theorem limit_canonical (e : Loaded load a) : canonical a.b.limitsEntry = true := by
  exact (e.executable _ ⟨body os.profile a.b .limits,
    List.getElem_mem _, body_entry os.profile a.b .limits⟩).2

theorem Framed.requestSame (e : Loaded load a) (f : Framed a s) :
    InputSame a.b (bytes s.mem) (original a) :=
  fun v h => f.outside v (e.geometry.eventProtected h)

structure Limiting (a : Invocation os) (m : Bytes) (s : Cpu) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes s.mem) m
  spill : Spill (saveBase (buffers a)) (saved a) (bytes s.mem)
  live : s.ms = none
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial
  sp : s.regs.rsp = a.b.childSP os.profile
  state : s.regs.r15 = a.b.state
  output : s.regs.r14 = a.b.output
  inputAddr : s.regs.r12 = a.b.request
  payload : s.regs.r13 = a.b.data
  stop : s.regs.rbx = Registered.stop a.input
  pc : s.rip = a.b.limitsEntry
  link : s.mem.readSize .q s.regs.rsp = a.b.limitsResume os.profile
  slot : s.regs.rdi = pointer a.input
  owner : s.regs.rsi = connection a.input
  receive : s.regs.rdx = a.b.limitArgs os.profile
  dest : s.regs.rcx = a.b.output
  offsetWord : wordAt (bytes s.mem) (a.b.output+8) = wordAt m (a.b.output+8)
  ptr : s.regs.rbp = pointer a.input
  staged : Staged a.input os.profile (bytes s.mem)

end Quic.OnStreamFrame.X86_64
