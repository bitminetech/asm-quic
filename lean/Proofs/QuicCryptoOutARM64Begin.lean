import Proofs.QuicCryptoOutARM64Push
import Proofs.QuicCryptoOutWords

namespace Quic.CryptoOut.ARM64

open Arm64
open Quic.Baseline Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def beginLog (p : Buffers) : List Event :=
  [⟨p.entry + 20, 4, []⟩,
   ⟨p.entry + 24, 4, []⟩,
   ⟨p.entry + 28, 4, [(.read, p.args,8)]⟩,
   ⟨p.entry + 32, 4, []⟩,
   ⟨p.entry + 36, 4, [(.read, p.args+8,8)]⟩,
   ⟨p.entry + 40, 4, []⟩,
   ⟨p.entry + 44, 4, [(.read, p.args+16,8)]⟩]

structure Base (a : Invocation os) (s : State) (pc : Nat) : Prop where
  here : At a s pc
  sp : s.sp = frameBase a.b
  bank : Spill (saveBase a.b) (saved a) (bytes s.mem)
  vector : s.vregs = a.initial.vregs
  thread : s.tpidrEl0 = a.initial.tpidrEl0
  fpsr : s.fpsr = a.initial.fpsr
  reserved : s.regs.read 18 = a.initial.regs.read 18 ∧
    reg s 31 = reg a.initial 31
  x25 : reg s 25 = reg a.initial 25
  x26 : reg s 26 = reg a.initial 26
  x27 : reg s 27 = reg a.initial 27
  x28 : reg s 28 = reg a.initial 28

structure Ready (a : Invocation os) (s : State) (pc : Nat) : Prop extends Base a s pc where
  view : View a.b (bytes s.mem) (original a)
  state : reg s 19 = a.b.state
  msg : reg s 22 = a.b.msg
  slot : reg s 21 = a.b.state + BitVec.ofNat 64 a.x.request.slot
  tls : reg s 20 = a.b.state + BitVec.ofNat 64 a.x.request.transcript
  count : reg s 23 = BitVec.ofNat 64 a.x.request.count

theorem beginPath (e : Loaded load a) (c : Pushed a s 8 20) :
    ∃ t, Runs a (beginLog a.b) s t ∧ Ready a t 48 := by
  have h : Saving a.b (original a) (saveBase a.b) (saved a) 0 (saved a).length (bytes s.mem) := c.saving
  obtain ⟨seen,bank⟩ := h.done
  obtain ⟨_,w0,w1,w2⟩ := seen.inputs e.geometry e.input
  have arg0 : reg s 0 = a.b.state := (c.kept 0 (by decide)).trans e.state
  have arg1 : reg s 1 = a.b.msg := (c.kept 1 (by decide)).trans e.msg
  have arg2 : reg s 2 = a.b.args := (c.kept 2 (by decide)).trans e.args
  have p := c.atPC
  have val0 : s.mem.read64 (a.b.args) = BitVec.ofNat 64 a.x.request.slot := (read_word _ _ w0.fit).trans w0.value
  have val1 : s.mem.read64 (a.b.args+8) = BitVec.ofNat 64 a.x.request.transcript := (read_word _ _ w1.fit).trans w1.value
  have val2 : s.mem.read64 (a.b.args+16) = BitVec.ofNat 64 a.x.request.count := (read_word _ _ w2.fit).trans w2.value
  let u6 := opaa0003f3 s
  have r5 := site5 e p
  have p6 : At a u6 24 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u7 := opaa0103f6 u6
  have r6 := site6 e p6
  have p7 : At a u7 28 := by
    refine ⟨?_,p6.live,p6.frame⟩
    change u6.pc + 4 = _
    rw [p6.pc,BitVec.add_assoc]
    rfl
  let u8 := opf9400055 u7
  have r7 := site7 e p7 (by change s.mem.canRead (reg s 2) 8 = true;rw [arg2];exact p.frame.read e _ _ w0.scope)
  have p8 : At a u8 32 := by
    refine ⟨?_,p7.live,p7.frame⟩
    change u7.pc + 4 = _
    rw [p7.pc,BitVec.add_assoc]
    rfl
  let u9 := op8b150275 u8
  have r8 := site8 e p8
  have p9 : At a u9 36 := by
    refine ⟨?_,p8.live,p8.frame⟩
    change u8.pc + 4 = _
    rw [p8.pc,BitVec.add_assoc]
    rfl
  let u10 := opf9400454 u9
  have r9 := site9 e p9 (by change s.mem.canRead (reg s 2+8) 8 = true;rw [arg2];exact p.frame.read e _ _ w1.scope)
  have p10 : At a u10 40 := by
    refine ⟨?_,p9.live,p9.frame⟩
    change u9.pc + 4 = _
    rw [p9.pc,BitVec.add_assoc]
    rfl
  let u11 := op8b140274 u10
  have r10 := site10 e p10
  have p11 : At a u11 44 := by
    refine ⟨?_,p10.live,p10.frame⟩
    change u10.pc + 4 = _
    rw [p10.pc,BitVec.add_assoc]
    rfl
  let u12 := opf9400857 u11
  have r11 := site11 e p11 (by change s.mem.canRead (reg s 2+16) 8 = true;rw [arg2];exact p.frame.read e _ _ w2.scope)
  have p12 : At a u12 48 := by
    refine ⟨?_,p11.live,p11.frame⟩
    change u11.pc + 4 = _
    rw [p11.pc,BitVec.add_assoc]
    rfl
  have run := r5.append (r6.append (r7.append (r8.append (r9.append (r10.append (r11))))))
  refine ⟨u12,?_,⟨p12,c.sp,bank,c.vector,c.thread,c.fpsr,
    ⟨c.kept 18 (by decide),rfl⟩,c.kept 25 (by decide),c.kept 26 (by decide),
    c.kept 27 (by decide),c.kept 28 (by decide)⟩,seen,arg0,arg1,?_,?_,?_⟩
  · have a7 : reg u7 2 = a.b.args := arg2
    have a9 : reg u9 2 = a.b.args := arg2
    have a11 : reg u11 2 = a.b.args := arg2
    simp only [observe,a7,a9,a11,List.cons_append,List.nil_append] at run
    exact run
  · change reg s 0 + s.mem.read64 (reg s 2) = _
    rw [arg0,arg2,val0]
  · change reg s 0 + s.mem.read64 (reg s 2+8) = _
    rw [arg0,arg2,val1]
  · change s.mem.read64 (reg s 2+16) = _
    rw [arg2,val2]

end Quic.CryptoOut.ARM64
