import Proofs.QuicCryptoOutX86Push
import Proofs.QuicCryptoOutWords

namespace Quic.CryptoOut.X86_64

open X86
open Quic.Baseline Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def beginLog (p : Buffers) : List Event :=
  [⟨p.entry + 6, 4, []⟩,
   ⟨p.entry + 10, 3, []⟩,
   ⟨p.entry + 13, 3, []⟩,
   ⟨p.entry + 16, 3, [(.read, p.args,8)]⟩,
   ⟨p.entry + 19, 3, []⟩,
   ⟨p.entry + 22, 4, [(.read, p.args+8,8)]⟩,
   ⟨p.entry + 26, 3, []⟩,
   ⟨p.entry + 29, 4, [(.read, p.args+16,8)]⟩]

structure Base (a : Invocation os) (s : Cpu) (pc : Nat) : Prop where
  here : At a s pc
  sp : s.regs.rsp = frameBase a.b
  bank : Spill (saveBase a.b) (saved a) (bytes s.mem)
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial
  r14 : s.regs.r14 = a.initial.regs.r14
  r15 : s.regs.r15 = a.initial.regs.r15

structure Ready (a : Invocation os) (s : Cpu) (pc : Nat) : Prop extends Base a s pc where
  view : View a.b (bytes s.mem) (original a)
  state : s.regs.rbx = a.b.state
  msg : s.regs.r13 = a.b.msg
  slot : s.regs.r12 = a.b.state + BitVec.ofNat 64 a.x.request.slot
  tls : s.regs.rbp = a.b.state + BitVec.ofNat 64 a.x.request.transcript
  count : s.regs.rdx = BitVec.ofNat 64 a.x.request.count

theorem beginPath (e : Loaded load a) (c : Pushed a s 0 6) :
    ∃ t, Runs a (beginLog a.b) s t ∧ Ready a t 33 := by
  have h : Saving a.b (original a) (saveBase a.b) (saved a) 0 (saved a).length (bytes s.mem) := c.saving
  obtain ⟨seen,bank⟩ := h.done
  obtain ⟨_,w0,w1,w2⟩ := seen.inputs e.geometry e.input
  have arg0 : s.regs.rdi = a.b.state := by rw [c.regs];exact e.state
  have arg1 : s.regs.rsi = a.b.msg := by rw [c.regs];exact e.msg
  have arg2 : s.regs.rdx = a.b.args := by rw [c.regs];exact e.args
  have p := c.atPC
  have val0 : s.mem.readSize .q (a.b.args) = BitVec.ofNat 64 a.x.request.slot := (read_word _ _ w0.fit).trans w0.value
  have val1 : s.mem.readSize .q (a.b.args+8) = BitVec.ofNat 64 a.x.request.transcript := (read_word _ _ w1.fit).trans w1.value
  have val2 : s.mem.readSize .q (a.b.args+16) = BitVec.ofNat 64 a.x.request.count := (read_word _ _ w2.fit).trans w2.value
  let u5 := op4883ec28 s
  have r4 := site4 e p
  have p5 : At a u5 10 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u6 := op4889fb u5
  have r5 := site5 e p5
  have p6 : At a u6 13 := by
    refine ⟨?_,p5.live,p5.frame⟩
    change u5.rip + 3 = _
    rw [p5.pc,BitVec.add_assoc]
    rfl
  let u7 := op4989f5 u6
  have r6 := site6 e p6
  have p7 : At a u7 16 := by
    refine ⟨?_,p6.live,p6.frame⟩
    change u6.rip + 3 = _
    rw [p6.pc,BitVec.add_assoc]
    rfl
  let u8 := op4c8b22 u7
  have r7 := site7 e p7
  have p8 : At a u8 19 := by
    refine ⟨?_,p7.live,p7.frame⟩
    change u7.rip + 3 = _
    rw [p7.pc,BitVec.add_assoc]
    rfl
  let u9 := op4901dc u8
  have r8 := site8 e p8
  have p9 : At a u9 22 := by
    refine ⟨?_,p8.live,p8.frame⟩
    change u8.rip + 3 = _
    rw [p8.pc,BitVec.add_assoc]
    rfl
  let u10 := op488b6a08 u9
  have r9 := site9 e p9
  have p10 : At a u10 26 := by
    refine ⟨?_,p9.live,p9.frame⟩
    change u9.rip + 4 = _
    rw [p9.pc,BitVec.add_assoc]
    rfl
  let u11 := op4801dd u10
  have r10 := site10 e p10
  have p11 : At a u11 29 := by
    refine ⟨?_,p10.live,p10.frame⟩
    change u10.rip + 3 = _
    rw [p10.pc,BitVec.add_assoc]
    rfl
  let u12 := op488b5210 u11
  have r11 := site11 e p11
  have p12 : At a u12 33 := by
    refine ⟨?_,p11.live,p11.frame⟩
    change u11.rip + 4 = _
    rw [p11.pc,BitVec.add_assoc]
    rfl
  have run := r4.append (r5.append (r6.append (r7.append (r8.append (r9.append (r10.append (r11)))))))
  simp only [observe,p.pc,p5.pc,p6.pc,p7.pc,p8.pc,p9.pc,p10.pc,p11.pc,List.cons_append,List.nil_append] at run
  refine ⟨u12,?_,⟨p12,?_,bank,?_,by change s.regs.r14 = _;rw [c.regs],
    by change s.regs.r15 = _;rw [c.regs]⟩,seen,arg0,arg1,?_,?_,?_⟩
  · have a7 : u7.regs.rdx = a.b.args := arg2
    have a9 : u9.regs.rdx = a.b.args := arg2
    have a11 : u11.regs.rdx = a.b.args := arg2
    simp only [Ea.addr,Ea.offset,Regs.get,Size.bytes,a7,a9,a11,
      show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _,Bool.false_eq_true,if_false] at run
    exact run
  · change s.regs.rsp-40 = frameBase a.b
    rw [c.sp];unfold buffers frameBase;bv_omega
  · exact c.ambient
  · change s.mem.readSize .q (s.regs.rdx+0#64) + s.regs.rdi = _
    rw [arg0,arg2,BitVec.add_zero,val0,BitVec.add_comm]
  · change s.mem.readSize .q (s.regs.rdx+8) + s.regs.rdi = _
    rw [arg0,arg2,val1,BitVec.add_comm]
  · change s.mem.readSize .q (s.regs.rdx+16) = _
    rw [arg2,val2]

end Quic.CryptoOut.X86_64
