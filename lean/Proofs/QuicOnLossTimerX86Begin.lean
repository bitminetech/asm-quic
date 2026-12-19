import Proofs.QuicOnLossTimerX86Push
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def beginLog (p : Buffers) : List Event :=
  [⟨p.entry + 10, 4, []⟩,
   ⟨p.entry + 14, 3, []⟩,
   ⟨p.entry + 17, 3, [(.read, p.request,8)]⟩,
   ⟨p.entry + 20, 3, []⟩,
   ⟨p.entry + 23, 4, []⟩,
   ⟨p.entry + 27, 2, []⟩]

structure Base (a : Invocation os) (s : Cpu) (pc : Nat) : Prop where
  here : At a s pc
  sp : s.regs.rsp = frameBase a.b
  bank : Spill (saveBase a.b) (saved a) (bytes s.mem)
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial

structure Ready (a : Invocation os) (s : Cpu) (pc : Nat) : Prop extends Base a s pc where
  view : View a.b (bytes s.mem) (original a)
  state : s.regs.r15 = a.b.state
  conn : s.regs.rbx = a.b.connection

structure Started (a : Invocation os) (s : Cpu) : Prop extends Ready a s 29 where
  minimum : s.regs.r12 = (-1)
  index : s.regs.rbp = 0

theorem beginPath (e : Loaded load a) (c : Pushed a s 0 10)
    (input : readLE (original a) a.b.request.toNat 8 = a.b.conn) :
    ∃ t, Runs a (beginLog a.b) s t ∧ Started a t := by
  have h : Saving a.b (original a) (saveBase a.b) (saved a) 0 (saved a).length (bytes s.mem) := c.saving
  obtain ⟨seen,bank⟩ := h.done
  have w := seen.request e.geometry input
  have arg0 : s.regs.rdi = a.b.state := by rw [c.regs];exact e.state
  have arg1 : s.regs.rsi = a.b.request := by rw [c.regs];exact e.request
  have p := c.atPC
  have value : s.mem.readSize .q a.b.request = BitVec.ofNat 64 a.b.conn :=
    (read_word _ _ w.fit).trans w.value
  let u7 := op4883ec48 s
  have r6 := site6 e p
  have p7 : At a u7 14 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u8 := op4989ff u7
  have r7 := site7 e p7
  have p8 : At a u8 17 := by
    refine ⟨?_,p7.live,p7.frame⟩
    change u7.rip + 3 = _
    rw [p7.pc,BitVec.add_assoc]
    rfl
  let u9 := op488b1e u8
  have r8 := site8 e p8
  have p9 : At a u9 20 := by
    refine ⟨?_,p8.live,p8.frame⟩
    change u8.rip + 3 = _
    rw [p8.pc,BitVec.add_assoc]
    rfl
  let u10 := op4c01fb u9
  have r9 := site9 e p9
  have p10 : At a u10 23 := by
    refine ⟨?_,p9.live,p9.frame⟩
    change u9.rip + 3 = _
    rw [p9.pc,BitVec.add_assoc]
    rfl
  let u11 := op4983ccff u10
  have r10 := site10 e p10
  have p11 : At a u11 27 := by
    refine ⟨?_,p10.live,p10.frame⟩
    change u10.rip + 4 = _
    rw [p10.pc,BitVec.add_assoc]
    rfl
  let u12 := op31ed u11
  have r11 := site11 e p11
  have p12 : At a u12 29 := by
    refine ⟨?_,p11.live,p11.frame⟩
    change u11.rip + 2 = _
    rw [p11.pc,BitVec.add_assoc]
    rfl
  have run := r6.append (r7.append (r8.append (r9.append (r10.append (r11)))))
  simp only [observe,p.pc,p7.pc,p8.pc,p9.pc,p10.pc,p11.pc,List.cons_append,List.nil_append] at run
  refine ⟨u12,?_,⟨⟨⟨p12,?_,bank,?_⟩,seen,arg0,?_⟩,?_,rfl⟩⟩
  · have a8 : u8.regs.rsi = a.b.request := arg1
    simp only [Ea.addr,Ea.offset,Regs.get,Size.bytes,a8,
      show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _,Bool.false_eq_true,if_false] at run
    exact run
  · change s.regs.rsp-72 = frameBase a.b
    rw [c.sp];unfold buffers frameBase;bv_omega
  · exact c.ambient
  · change s.mem.readSize .q (s.regs.rsi+0#64) + s.regs.rdi = _
    rw [arg0,arg1,BitVec.add_zero,value,BitVec.add_comm]
    rfl
  · change (s.regs.r12 ||| (-1#64)) = _
    change (s.regs.r12 ||| BitVec.allOnes 64) = BitVec.allOnes 64
    exact BitVec.or_allOnes

end Quic.OnLossTimer.X86_64
