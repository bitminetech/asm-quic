import Proofs.QuicOnLossTimerARM64Push
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.ARM64

open Arm64
open Quic.Baseline Quic.OnLossTimer.Registered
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
   ⟨p.entry + 24, 4, [(.read, p.request,8)]⟩,
   ⟨p.entry + 28, 4, []⟩,
   ⟨p.entry + 32, 4, []⟩,
   ⟨p.entry + 36, 4, []⟩]

structure Base (a : Invocation os) (s : State) (pc : Nat) : Prop where
  here : At a s pc
  sp : s.sp = frameBase a.b
  bank : Spill (saveBase a.b) (saved a) (bytes s.mem)
  vector : s.vregs = a.initial.vregs
  thread : s.tpidrEl0 = a.initial.tpidrEl0
  fpsr : s.fpsr = a.initial.fpsr
  reserved : s.regs.read 18 = a.initial.regs.read 18 ∧ reg s 31 = reg a.initial 31
  x25 : reg s 25 = reg a.initial 25
  x26 : reg s 26 = reg a.initial 26
  x27 : reg s 27 = reg a.initial 27
  x28 : reg s 28 = reg a.initial 28

structure Ready (a : Invocation os) (s : State) (pc : Nat) : Prop extends Base a s pc where
  view : View a.b (bytes s.mem) (original a)
  state : reg s 24 = a.b.state
  conn : reg s 19 = a.b.connection

structure Started (a : Invocation os) (s : State) : Prop extends Ready a s 40 where
  minimum : reg s 21 = (-1)
  index : reg s 20 = 0

theorem beginPath (e : Loaded load a) (c : Pushed a s 8 20)
    (input : readLE (original a) a.b.request.toNat 8 = a.b.conn) :
    ∃ t, Runs a (beginLog a.b) s t ∧ Started a t := by
  have h : Saving a.b (original a) (saveBase a.b) (saved a) 0 (saved a).length (bytes s.mem) := c.saving
  obtain ⟨seen,bank⟩ := h.done
  have w := seen.request e.geometry input
  have arg0 : reg s 0 = a.b.state := (c.kept 0 (by decide)).trans e.state
  have arg1 : reg s 1 = a.b.request := (c.kept 1 (by decide)).trans e.request
  have p := c.atPC
  have value : s.mem.read64 a.b.request = BitVec.ofNat 64 a.b.conn :=
    (read_word _ _ w.fit).trans w.value
  let u6 := opaa0003f8 s
  have r5 := site5 e p
  have p6 : At a u6 24 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u7 := opf9400033 u6
  have r6 := site6 e p6 (by change s.mem.canRead (reg s 1) 8 = true;rw [arg1];exact p.frame.read e _ _ w.scope)
  have p7 : At a u7 28 := by
    refine ⟨?_,p6.live,p6.frame⟩
    change u6.pc + 4 = _
    rw [p6.pc,BitVec.add_assoc]
    rfl
  let u8 := op8b130313 u7
  have r7 := site7 e p7
  have p8 : At a u8 32 := by
    refine ⟨?_,p7.live,p7.frame⟩
    change u7.pc + 4 = _
    rw [p7.pc,BitVec.add_assoc]
    rfl
  let u9 := op92800015 u8
  have r8 := site8 e p8
  have p9 : At a u9 36 := by
    refine ⟨?_,p8.live,p8.frame⟩
    change u8.pc + 4 = _
    rw [p8.pc,BitVec.add_assoc]
    rfl
  let u10 := opd2800014 u9
  have r9 := site9 e p9
  have p10 : At a u10 40 := by
    refine ⟨?_,p9.live,p9.frame⟩
    change u9.pc + 4 = _
    rw [p9.pc,BitVec.add_assoc]
    rfl
  have run := r5.append (r6.append (r7.append (r8.append (r9))))
  refine ⟨u10,?_,⟨⟨⟨p10,c.sp,bank,c.vector,c.thread,c.fpsr,
    ⟨c.kept 18 (by decide),rfl⟩,c.kept 25 (by decide),c.kept 26 (by decide),
    c.kept 27 (by decide),c.kept 28 (by decide)⟩,seen,arg0,?_⟩,rfl,rfl⟩⟩
  · have a6 : reg u6 1 = a.b.request := arg1
    simp only [observe,a6,List.cons_append,List.nil_append] at run
    exact run
  · change reg s 0 + s.mem.read64 (reg s 1) = _
    rw [arg0,arg1,value]
    rfl

end Quic.OnLossTimer.ARM64
