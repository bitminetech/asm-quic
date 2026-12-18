import Proofs.QuicOnStreamWriteX86Enqueue
import Proofs.QuicOnStreamWriteQueueFields

namespace Quic.OnStreamWrite.X86_64

open X86
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

theorem empty_pc (e : Loaded load a) : canonical (a.b.entry + 231) = true :=
  (e.executable _ ⟨a.b.code os.profile,by simp [Buffers.images],
    e.geometry.site (d := 231) (by rw [size];decide)⟩).2

theorem join_pc (e : Loaded load a) : canonical (a.b.entry + 243) = true :=
  (e.executable _ ⟨a.b.code os.profile,by simp [Buffers.images],
    e.geometry.site (d := 243) (by rw [size];decide)⟩).2

def inspectLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 215, 4, [(.read,streamPtr p x + 80,8)]⟩,
   ⟨p.entry + 219, 3, []⟩,
   ⟨p.entry + 222, 2, []⟩]

theorem inspect_scope (e : Loaded load a) (q : QueueFields a.b a.x) :
    Scoped os.profile a.b (inspectLog a.b a.x) := by
  have size : (a.b.code os.profile).size = 290 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 215) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inl q.tail.hit)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 219) (w := 3) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 222) (w := 2) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem inspect_tail (e : Loaded load a) (q : QueueFields a.b a.x)
    (c : Control a (copyArena a) s) (live : Active a s) (off : s.regs.r12 = BitVec.ofNat 64 a.x.chunk)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 215) :
    ∃ t, Runs a (inspectLog a.b a.x) s t ∧ Control a (copyArena a) t ∧ t.mem = s.mem ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 (if BitVec.ofNat 64 a.x.tail = 0 then 231 else 224) ∧
      t.regs.rax = BitVec.ofNat 64 a.x.tail ∧ t.regs.r12 = BitVec.ofNat 64 a.x.chunk ∧
      t.regs.rbp = streamPtr a.b a.x ∧ t.regs.rbx = BitVec.ofNat 64 a.x.count := by
  have read := q.tail.read e.geometry (orig := original a) (r := a.x.copied) c.view
  rw [q.readTail] at read
  have fit := q.tail.fit e.geometry
  have p51 := c.atPC (off := 215) pc
  let u52 := op488b4550 s
  have r51 := site51 e p51
  have p52 : At a u52 219 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 4 = _
    rw [p51.pc,BitVec.add_assoc]
    rfl
  let u53 := op4885c0 u52
  have r52 := site52 e p52
  have p53 : At a u53 222 := by
    refine ⟨?_,c.live,c.frame⟩
    change u52.rip + 3 = _
    rw [p52.pc,BitVec.add_assoc]
    rfl
  have r53 := site53 e p53
  have value : u52.regs.rax = BitVec.ofNat 64 a.x.tail := by
    change s.mem.readSize .q (s.regs.rbp+80) = _
    rw [live.ptr,read_word _ _ fit]; exact read
  have bit : Cc.e.eval u53.flags = decide (BitVec.ofNat 64 a.x.tail = 0) := by
    change Cc.e.eval (Flags.logic .q u52.regs.rax u52.undefBit.1 u52.flags) = _
    rw [value,Quic.RxLimits.X86_64.logic_e]
  have path := ((r51.append r52).append r53)
  let dest := if BitVec.ofNat 64 a.x.tail = 0 then 231 else 224
  let t := {u53 with rip := a.b.entry + BitVec.ofNat 64 dest}
  refine ⟨t,?_,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.reserved,c.sp,c.state,c.event⟩,rfl,rfl,value,off,live.ptr,live.count⟩
  have eq : op7407 u53 = t := by
    unfold op7407 t dest
    rw [bit,p53.pc]
    simp only [decide_eq_true_eq]
    by_cases h : BitVec.ofNat 64 a.x.tail = 0
    · have dst : (buffers a).entry + BitVec.ofNat 64 222 + 2 + 7 =
          a.b.entry + 231 := by unfold buffers; bv_omega
      simp only [if_pos h,h,decide_true,if_true,dst,Cpu.setRipChecked,empty_pc e]
      rfl
    · simp only [if_neg h,h,decide_false,Bool.false_eq_true,if_false,BitVec.add_assoc]
      rfl
  rw [eq] at path
  simp only [observe,List.cons_append,List.nil_append,p51.pc,p52.pc,p53.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,live.ptr,show streamPtr a.b a.x + 0 = streamPtr a.b a.x by bv_omega] at path
  exact path

end Quic.OnStreamWrite.X86_64
