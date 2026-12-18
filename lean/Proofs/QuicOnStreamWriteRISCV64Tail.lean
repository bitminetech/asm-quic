import Proofs.QuicOnStreamWriteRISCV64Enqueue
import Proofs.QuicOnStreamWriteQueueFields

noncomputable section
namespace Quic.OnStreamWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem reg5 {v : Address} (h : HasWord s 5 v) : reg s .x5 = v := by
  change s.regs.get? .x5 = some v at h
  simp [reg,h]

def inspectLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 158, 4, [(.read,streamPtr p x + 80,8)]⟩,
   ⟨p.entry + 162, 4, []⟩]

theorem inspect_scope (e : Loaded load a) (q : QueueFields a.b a.x) :
    Scoped .linuxRV a.b (inspectLog a.b a.x) := by
  have size : (a.b.code .linuxRV).size = 244 := by rfl
  refine Scoped.cons (e.geometry.observed (d := 158) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inl q.tail.hit)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 162) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem inspect_tail (e : Loaded load a) (q : QueueFields a.b a.x)
    (c : Control a (copyArena a) s) (live : Active a s) (off : HasWord s 19 (BitVec.ofNat 64 a.x.chunk))
    (pc : s.regs.get? .PC = some (address (buffers a).entry 158)) :
    ∃ t, Runs a (inspectLog a.b a.x) s t ∧ Control a (copyArena a) t ∧ t.mem = s.mem ∧
      t.regs.get? .PC = some (address (buffers a).entry (if BitVec.ofNat 64 a.x.tail = 0 then 174 else 166)) ∧
      HasWord t 5 (BitVec.ofNat 64 a.x.tail) ∧ HasWord t 19 (BitVec.ofNat 64 a.x.chunk) ∧
      HasWord t 18 (streamPtr a.b a.x) ∧ HasWord t 22 (BitVec.ofNat 64 a.x.count) := by
  have read := q.tail.read e.geometry (orig := original a) (r := a.x.copied) c.view
  rw [q.readTail] at read
  have fit := q.tail.fit e.geometry
  have hit := q.tail.hit
  have align := q.tail.aligned
  have p54 := c.atPC e (off := 158) pc
  have r54 := one_load8 e p54 (by decide) (src := 18) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ live.ptr 80 rfl (streamPtr a.b a.x + 80) rfl
    ⟨.inr (.inr rfl),align,(.inr (.inl hit))⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r54
  rw [mappedWord (a := a) (s := s) fit (show bytes a s = bytes a s from rfl),read] at r54
  let u55 := regStep load.actualEntry 158 s 5 (BitVec.ofNat 64 a.x.tail)
  have p55 : At (a := a) load u55 162 := r54.2
  have v55 : HasWord u55 5 (BitVec.ofNat 64 a.x.tail) := word_set (validReg _ (by decide)) _
  have br := one_branch e p55 (by decide) (lhs := 5) (rhs := 0) (target := 174)
    .eq 12 _ 0 (.inr (validReg _ (by decide))) (.inl rfl) v55 rfl rfl (pc_relative _ _ rfl) (by decide)
  by_cases h : BitVec.ofNat 64 a.x.tail = 0
  · have t := br
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,if_pos h,h,decide_true,decide_false,Bool.false_eq_true,if_true,if_false] at t
    let v := jumpStep load.actualEntry 162 u55 (address load.actualEntry 174)
    have atV : At (a := a) load v 174 := t.2
    refine ⟨v,?_,⟨c.frame.mem atV.frame rfl,c.view,c.spill,
      jump_keeps (c.sp.regKeep (by decide)) (by decide) (by decide),
      jump_keeps (c.state.regKeep (by decide)) (by decide) (by decide),
      jump_keeps (c.event.regKeep (by decide)) (by decide) (by decide)⟩,rfl,?_,
      jump_keeps v55 (by decide) (by decide),jump_keeps (off.regKeep (by decide)) (by decide) (by decide),jump_keeps (live.ptr.regKeep (by decide)) (by decide) (by decide),jump_keeps (live.count.regKeep (by decide)) (by decide) (by decide)⟩
    · have run := r54.1.append t.1
      simp only [observe,e.width,List.cons_append,List.nil_append,reg18 live.ptr] at run
      rw [inspectLog,e.entry]
      exact run
    · rw [e.entry,if_pos h]
      exact atV.pc
  · have t := br
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,if_pos h,h,decide_true,decide_false,Bool.false_eq_true,if_true,if_false] at t
    let v := skipStep load.actualEntry 162 u55
    have atV : At (a := a) load v 166 := t.2
    refine ⟨v,?_,⟨c.frame.mem atV.frame rfl,c.view,c.spill,
      skip_keeps (c.sp.regKeep (by decide)) (by decide) (by decide),
      skip_keeps (c.state.regKeep (by decide)) (by decide) (by decide),
      skip_keeps (c.event.regKeep (by decide)) (by decide) (by decide)⟩,rfl,?_,
      skip_keeps v55 (by decide) (by decide),skip_keeps (off.regKeep (by decide)) (by decide) (by decide),skip_keeps (live.ptr.regKeep (by decide)) (by decide) (by decide),skip_keeps (live.count.regKeep (by decide)) (by decide) (by decide)⟩
    · have run := r54.1.append t.1
      simp only [observe,e.width,List.cons_append,List.nil_append,reg18 live.ptr] at run
      rw [inspectLog,e.entry]
      exact run
    · rw [e.entry,if_neg h]
      exact atV.pc

end Quic.OnStreamWrite.RISCV64
