import Proofs.QuicTPWriteRecord
import Proofs.QuicTPWriteX86IDs

namespace Quic.TPWrite.X86_64

open X86
open Quic.Baseline Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}
    {k : Fin 6} {key v : EthLib.Networking.Quic.Varint}

variable {off : Nat}

open EthLib.Networking.Quic (Varint)

variable {m : Bytes} {xs : List UInt8} {i j : Nat} {x : Input}

def lengthLog (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 596,3,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 599,4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 603,4,[(.write,b.answer,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 607,2,[]⟩]

structure Ready (a : Invocation os) (m m₀ : Bytes) (x : Input) (t : Cpu) : Prop where
  pc : At a t 609
  data : Recorded os.profile a.b m m₀ (bytes t.mem) x
  carry : Carry a t
  status : t.regs.rax = 0
  sp : t.regs.rsp = a.b.fp os.profile

theorem Cursor.record {m₀ : Bytes} {valid : Valid x}
    (h : Cursor a m (reference x valid) 596 s) (e : Loaded l a)
    (initial : Stable os.profile a.b m m₀) (packetInit : SamePacket a.b m₀ m)
    (out : s.regs.rax = dest a.b (reference x valid).length) :
    ∃ t, Runs a (lengthLog a.b) s t ∧ Scoped os.profile a.b (lengthLog a.b) ∧
      Ready a m m₀ x t := by
  have g := e.geometry
  have ok := answerAccess os.profile a.b
  have fit : a.b.answer.toNat + 8 ≤ 2^64 := g.output
  have p0 := h.pc
  have scope : Scoped os.profile a.b (lengthLog a.b) := by
    unfold lengthLog
    refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) (singleAccess ok)) ?_
    refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
    exact Scoped.empty
  let u1 := op4c29e8 s
  have r0 := site149 e p0
  have p1 : At a u1 599 := by
    refine ⟨?_,p0.live,p0.frame⟩
    change s.rip + BitVec.ofNat 64 3 = _
    rw [p0.pc,BitVec.add_assoc];rfl
  let u2 := op4883e808 u1
  have r1 := site150 e p1
  have p2 : At a u2 603 := by
    refine ⟨?_,p0.live,p0.frame⟩
    change u1.rip + BitVec.ofNat 64 4 = _
    rw [p1.pc,BitVec.add_assoc];rfl
  let u3 := op49894500 u2
  have addr : u2.regs.r13+0 = a.b.answer := by
    simp;exact h.carry.answer
  have val : u2.regs.rax = BitVec.ofNat 64 (reference x valid).length := by
    change s.regs.rax - s.regs.r13 - 8 = _
    rw [out,h.carry.answer,lengthDiff]
  have store : u3.mem = u2.mem.writeSize .q a.b.answer (BitVec.ofNat 64 (reference x valid).length) := by
    rw [← addr,← val];rfl
  have f : Framed a u3 := by
    apply p2.frame.extend
    rw [store]
    exact MemoryFrame.word _ _ _ (fun _ hi => g.write_byte ok hi)
  have r2 := site151 e p2
  have p3 : At a u3 607 := by
    refine ⟨?_,p0.live,f⟩
    change u2.rip + BitVec.ofNat 64 4 = _
    rw [p2.pc,BitVec.add_assoc];rfl
  let u4 := op31c0 u3
  have r3 := site152 e p3
  have p4 : At a u4 609 := by
    refine ⟨?_,p0.live,f⟩
    change u3.rip + BitVec.ofNat 64 2 = _
    rw [p3.pc,BitVec.add_assoc];rfl
  have run := r0.append (r1.append (r2.append r3))
  have steps : Runs a (lengthLog a.b) s u4 := by
    unfold lengthLog
    simp [observe,Ea.addr,Ea.offset,Regs.get,p0.pc,p1.pc,p2.pc,p3.pc] at run
    rw [← addr]
    simp only [BitVec.ofNat_eq_ofNat,BitVec.add_zero]
    exact run
  refine ⟨u4,steps,scope,p4,Appended.record g valid h.data initial packetInit ?_,
    h.carry.next rfl ?_,rfl,h.sp⟩
  · change bytes u3.mem = _
    rw [store,store8_bytes _ _ _ fit]
    rfl
  · intro j hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end Quic.TPWrite.X86_64
