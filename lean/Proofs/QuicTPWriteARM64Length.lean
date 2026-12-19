import Proofs.QuicTPWriteRecord
import Proofs.QuicTPWriteARM64IDs

namespace Quic.TPWrite.ARM64

open Arm64
open Quic.Baseline Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State}
    {k : Fin 6} {key v : EthLib.Networking.Quic.Varint}

variable {off : Nat}

open EthLib.Networking.Quic (Varint)

variable {m : Bytes} {xs : List UInt8} {i j : Nat} {x : Input}

def lengthLog (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 604,4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 608,4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 612,4,[(.write,b.answer,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 616,4,[]⟩]

structure Ready (a : Invocation os) (m m₀ : Bytes) (x : Input) (t : State) : Prop where
  pc : At a t 620
  data : Recorded os.profile a.b m m₀ (bytes t.mem) x
  carry : Carry a t
  status : reg t 0 = 0
  sp : t.sp = a.b.fp os.profile

theorem Cursor.record {m₀ : Bytes} {valid : Valid x}
    (h : Cursor a m (reference x valid) 604 s) (e : Loaded l a)
    (initial : Stable os.profile a.b m m₀) (packetInit : SamePacket a.b m₀ m)
    :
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
  let u1 := opcb150000 s
  have r0 := site151 e p0
  have p1 : At a u1 608 := by
    refine ⟨?_,p0.live,p0.frame⟩
    change s.pc + BitVec.ofNat 64 4 = _
    rw [p0.pc,BitVec.add_assoc];rfl
  let u2 := opd1002000 u1
  have r1 := site152 e p1
  have p2 : At a u2 612 := by
    refine ⟨?_,p0.live,p0.frame⟩
    change u1.pc + BitVec.ofNat 64 4 = _
    rw [p1.pc,BitVec.add_assoc];rfl
  let u3 := opf90002a0 u2
  have addr : reg u2 21 = a.b.answer := by
    exact h.carry.answer
  have val : reg u2 0 = BitVec.ofNat 64 (reference x valid).length := by
    change reg s 0 - reg s 21 - 8 = _
    rw [h.dst,h.carry.answer,lengthDiff]
  have store : u3.mem = u2.mem.write64 a.b.answer (BitVec.ofNat 64 (reference x valid).length) := by
    rw [← addr,← val];rfl
  have f : Framed a u3 := by
    apply p2.frame.extend
    rw [store]
    exact MemoryFrame.word _ _ _ (fun _ hi => g.write_byte ok hi)
  have r2 := site153 e p2 (p2.frame.write e _ _ (by rw [addr];exact ok))
  have p3 : At a u3 616 := by
    refine ⟨?_,p0.live,f⟩
    change u2.pc + BitVec.ofNat 64 4 = _
    rw [p2.pc,BitVec.add_assoc];rfl
  let u4 := opd2800000 u3
  have r3 := site154 e p3
  have p4 : At a u4 620 := by
    refine ⟨?_,p0.live,f⟩
    change u3.pc + BitVec.ofNat 64 4 = _
    rw [p3.pc,BitVec.add_assoc];rfl
  have run := r0.append (r1.append (r2.append r3))
  have steps : Runs a (lengthLog a.b) s u4 := by
    unfold lengthLog
    rw [← addr]
    exact run
  refine ⟨u4,steps,scope,p4,Appended.record g valid h.data initial packetInit ?_,
    h.carry.next rfl ?_,rfl,h.sp⟩
  · change bytes u3.mem = _
    rw [store,store8_bytes _ _ _ fit]
    rfl
  · intro j hj lt
    simp only [u4,u3,u2,u1,opd2800000,opf90002a0,opd1002000,opcb150000,
      RegFile.read,RegFile.write,if_neg (show j ≠ 0 by bv_omega)]

end Quic.TPWrite.ARM64
