import Proofs.QuicTPWriteARM64CID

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

def headerLog (b : Buffers) (off : Nat) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 504,4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 508,4,[(.write,dest b (off+0),1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 512,4,[(.write,dest b (off+1),1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 516,4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 520,4,[(.write,dest b (off+2),1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 524,4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 528,4,[(.write,dest b (off+3),1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 532,4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 536,4,[]⟩]

theorem headerScope (e : Loaded l a) (fit : off + 4 ≤ 88) :
    Scoped os.profile a.b (headerLog a.b off) := by
  have g := e.geometry
  unfold headerLog
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) (singleAccess (g.writePacket (by omega)))) ?_
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) (singleAccess (g.writePacket (by omega)))) ?_
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) (singleAccess (g.writePacket (by omega)))) ?_
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) (singleAccess (g.writePacket (by omega)))) ?_
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem Cursor.header (h : Cursor a m xs 504 s) (e : Loaded l a)
    (fit : xs.length + 4 ≤ 88) :
    ∃ t, Runs a (headerLog a.b xs.length) s t ∧
      Cursor a m (xs ++ [12,0,15,8]) 540 t ∧
      reg t 1 = a.b.connection + 96 ∧ reg t 2 = 8 := by
  have g := e.geometry
  have p0 := h.pc
  let u1 := op52800189 s
  have r0 := site126 e p0
  have p1 : At a u1 508 := by
    refine ⟨?_,p0.live,p0.frame⟩
    change s.pc + BitVec.ofNat 64 4 = _
    rw [p0.pc,BitVec.add_assoc];rfl
  let u2 := op38001409 u1
  have a0 : reg u1 0 = dest a.b (xs.length+0) := by
    exact h.dst
  have r1 := site127 e p1 (p1.frame.write e _ _ (by rw [a0]; exact g.writePacket (by omega)))
  obtain ⟨f1,m0⟩ := storeByte e p1.frame (t := u2) (off := xs.length+0) (v := 12)
    (by omega) (by rw [← a0];rfl)
  have p2 : At a u2 512 := by
    refine ⟨?_,p0.live,f1⟩
    change u1.pc + BitVec.ofNat 64 4 = _
    rw [p1.pc,BitVec.add_assoc];rfl
  have d0 : Appended os.profile a.b m (bytes u2.mem) 0 (xs ++ [12]) := by
    apply h.data.byte g (by omega)
    exact m0
  let u3 := op3800141f u2
  have a1 : reg u2 0 = dest a.b (xs.length+1) := by
    change reg u1 0 + 1 = _
    rw [a0,dest_inc]
  have r2 := site128 e p2 (p2.frame.write e _ _ (by rw [a1]; exact g.writePacket (by omega)))
  obtain ⟨f2,m1⟩ := storeByte e p2.frame (t := u3) (off := xs.length+1) (v := 0)
    (by omega) (by rw [← a1];rfl)
  have p3 : At a u3 516 := by
    refine ⟨?_,p0.live,f2⟩
    change u2.pc + BitVec.ofNat 64 4 = _
    rw [p2.pc,BitVec.add_assoc];rfl
  have d1 : Appended os.profile a.b m (bytes u3.mem) 0 (xs ++ [12] ++ [0]) := by
    apply d0.byte g (by simp;omega)
    simp only [List.length_append,List.length_cons,List.length_nil]
    exact m1
  let u4 := op528001e9 u3
  have r3 := site129 e p3
  have p4 : At a u4 520 := by
    refine ⟨?_,p0.live,p3.frame⟩
    change u3.pc + BitVec.ofNat 64 4 = _
    rw [p3.pc,BitVec.add_assoc];rfl
  let u5 := op38001409 u4
  have a2 : reg u4 0 = dest a.b (xs.length+2) := by
    change reg u2 0 + 1 = _
    rw [a1,dest_inc]
  have r4 := site130 e p4 (p4.frame.write e _ _ (by rw [a2]; exact g.writePacket (by omega)))
  obtain ⟨f4,m2⟩ := storeByte e p4.frame (t := u5) (off := xs.length+2) (v := 15)
    (by omega) (by rw [← a2];rfl)
  have p5 : At a u5 524 := by
    refine ⟨?_,p0.live,f4⟩
    change u4.pc + BitVec.ofNat 64 4 = _
    rw [p4.pc,BitVec.add_assoc];rfl
  have d2 : Appended os.profile a.b m (bytes u5.mem) 0 (xs ++ [12] ++ [0] ++ [15]) := by
    apply d1.byte g (by simp;omega)
    simp only [List.length_append,List.length_cons,List.length_nil]
    exact m2
  let u6 := op52800109 u5
  have r5 := site131 e p5
  have p6 : At a u6 528 := by
    refine ⟨?_,p0.live,p5.frame⟩
    change u5.pc + BitVec.ofNat 64 4 = _
    rw [p5.pc,BitVec.add_assoc];rfl
  let u7 := op38001409 u6
  have a3 : reg u6 0 = dest a.b (xs.length+3) := by
    change reg u4 0 + 1 = _
    rw [a2,dest_inc]
  have r6 := site132 e p6 (p6.frame.write e _ _ (by rw [a3]; exact g.writePacket (by omega)))
  obtain ⟨f6,m3⟩ := storeByte e p6.frame (t := u7) (off := xs.length+3) (v := 8)
    (by omega) (by rw [← a3];rfl)
  have p7 : At a u7 532 := by
    refine ⟨?_,p0.live,f6⟩
    change u6.pc + BitVec.ofNat 64 4 = _
    rw [p6.pc,BitVec.add_assoc];rfl
  have d3 : Appended os.profile a.b m (bytes u7.mem) 0 (xs ++ [12] ++ [0] ++ [15] ++ [8]) := by
    apply d2.byte g (by simp;omega)
    simp only [List.length_append,List.length_cons,List.length_nil]
    exact m3
  let u8 := op91018261 u7
  have r7 := site133 e p7
  have p8 : At a u8 536 := by
    refine ⟨?_,p0.live,p7.frame⟩
    change u7.pc + BitVec.ofNat 64 4 = _
    rw [p7.pc,BitVec.add_assoc];rfl
  let u9 := opd2800102 u8
  have r8 := site134 e p8
  have p9 : At a u9 540 := by
    refine ⟨?_,p0.live,p8.frame⟩
    change u8.pc + BitVec.ofNat 64 4 = _
    rw [p8.pc,BitVec.add_assoc];rfl
  have run := r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8))))))))
  have steps : Runs a (headerLog a.b xs.length) s u9 := by
    unfold headerLog
    rw [← a0,← a1,← a2,← a3]
    exact run
  have data : Appended os.profile a.b m (bytes u9.mem) 0 (xs ++ [12,0,15,8]) := by
    change Appended os.profile a.b m (bytes u7.mem) 0 _
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using d3
  refine ⟨u9,steps,⟨p9,data,h.carry.next rfl ?_,?_,h.sp⟩,?_,rfl⟩
  · intro j hj lt
    simp only [u9,u8,u7,u6,u5,u4,u3,u2,u1,opd2800102,op91018261,op38001409,op52800109,
      op528001e9,op3800141f,op52800189,RegFile.read,RegFile.write,
      if_neg (show j ≠ 0 by bv_omega),if_neg (show j ≠ 1 by bv_omega),if_neg (show j ≠ 2 by bv_omega),if_neg (show j ≠ 9 by bv_omega)]
  · change reg u6 0 + 1 = _
    rw [a3,dest_inc,List.length_append];rfl
  · change reg s 19 + 96 = _
    rw [h.carry.connection]

end Quic.TPWrite.ARM64
