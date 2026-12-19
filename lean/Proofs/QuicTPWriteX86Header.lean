import Proofs.QuicTPWriteX86CID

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

def headerLog (b : Buffers) (off : Nat) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 518,3,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 521,3,[(.write,dest b (off+0),1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 524,4,[(.write,dest b (off+1),1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 528,4,[(.write,dest b (off+2),1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 532,4,[(.write,dest b (off+3),1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 536,4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 540,4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 544,5,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 549,3,[]⟩]

theorem headerScope (e : Loaded l a) (fit : off + 4 ≤ 88) :
    Scoped os.profile a.b (headerLog a.b off) := by
  have g := e.geometry
  unfold headerLog
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) (singleAccess (g.writePacket (by omega)))) ?_
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) (singleAccess (g.writePacket (by omega)))) ?_
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) (singleAccess (g.writePacket (by omega)))) ?_
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) (singleAccess (g.writePacket (by omega)))) ?_
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem Cursor.header (h : Cursor a m xs 518 s) (e : Loaded l a)
    (fit : xs.length + 4 ≤ 88) :
    ∃ t, Runs a (headerLog a.b xs.length) s t ∧
      Cursor a m (xs ++ [12,0,15,8]) 552 t ∧
      t.regs.rsi = a.b.connection + 96 ∧ t.regs.rcx = 8 := by
  have g := e.geometry
  have p0 := h.pc
  let u1 := op4889f8 s
  have r0 := site128 e p0
  have p1 : At a u1 521 := by
    refine ⟨?_,p0.live,p0.frame⟩
    change s.rip + BitVec.ofNat 64 3 = _
    rw [p0.pc,BitVec.add_assoc];rfl
  let u2 := opc6000c u1
  have a0 : u1.regs.rax+0 = dest a.b (xs.length+0) := by
    change s.regs.rdi+0 = _
    rw [h.dst];exact dest_add _ _ 0
  have r1 := site129 e p1
  obtain ⟨f1,m0⟩ := storeByte e p1.frame (t := u2) (off := xs.length+0) (v := 12)
    (by omega) (by rw [← a0];rfl)
  have p2 : At a u2 524 := by
    refine ⟨?_,p0.live,f1⟩
    change u1.rip + BitVec.ofNat 64 3 = _
    rw [p1.pc,BitVec.add_assoc];rfl
  have d0 : Appended os.profile a.b m (bytes u2.mem) 0 (xs ++ [12]) := by
    apply h.data.byte g (by omega)
    exact m0
  let u3 := opc6400100 u2
  have a1 : u2.regs.rax+1 = dest a.b (xs.length+1) := by
    change s.regs.rdi+1 = _
    rw [h.dst];exact dest_add _ _ 1
  have r2 := site130 e p2
  obtain ⟨f2,m1⟩ := storeByte e p2.frame (t := u3) (off := xs.length+1) (v := 0)
    (by omega) (by rw [← a1];rfl)
  have p3 : At a u3 528 := by
    refine ⟨?_,p0.live,f2⟩
    change u2.rip + BitVec.ofNat 64 4 = _
    rw [p2.pc,BitVec.add_assoc];rfl
  have d1 : Appended os.profile a.b m (bytes u3.mem) 0 (xs ++ [12] ++ [0]) := by
    apply d0.byte g (by simp;omega)
    simp only [List.length_append,List.length_cons,List.length_nil]
    exact m1
  let u4 := opc640020f u3
  have a2 : u3.regs.rax+2 = dest a.b (xs.length+2) := by
    change s.regs.rdi+2 = _
    rw [h.dst];exact dest_add _ _ 2
  have r3 := site131 e p3
  obtain ⟨f3,m2⟩ := storeByte e p3.frame (t := u4) (off := xs.length+2) (v := 15)
    (by omega) (by rw [← a2];rfl)
  have p4 : At a u4 532 := by
    refine ⟨?_,p0.live,f3⟩
    change u3.rip + BitVec.ofNat 64 4 = _
    rw [p3.pc,BitVec.add_assoc];rfl
  have d2 : Appended os.profile a.b m (bytes u4.mem) 0 (xs ++ [12] ++ [0] ++ [15]) := by
    apply d1.byte g (by simp;omega)
    simp only [List.length_append,List.length_cons,List.length_nil]
    exact m2
  let u5 := opc6400308 u4
  have a3 : u4.regs.rax+3 = dest a.b (xs.length+3) := by
    change s.regs.rdi+3 = _
    rw [h.dst];exact dest_add _ _ 3
  have r4 := site132 e p4
  obtain ⟨f4,m3⟩ := storeByte e p4.frame (t := u5) (off := xs.length+3) (v := 8)
    (by omega) (by rw [← a3];rfl)
  have p5 : At a u5 536 := by
    refine ⟨?_,p0.live,f4⟩
    change u4.rip + BitVec.ofNat 64 4 = _
    rw [p4.pc,BitVec.add_assoc];rfl
  have d3 : Appended os.profile a.b m (bytes u5.mem) 0 (xs ++ [12] ++ [0] ++ [15] ++ [8]) := by
    apply d2.byte g (by simp;omega)
    simp only [List.length_append,List.length_cons,List.length_nil]
    exact m3
  let u6 := op488d7804 u5
  have r5 := site133 e p5
  have p6 : At a u6 540 := by
    refine ⟨?_,p0.live,p5.frame⟩
    change u5.rip + BitVec.ofNat 64 4 = _
    rw [p5.pc,BitVec.add_assoc];rfl
  let u7 := op488d7360 u6
  have r6 := site134 e p6
  have p7 : At a u7 544 := by
    refine ⟨?_,p0.live,p6.frame⟩
    change u6.rip + BitVec.ofNat 64 4 = _
    rw [p6.pc,BitVec.add_assoc];rfl
  let u8 := opba08000000 u7
  have r7 := site135 e p7
  have p8 : At a u8 549 := by
    refine ⟨?_,p0.live,p7.frame⟩
    change u7.rip + BitVec.ofNat 64 5 = _
    rw [p7.pc,BitVec.add_assoc];rfl
  let u9 := op4889d1 u8
  have r8 := site136 e p8
  have p9 : At a u9 552 := by
    refine ⟨?_,p0.live,p8.frame⟩
    change u8.rip + BitVec.ofNat 64 3 = _
    rw [p8.pc,BitVec.add_assoc];rfl
  have run := r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8))))))))
  have steps : Runs a (headerLog a.b xs.length) s u9 := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,List.cons_append,List.nil_append,p0.pc,p1.pc,p2.pc,p3.pc,p4.pc,p5.pc,p6.pc,p7.pc,p8.pc] at run
    unfold headerLog
    simp only [Nat.add_zero]
    rw [← dest_add a.b xs.length 1]
    rw [← dest_add a.b xs.length 2]
    rw [← dest_add a.b xs.length 3]
    rw [← h.dst]
    exact run
  have data : Appended os.profile a.b m (bytes u9.mem) 0 (xs ++ [12,0,15,8]) := by
    change Appended os.profile a.b m (bytes u5.mem) 0 _
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using d3
  refine ⟨u9,steps,⟨p9,data,h.carry.next rfl ?_,?_,h.sp⟩,?_,rfl⟩
  · intro j hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · change s.regs.rdi + 4 = _
    rw [h.dst,List.length_append];exact dest_add _ _ 4
  · change s.regs.rbx + 96 = _
    rw [h.carry.connection]

end Quic.TPWrite.X86_64
