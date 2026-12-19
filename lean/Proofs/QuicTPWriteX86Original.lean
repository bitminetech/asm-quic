import Proofs.QuicTPWriteX86Role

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

def originalLog (b : Buffers) (off : Nat) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 564,3,[(.write,dest b off,1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 567,7,[(.read,b.connection+232,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 574,3,[(.write,dest b (off+1),1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 577,4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 581,7,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 588,3,[]⟩]

theorem Cursor.originalHeader {m₀ : Bytes} (h : Cursor a m xs 564 s)
    (e : Loaded l a) (input : Inputs a.b m₀ x) (initial : Stable os.profile a.b m m₀)
    (server : x.server = true) (out : s.regs.rax = dest a.b xs.length) (fit : xs.length + 2 ≤ 88) :
    ∃ t, Runs a (originalLog a.b xs.length) s t ∧
      Scoped os.profile a.b (originalLog a.b xs.length) ∧
      Cursor a m (xs ++ [0,UInt8.ofNat x.original.length]) 591 t ∧
      t.regs.rsi = a.b.connection+240 ∧ t.regs.rcx = BitVec.ofNat 64 x.original.length := by
  have g := e.geometry
  have low : (BitVec.ofNat 64 x.original.length).setWidth 8 = (UInt8.ofNat x.original.length).toBitVec := by
    apply BitVec.eq_of_toNat_eq
    simp
  have p0 := h.pc
  let u1 := opc60000 s
  have a0 : s.regs.rax+0 = dest a.b xs.length := by simp [out]
  have r0 := site141 e p0
  obtain ⟨f0,m0⟩ := storeByte e p0.frame (t := u1) (off := xs.length)
    (v := 0) (by omega) (by
      rw [← a0];rfl)
  have p1 : At a u1 567 := by
    refine ⟨?_,p0.live,f0⟩
    change s.rip + BitVec.ofNat 64 3 = _
    rw [p0.pc,BitVec.add_assoc];rfl
  have d0 : Appended os.profile a.b m (bytes u1.mem) 0 (xs ++ [0]) :=
    h.data.byte g (by omega) m0
  have w := input.lengthWord g (initial.compose d0.stable) server
  have conn : u1.regs.rbx = a.b.connection := h.carry.connection
  let u2 := op488b93e8000000 u1
  have r1 := site142 e p1
  have p2 : At a u2 574 := by
    refine ⟨?_,p0.live,p1.frame⟩
    change u1.rip + BitVec.ofNat 64 7 = _
    rw [p1.pc,BitVec.add_assoc];rfl
  have val : u2.regs.rdx = BitVec.ofNat 64 x.original.length := by
    change u1.mem.readSize .q (u1.regs.rbx+232) = _
    rw [conn,read_word _ _ w.fit,w.value]
  let u3 := op885001 u2
  have a1 : u2.regs.rax+1 = dest a.b (xs.length+1) := by
    change s.regs.rax+1 = _
    rw [out,dest_inc]
  have r2 := site143 e p2
  obtain ⟨f2,m1⟩ := storeByte e p2.frame (t := u3) (off := xs.length+1)
    (v := UInt8.ofNat x.original.length) (by omega) (by
      rw [← a1]
      change u2.mem.write (u2.regs.rax+1) ((Value.trunc .b u2.regs.rdx).setWidth 8) = _
      rw [val,← low]
      congr 1
      simp only [Value.trunc,Size.mask,BitVec.setWidth_and]
      exact BitVec.and_allOnes)
  have p3 : At a u3 577 := by
    refine ⟨?_,p0.live,f2⟩
    change u2.rip + BitVec.ofNat 64 3 = _
    rw [p2.pc,BitVec.add_assoc];rfl
  let u4 := op488d7802 u3
  have r3 := site144 e p3
  have p4 : At a u4 581 := by
    refine ⟨?_,p0.live,p3.frame⟩
    change u3.rip + BitVec.ofNat 64 4 = _
    rw [p3.pc,BitVec.add_assoc];rfl
  let u5 := op488db3f0000000 u4
  have r4 := site145 e p4
  have p5 : At a u5 588 := by
    refine ⟨?_,p0.live,p4.frame⟩
    change u4.rip + BitVec.ofNat 64 7 = _
    rw [p4.pc,BitVec.add_assoc];rfl
  let u6 := op4889d1 u5
  have r5 := site146 e p5
  have p6 : At a u6 591 := by
    refine ⟨?_,p0.live,p5.frame⟩
    change u5.rip + BitVec.ofNat 64 3 = _
    rw [p5.pc,BitVec.add_assoc];rfl
  have d1 : Appended os.profile a.b m (bytes u3.mem) 0
      (xs ++ [0] ++ [UInt8.ofNat x.original.length]) := by
    apply d0.byte g (by simp;omega)
    simp only [List.length_append,List.length_cons,List.length_nil]
    exact m1
  have scope : Scoped os.profile a.b (originalLog a.b xs.length) := by
    unfold originalLog
    refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) (singleAccess (g.writePacket (by omega)))) ?_
    refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) (singleAccess w.scope)) ?_
    refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) (singleAccess (g.writePacket (by omega)))) ?_
    refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
    exact Scoped.empty
  have run := r0.append (r1.append (r2.append (r3.append (r4.append (r5)))))
  have steps : Runs a (originalLog a.b xs.length) s u6 := by
    unfold originalLog
    simp [observe,Ea.addr,Ea.offset,Regs.get,p0.pc,p1.pc,p2.pc,p3.pc,p4.pc,p5.pc] at run
    rw [← dest_inc,← out,← conn]
    exact run
  rw [List.append_assoc] at d1
  refine ⟨u6,steps,scope,⟨p6,d1,h.carry.next rfl ?_,?_,h.sp⟩,?_,val⟩
  · intro j hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · change s.regs.rax + 2 = _
    rw [out,List.length_append];exact dest_add _ _ 2
  · change s.regs.rbx + 240 = _
    rw [h.carry.connection]

end Quic.TPWrite.X86_64
