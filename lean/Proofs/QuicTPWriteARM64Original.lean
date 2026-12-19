import Proofs.QuicTPWriteARM64Role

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

def originalLog (b : Buffers) (off : Nat) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 568,4,[(.write,dest b off,1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 572,4,[(.read,b.connection+232,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 576,4,[(.write,dest b (off+1),1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 580,4,[]⟩]

theorem Cursor.originalHeader {m₀ : Bytes} (h : Cursor a m xs 568 s)
    (e : Loaded l a) (input : Inputs a.b m₀ x) (initial : Stable os.profile a.b m m₀)
    (server : x.server = true) (fit : xs.length + 2 ≤ 88) :
    ∃ t, Runs a (originalLog a.b xs.length) s t ∧
      Scoped os.profile a.b (originalLog a.b xs.length) ∧
      Cursor a m (xs ++ [0,UInt8.ofNat x.original.length]) 584 t ∧
      reg t 1 = a.b.connection+240 ∧ reg t 2 = BitVec.ofNat 64 x.original.length := by
  have g := e.geometry
  have low : (BitVec.ofNat 64 x.original.length).setWidth 8 = (UInt8.ofNat x.original.length).toBitVec := by
    apply BitVec.eq_of_toNat_eq
    simp
  have p0 := h.pc
  let u1 := op3800141f s
  have a0 := h.dst
  have r0 := site142 e p0 (p0.frame.write e _ _ (by rw [a0];exact g.writePacket (by omega)))
  obtain ⟨f0,m0⟩ := storeByte e p0.frame (t := u1) (off := xs.length)
    (v := 0) (by omega) (by
      rw [← a0];rfl)
  have p1 : At a u1 572 := by
    refine ⟨?_,p0.live,f0⟩
    change s.pc + BitVec.ofNat 64 4 = _
    rw [p0.pc,BitVec.add_assoc];rfl
  have d0 : Appended os.profile a.b m (bytes u1.mem) 0 (xs ++ [0]) :=
    h.data.byte g (by omega) m0
  have w := input.lengthWord g (initial.compose d0.stable) server
  have conn : reg u1 19 = a.b.connection := h.carry.connection
  let u2 := opf9407662 u1
  have r1 := site143 e p1 (p1.frame.read e _ _ (by rw [conn];exact w.scope))
  have p2 : At a u2 576 := by
    refine ⟨?_,p0.live,p1.frame⟩
    change u1.pc + BitVec.ofNat 64 4 = _
    rw [p1.pc,BitVec.add_assoc];rfl
  have val : reg u2 2 = BitVec.ofNat 64 x.original.length := by
    change u1.mem.read64 (reg u1 19+232) = _
    rw [conn,read_word _ _ w.fit,w.value]
  let u3 := op38001402 u2
  have a1 : reg u2 0 = dest a.b (xs.length+1) := by
    change reg s 0+1 = _
    rw [a0,dest_inc]
  have r2 := site144 e p2 (p2.frame.write e _ _ (by rw [a1];exact g.writePacket (by omega)))
  obtain ⟨f2,m1⟩ := storeByte e p2.frame (t := u3) (off := xs.length+1)
    (v := UInt8.ofNat x.original.length) (by omega) (by
      rw [← a1,← low,← val];rfl)
  have p3 : At a u3 580 := by
    refine ⟨?_,p0.live,f2⟩
    change u2.pc + BitVec.ofNat 64 4 = _
    rw [p2.pc,BitVec.add_assoc];rfl
  let u4 := op9103c261 u3
  have r3 := site145 e p3
  have p4 : At a u4 584 := by
    refine ⟨?_,p0.live,p3.frame⟩
    change u3.pc + BitVec.ofNat 64 4 = _
    rw [p3.pc,BitVec.add_assoc];rfl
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
    exact Scoped.empty
  have run := r0.append (r1.append (r2.append (r3)))
  have steps : Runs a (originalLog a.b xs.length) s u4 := by
    unfold originalLog
    rw [← a0,← a1,← conn]
    exact run
  rw [List.append_assoc] at d1
  refine ⟨u4,steps,scope,⟨p4,d1,h.carry.next rfl ?_,?_,h.sp⟩,?_,val⟩
  · intro j hj lt
    simp only [u4,u3,u2,u1,op9103c261,op38001402,opf9407662,op3800141f,RegFile.read,RegFile.write,
      if_neg (show j ≠ 0 by bv_omega),if_neg (show j ≠ 1 by bv_omega),if_neg (show j ≠ 2 by bv_omega)]
  · change reg u2 0 + 1 = _
    rw [a1,dest_inc,List.length_append];rfl
  · change reg s 19 + 240 = _
    rw [h.carry.connection]

end Quic.TPWrite.ARM64
