import Proofs.QuicTPWriteRISCV64Role

noncomputable section
namespace Quic.TPWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)

open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {key v : EthLib.Networking.Quic.Varint}

variable {off : Nat}

open EthLib.Networking.Quic (Varint)

variable {m : Bytes} {xs : List UInt8} {i j : Nat} {x : Input}

def originalLog (b : Buffers) (off : Nat) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 394,fetchWidth (address b.entry 394) 394,[(.write,dest b off,1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 398,fetchWidth (address b.entry 398) 398,[(.read,b.connection+232,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 400,fetchWidth (address b.entry 400) 400,[(.write,dest b (off+1),1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 404,fetchWidth (address b.entry 404) 404,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 406,fetchWidth (address b.entry 406) 406,[]⟩]

theorem Cursor.originalHeader {m₀ : Bytes} (h : Cursor l a m xs 394 s)
    (e : Loaded l a) (input : Inputs a.b m₀ x) (initial : Stable .linuxRV a.b m m₀)
    (server : x.server = true) (fit : xs.length + 2 ≤ 88) :
    ∃ t, Runs a (originalLog a.b xs.length) s t ∧
      Scoped .linuxRV a.b (originalLog a.b xs.length) ∧
      Cursor l a m (xs ++ [0,UInt8.ofNat x.original.length]) 410 t ∧
      HasWord t 11 (a.b.connection+240) ∧ HasWord t 12 (BitVec.ofNat 64 x.original.length) := by
  have g := e.geometry
  have low : (BitVec.ofNat 64 x.original.length).setWidth 8 = (UInt8.ofNat x.original.length).toBitVec := by
    apply BitVec.eq_of_toNat_eq
    simp
  have p0 := h.pc
  let u1 := storeStep l.actualEntry 394 s (a.physical (dest a.b xs.length)) 1 0
  have ok0 := g.packetByte (off := xs.length) (by omega)
  obtain ⟨r0,p1⟩ := one_store1 e p0 (by decide +kernel) (base := 10) (src := 0)
    (.inr (validReg _ (by decide))) (.inl rfl) _ 0 _ h.dst rfl 0 rfl
    (dest_add a.b xs.length 0) (bytePermit a _ ok0) (Nat.mod_one _)
  change At (a := a) l u1 398 at p1
  have f1 : Steady s u1 := (Steady.refl s).store
  have d0 : Appended .linuxRV a.b m (bytes a u1) 0 (xs ++ [0]) :=
    h.data.byte g (by omega) (byteStore e s 394 ok0 0)
  have w := input.lengthWord g (initial.compose d0.stable) server
  obtain ⟨r1,p2⟩ := one_load8 e p1 (src := 9) (dst := 12) (by decide +kernel)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ (h.carry.steady f1).connection
    232 rfl (a.b.connection+232) rfl ⟨by decide,w.align,w.scope⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have value := (mappedWord w.fit (show bytes a u1 = bytes a u1 from rfl)).trans w.value
  rw [value] at r1 p2
  let u2 := regStep l.actualEntry 398 u1 12 (BitVec.ofNat 64 x.original.length)
  change At (a := a) l u2 400 at p2
  have val : HasWord u2 12 (BitVec.ofNat 64 x.original.length) := word_set (validReg _ (by decide)) _
  have f2 : Steady s u2 := f1.move (by simp [xreg,ScratchRegister])
  have dst2 : HasWord u2 10 (dest a.b xs.length) := h.dst.storeKeep.regKeep (by decide)
  let u3 := storeStep l.actualEntry 400 u2 (a.physical (dest a.b (xs.length+1))) 1
    (UInt8.ofNat x.original.length).toBitVec
  have ok1 := g.packetByte (off := xs.length+1) (by omega)
  obtain ⟨r2,p3⟩ := one_store1 e p2 (by decide +kernel) (base := 10) (src := 12)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ _ dst2 val 1 rfl
    (dest_add a.b xs.length 1) (bytePermit a _ ok1) (Nat.mod_one _)
  rw [show (BitVec.ofNat 64 x.original.length).setWidth (8*1) = _ from low] at r2 p3
  change At (a := a) l u3 404 at p3
  have f3 : Steady s u3 := f2.store
  have m1 := byteStore e u2 400 ok1 (UInt8.ofNat x.original.length)
  have d1 : Appended .linuxRV a.b m (bytes a u3) 0
      (xs ++ [0] ++ [UInt8.ofNat x.original.length]) := by
    apply d0.byte g (by simp;omega)
    simp only [List.length_append,List.length_cons,List.length_nil]
    exact m1
  let u4 := regStep l.actualEntry 404 u3 10 (dest a.b xs.length + 2)
  obtain ⟨r3,p4⟩ := one_addi e p3 (src := 10) (dst := 10) (by decide +kernel)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    _ dst2.storeKeep 2 rfl
  change At (a := a) l u4 406 at p4
  have f4 : Steady s u4 := f3.move (by simp [xreg,ScratchRegister])
  have v4 : HasWord u4 10 (dest a.b xs.length + 2) := word_set (validReg _ (by decide)) _
  let u5 := regStep l.actualEntry 406 u4 11 (a.b.connection + 240)
  obtain ⟨r4,p5⟩ := one_addi e p4 (src := 9) (dst := 11) (by decide +kernel)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    _ (h.carry.steady f4).connection 240 rfl
  change At (a := a) l u5 410 at p5
  have f5 : Steady s u5 := f4.move (by simp [xreg,ScratchRegister])
  have scope : Scoped .linuxRV a.b (originalLog a.b xs.length) := by
    unfold originalLog
    have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
      unfold fetchWidth
      split <;> decide
    have span : (a.b.code .linuxRV).size = 464 := rfl
    refine Scoped.cons (g.observed (by rw [span]; have := (fw 394).2;omega) (fw 394).1 (singleAccess (g.writePacket (by omega)))) ?_
    refine Scoped.cons (g.observed (by rw [span]; have := (fw 398).2;omega) (fw 398).1 (singleAccess w.scope)) ?_
    refine Scoped.cons (g.observed (by rw [span]; have := (fw 400).2;omega) (fw 400).1 (singleAccess (g.writePacket (by omega)))) ?_
    refine Scoped.cons (g.observed (by rw [span]; have := (fw 404).2;omega) (fw 404).1 noAccess) ?_
    refine Scoped.cons (g.observed (by rw [span]; have := (fw 406).2;omega) (fw 406).1 noAccess) ?_
    exact Scoped.empty
  have run := r0.append (r1.append (r2.append (r3.append (r4))))
  have steps : Runs a (originalLog a.b xs.length) s u5 := by
    unfold originalLog
    have conn : reg u1 .x9 = a.b.connection := by
      have q : u1.regs.get? .x9 = some a.b.connection := (h.carry.steady f1).connection
      simp [reg,q]
    rw [e.located.entry,← dest_inc]
    simp only [observe,reg10 h.dst,reg10 dst2,conn] at run
    exact run
  rw [List.append_assoc] at d1
  refine ⟨u5,steps,scope,⟨p5,d1,h.carry.steady f5,?_,f5.sp h.sp⟩,
    word_set (validReg _ (by decide)) _,?_⟩
  · rw [List.length_append,show ([0,UInt8.ofNat x.original.length] : List UInt8).length = 2 by rfl,← dest_add]
    exact v4.regKeep (by decide)
  · exact (val.storeKeep.regKeep (by decide)).regKeep (by decide)

end Quic.TPWrite.RISCV64
