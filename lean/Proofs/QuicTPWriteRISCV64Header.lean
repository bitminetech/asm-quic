import Proofs.QuicTPWriteRISCV64CID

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

def headerLog (b : Buffers) (off : Nat) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 338,fetchWidth (address b.entry 338) 338,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 340,fetchWidth (address b.entry 340) 340,[(.write,dest b (off+0),1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 344,fetchWidth (address b.entry 344) 344,[(.write,dest b (off+1),1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 348,fetchWidth (address b.entry 348) 348,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 350,fetchWidth (address b.entry 350) 350,[(.write,dest b (off+2),1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 354,fetchWidth (address b.entry 354) 354,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 356,fetchWidth (address b.entry 356) 356,[(.write,dest b (off+3),1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 360,fetchWidth (address b.entry 360) 360,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 362,fetchWidth (address b.entry 362) 362,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 366,fetchWidth (address b.entry 366) 366,[]⟩]

theorem headerScope (e : Loaded l a) (fit : off + 4 ≤ 88) :
    Scoped .linuxRV a.b (headerLog a.b off) := by
  have g := e.geometry
  unfold headerLog
  have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  have span : (a.b.code .linuxRV).size = 464 := rfl
  refine Scoped.cons (g.observed (by rw [span]; have := (fw 338).2;omega) (fw 338).1 noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span]; have := (fw 340).2;omega) (fw 340).1 (singleAccess (g.writePacket (by omega)))) ?_
  refine Scoped.cons (g.observed (by rw [span]; have := (fw 344).2;omega) (fw 344).1 (singleAccess (g.writePacket (by omega)))) ?_
  refine Scoped.cons (g.observed (by rw [span]; have := (fw 348).2;omega) (fw 348).1 noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span]; have := (fw 350).2;omega) (fw 350).1 (singleAccess (g.writePacket (by omega)))) ?_
  refine Scoped.cons (g.observed (by rw [span]; have := (fw 354).2;omega) (fw 354).1 noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span]; have := (fw 356).2;omega) (fw 356).1 (singleAccess (g.writePacket (by omega)))) ?_
  refine Scoped.cons (g.observed (by rw [span]; have := (fw 360).2;omega) (fw 360).1 noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span]; have := (fw 362).2;omega) (fw 362).1 noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span]; have := (fw 366).2;omega) (fw 366).1 noAccess) ?_
  exact Scoped.empty

theorem Cursor.header (h : Cursor l a m xs 338 s) (e : Loaded l a)
    (fit : xs.length + 4 ≤ 88) :
    ∃ t, Runs a (headerLog a.b xs.length) s t ∧
      Cursor l a m (xs ++ [12,0,15,8]) 368 t ∧
      HasWord t 11 (a.b.connection + 96) ∧ HasWord t 12 8 := by
  have g := e.geometry
  have p0 := h.pc
  have f0 := Steady.refl s
  have dst0 := h.dst
  let u1 := regStep l.actualEntry 338 s 5 12
  obtain ⟨r0,p1⟩ := one_addi e p0 (src := 0) (dst := 5) (by decide +kernel)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    0 rfl 12 rfl
  change At (a := a) l u1 340 at p1
  have f1 : Steady s u1 := f0.move (by simp [xreg,ScratchRegister])
  have v1 : HasWord u1 5 12 := word_set (validReg _ (by decide)) _
  have dst1 : HasWord u1 10 (dest a.b xs.length) := dst0.regKeep (by decide)
  let u2 := storeStep l.actualEntry 340 u1 (a.physical (dest a.b (xs.length+0))) 1 12
  have ok0 := g.packetByte (off := xs.length+0) (by omega)
  obtain ⟨r1,p2⟩ := one_store1 e p1 (by decide +kernel) (base := 10) (src := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ 12 _ dst1 v1 0 rfl
    (dest_add a.b xs.length 0) (bytePermit a _ ok0) (Nat.mod_one _)
  change At (a := a) l u2 344 at p2
  have f2 : Steady s u2 := f1.store
  have dst2 : HasWord u2 10 (dest a.b xs.length) := dst1.storeKeep
  have m0 := byteStore e u1 340 ok0 12
  have d0 : Appended .linuxRV a.b m (bytes a u2) 0 (xs ++ [12]) := by
    apply h.data.byte g (by omega)
    exact m0
  let u3 := storeStep l.actualEntry 344 u2 (a.physical (dest a.b (xs.length+1))) 1 0
  have ok1 := g.packetByte (off := xs.length+1) (by omega)
  obtain ⟨r2,p3⟩ := one_store1 e p2 (by decide +kernel) (base := 10) (src := 0)
    (.inr (validReg _ (by decide))) (.inl rfl) _ 0 _ dst2 rfl 1 rfl
    (dest_add a.b xs.length 1) (bytePermit a _ ok1) (Nat.mod_one _)
  change At (a := a) l u3 348 at p3
  have f3 : Steady s u3 := f2.store
  have dst3 : HasWord u3 10 (dest a.b xs.length) := dst2.storeKeep
  have m1 := byteStore e u2 344 ok1 0
  have d1 : Appended .linuxRV a.b m (bytes a u3) 0 (xs ++ [12] ++ [0]) := by
    apply d0.byte g (by simp;omega)
    simp only [List.length_append,List.length_cons,List.length_nil]
    exact m1
  let u4 := regStep l.actualEntry 348 u3 5 15
  obtain ⟨r3,p4⟩ := one_addi e p3 (src := 0) (dst := 5) (by decide +kernel)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    0 rfl 15 rfl
  change At (a := a) l u4 350 at p4
  have f4 : Steady s u4 := f3.move (by simp [xreg,ScratchRegister])
  have v4 : HasWord u4 5 15 := word_set (validReg _ (by decide)) _
  have dst4 : HasWord u4 10 (dest a.b xs.length) := dst3.regKeep (by decide)
  let u5 := storeStep l.actualEntry 350 u4 (a.physical (dest a.b (xs.length+2))) 1 15
  have ok2 := g.packetByte (off := xs.length+2) (by omega)
  obtain ⟨r4,p5⟩ := one_store1 e p4 (by decide +kernel) (base := 10) (src := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ 15 _ dst4 v4 2 rfl
    (dest_add a.b xs.length 2) (bytePermit a _ ok2) (Nat.mod_one _)
  change At (a := a) l u5 354 at p5
  have f5 : Steady s u5 := f4.store
  have dst5 : HasWord u5 10 (dest a.b xs.length) := dst4.storeKeep
  have m2 := byteStore e u4 350 ok2 15
  have d2 : Appended .linuxRV a.b m (bytes a u5) 0 (xs ++ [12] ++ [0] ++ [15]) := by
    apply d1.byte g (by simp;omega)
    simp only [List.length_append,List.length_cons,List.length_nil]
    exact m2
  let u6 := regStep l.actualEntry 354 u5 5 8
  obtain ⟨r5,p6⟩ := one_addi e p5 (src := 0) (dst := 5) (by decide +kernel)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    0 rfl 8 rfl
  change At (a := a) l u6 356 at p6
  have f6 : Steady s u6 := f5.move (by simp [xreg,ScratchRegister])
  have v6 : HasWord u6 5 8 := word_set (validReg _ (by decide)) _
  have dst6 : HasWord u6 10 (dest a.b xs.length) := dst5.regKeep (by decide)
  let u7 := storeStep l.actualEntry 356 u6 (a.physical (dest a.b (xs.length+3))) 1 8
  have ok3 := g.packetByte (off := xs.length+3) (by omega)
  obtain ⟨r6,p7⟩ := one_store1 e p6 (by decide +kernel) (base := 10) (src := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ 8 _ dst6 v6 3 rfl
    (dest_add a.b xs.length 3) (bytePermit a _ ok3) (Nat.mod_one _)
  change At (a := a) l u7 360 at p7
  have f7 : Steady s u7 := f6.store
  have dst7 : HasWord u7 10 (dest a.b xs.length) := dst6.storeKeep
  have m3 := byteStore e u6 356 ok3 8
  have d3 : Appended .linuxRV a.b m (bytes a u7) 0 (xs ++ [12] ++ [0] ++ [15] ++ [8]) := by
    apply d2.byte g (by simp;omega)
    simp only [List.length_append,List.length_cons,List.length_nil]
    exact m3
  let u8 := regStep l.actualEntry 360 u7 10 (dest a.b xs.length + 4)
  obtain ⟨r7,p8⟩ := one_addi e p7 (src := 10) (dst := 10) (by decide +kernel)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    _ dst7 4 rfl
  change At (a := a) l u8 362 at p8
  have f8 : Steady s u8 := f7.move (by simp [xreg,ScratchRegister])
  have v8 : HasWord u8 10 (dest a.b xs.length + 4) := word_set (validReg _ (by decide)) _
  let u9 := regStep l.actualEntry 362 u8 11 (a.b.connection + 96)
  obtain ⟨r8,p9⟩ := one_addi e p8 (src := 9) (dst := 11) (by decide +kernel)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    _ (h.carry.steady f8).connection 96 rfl
  change At (a := a) l u9 366 at p9
  have f9 : Steady s u9 := f8.move (by simp [xreg,ScratchRegister])
  have v9 : HasWord u9 11 (a.b.connection + 96) := word_set (validReg _ (by decide)) _
  let u10 := regStep l.actualEntry 366 u9 12 8
  obtain ⟨r9,p10⟩ := one_addi e p9 (src := 0) (dst := 12) (by decide +kernel)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    0 rfl 8 rfl
  change At (a := a) l u10 368 at p10
  have f10 : Steady s u10 := f9.move (by simp [xreg,ScratchRegister])
  have v10 : HasWord u10 12 8 := word_set (validReg _ (by decide)) _
  have run := r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8.append (r9)))))))))
  have steps : Runs a (headerLog a.b xs.length) s u10 := by
    unfold headerLog
    rw [e.located.entry]
    rw [← dest_add a.b xs.length 1]
    rw [← dest_add a.b xs.length 2]
    rw [← dest_add a.b xs.length 3]
    simp only [Nat.add_zero]
    have ad2 := reg10 dst2
    have ad4 := reg10 dst4
    have ad6 := reg10 dst6
    have ad1 := reg10 dst1
    simp only [observe,ad1,ad2,ad4,ad6] at run
    exact run
  have data : Appended .linuxRV a.b m (bytes a u10) 0 (xs ++ [12,0,15,8]) := by
    change Appended .linuxRV a.b m (bytes a u7) 0 _
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using d3
  refine ⟨u10,steps,⟨p10,data,h.carry.steady f10,?_,f10.sp h.sp⟩,v9.regKeep (by decide),v10⟩
  rw [List.length_append,show ([12,0,15,8] : List UInt8).length = 4 by rfl,← dest_add]
  exact (v8.regKeep (by decide)).regKeep (by decide)

end Quic.TPWrite.RISCV64
