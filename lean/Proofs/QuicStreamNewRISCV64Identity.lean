import Proofs.QuicStreamNewRISCV64Owner

noncomputable section
namespace Quic.StreamNew.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

set_option maxHeartbeats 360000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

theorem tagBound (a : Invocation) : (StreamNew.decode (request a)).tag < 2^64 := by
  simp only [StreamNew.decode]
  exact eight_bound _ 16

theorem idBound (a : Invocation) : (StreamNew.decode (request a)).id < 2^64 := by
  simp only [StreamNew.decode]
  exact eight_bound _ 8

variable {i n off : Nat}
open Quic.HeapAlloc (noBlock)

def identityLog (p : Buffers) (l : Layout) (i : Nat) : List Event :=
  [⟨p.entry + 102, 2, [(.read, p.offset + 8, 8)]⟩,
   ⟨p.entry + 104, 4, [(.read, p.offset + 16, 8)]⟩,
   ⟨p.entry + 108, 4, [(.write, ptr p (l.base.slot i) + 32, 8)]⟩]

theorem identity_field (e : Loaded load a) (k : Building a i 2 s 102)
    (req : HasWord s 8 ((buffers a).offset)) :
    ∃ t, Runs a (identityLog (buffers a) a.input.layout i) s t ∧
      Building a i 3 t 112 ∧ HasWord t 11 (BitVec.ofNat 64 ((StreamNew.decode (request a)).id)) ∧ HasWord t 6 (BitVec.ofNat 64 ((StreamNew.decode (request a)).tag)) := by
  let c := k.control
  have room := Resources.room (p := buffers a) a.input
  have fit := room.slot i k.ok
  have p40 := c.atPC e (off := 102) k.pc
  have eq40 : HasWord s 8 (buffers a).offset := req
  have read40 : mappedBytes (mapping a s) ((buffers a).offset + 8) 8 =
      BitVec.ofNat 64 ((StreamNew.decode (request a)).id) := by
    simp only [StreamNew.decode]
    exact request_word e (s := s) (c.frame.mem p40.frame rfl) (d := 8) (by decide)
  have align40 : ((buffers a).offset + 8).toNat % 8 = 0 := by
    have h := Quic.HeapAlloc.Registered.offset_nat e.geometry.offsetValid (d := 8) (w := 8) (by change 8 + 8 ≤ 24; decide) (by decide)
    change ((buffers a).offset + 8).toNat = (buffers a).offset.toNat + 8 at h
    rw [h]; have := e.geometry.aligned.2; omega
  have r40 := one_load8 e p40 (by decide) (src := 8) (dst := 11)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ eq40 8 rfl
    ((buffers a).offset + 8) rfl ⟨.inr rfl,align40,.inr (.inl (e.geometry.requestInside (d := 8) (by decide)))⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r40
  rw [read40] at r40
  let u41 := regStep load.actualEntry 102 s 11 (BitVec.ofNat 64 ((StreamNew.decode (request a)).id))
  have p41 : At (a := a) load u41 104 := r40.2
  have v41 : HasWord u41 11 (BitVec.ofNat 64 ((StreamNew.decode (request a)).id)) := word_set (validReg _ (by decide)) _
  have eq41 : HasWord u41 8 (buffers a).offset := (req.regKeep (by decide))
  have read41 : mappedBytes (mapping a u41) ((buffers a).offset + 16) 8 =
      BitVec.ofNat 64 ((StreamNew.decode (request a)).tag) := by
    simp only [StreamNew.decode]
    exact request_word e (s := u41) (c.frame.mem p41.frame rfl) (d := 16) (by decide)
  have align41 : ((buffers a).offset + 16).toNat % 8 = 0 := by
    have h := Quic.HeapAlloc.Registered.offset_nat e.geometry.offsetValid (d := 16) (w := 8) (by change 16 + 8 ≤ 24; decide) (by decide)
    change ((buffers a).offset + 16).toNat = (buffers a).offset.toNat + 16 at h
    rw [h]; have := e.geometry.aligned.2; omega
  have r41 := one_load8 e p41 (by decide) (src := 8) (dst := 6)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ eq41 16 rfl
    ((buffers a).offset + 16) rfl ⟨.inr rfl,align41,.inr (.inl (e.geometry.requestInside (d := 16) (by decide)))⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r41
  rw [read41] at r41
  let u42 := regStep load.actualEntry 104 u41 6 (BitVec.ofNat 64 ((StreamNew.decode (request a)).tag))
  have p42 : At (a := a) load u42 108 := r41.2
  have v42 : HasWord u42 6 (BitVec.ofNat 64 ((StreamNew.decode (request a)).tag)) := word_set (validReg _ (by decide)) _
  have fitW : (a.input.layout.base.slot i) + 32 + 8 ≤ (buffers a).extent := by omega
  have dst : ptr (buffers a) (a.input.layout.base.slot i) + 32 = ptr (buffers a) ((a.input.layout.base.slot i) + 32) := ptr_add _ _ 32
  have scope : canWrite (buffers a) (ptr (buffers a) ((a.input.layout.base.slot i) + 32)) 8 :=
    ⟨.inr rfl,e.geometry.stateAligned fitW (by have := k.aligned; omega),.inl (e.geometry.state fitW (by decide))⟩
  have slot : HasWord u42 20 (ptr (buffers a) (a.input.layout.base.slot i)) := ((k.slot.regKeep (by decide)).regKeep (by decide))
  have r42 := one_store8 e p42 (by decide) (base := 20) (src := 11)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ (BitVec.ofNat 64 ((StreamNew.decode (request a)).id)) (ptr (buffers a) ((a.input.layout.base.slot i) + 32))
    slot (v41.regKeep (by decide)) 32 rfl dst scope scope.2.1
  let u43 := storeStep load.actualEntry 108 u42 (a.physical (ptr (buffers a) ((a.input.layout.base.slot i) + 32))) 8 ((BitVec.ofNat 64 ((StreamNew.decode (request a)).id)).setWidth (8*8))
  have p43 : At (a := a) load u43 112 := r42.2
  obtain ⟨f,mem⟩ := store_at e (c.frame.mem (t := u42) p42.frame rfl) (t := u43) p43.frame scope (off := 108) (w := BitVec.ofNat 64 ((StreamNew.decode (request a)).id)) rfl
  have bound : (StreamNew.decode (request a)).id < 2^64 := idBound a
  obtain ⟨view,spill⟩ := c.stored e (t := u43) fitW bound mem
  have path := ((r40.1.append r41.1).append r42.1)
  simp only [observe,e.width,reg20 slot,List.cons_append,List.nil_append,reg8 eq40,reg8 eq41] at path
  refine ⟨u43,?_,⟨k.ok,⟨f,view,spill,((c.sp.regKeep (by decide)).regKeep (by decide)).storeKeep,
    ((c.state.regKeep (by decide)).regKeep (by decide)).storeKeep⟩,by rw [e.entry]; exact p43.pc,
    ((k.conn.regKeep (by decide)).regKeep (by decide)).storeKeep,slot.storeKeep⟩,(v41.regKeep (by decide)).storeKeep,v42.storeKeep⟩
  rw [identityLog,e.entry]
  exact path

def tagLog (p : Buffers) (l : Layout) (i : Nat) : List Event :=
  [⟨p.entry + 112, 4, [(.write, ptr p (l.base.slot i) + 40, 8)]⟩]

theorem tag_field (e : Loaded load a) (k : Building a i 3 s 112)
    (id : HasWord s 11 (BitVec.ofNat 64 ((StreamNew.decode (request a)).id)))
    (tag : HasWord s 6 (BitVec.ofNat 64 ((StreamNew.decode (request a)).tag))) :
    ∃ t, Runs a (tagLog (buffers a) a.input.layout i) s t ∧
      Building a i 4 t 116 ∧ HasWord t 11 (BitVec.ofNat 64 ((StreamNew.decode (request a)).id)) := by
  let c := k.control
  have room := Resources.room (p := buffers a) a.input
  have fit := room.slot i k.ok
  have p43 := c.atPC e (off := 112) k.pc
  have fitW : (a.input.layout.base.slot i) + 40 + 8 ≤ (buffers a).extent := by omega
  have dst : ptr (buffers a) (a.input.layout.base.slot i) + 40 = ptr (buffers a) ((a.input.layout.base.slot i) + 40) := ptr_add _ _ 40
  have scope : canWrite (buffers a) (ptr (buffers a) ((a.input.layout.base.slot i) + 40)) 8 :=
    ⟨.inr rfl,e.geometry.stateAligned fitW (by have := k.aligned; omega),.inl (e.geometry.state fitW (by decide))⟩
  have slot : HasWord s 20 (ptr (buffers a) (a.input.layout.base.slot i)) := k.slot
  have r43 := one_store8 e p43 (by decide) (base := 20) (src := 6)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ (BitVec.ofNat 64 ((StreamNew.decode (request a)).tag)) (ptr (buffers a) ((a.input.layout.base.slot i) + 40))
    slot tag 40 rfl dst scope scope.2.1
  let u44 := storeStep load.actualEntry 112 s (a.physical (ptr (buffers a) ((a.input.layout.base.slot i) + 40))) 8 ((BitVec.ofNat 64 ((StreamNew.decode (request a)).tag)).setWidth (8*8))
  have p44 : At (a := a) load u44 116 := r43.2
  obtain ⟨f,mem⟩ := store_at e (c.frame.mem (t := s) p43.frame rfl) (t := u44) p44.frame scope (off := 112) (w := BitVec.ofNat 64 ((StreamNew.decode (request a)).tag)) rfl
  have bound : (StreamNew.decode (request a)).tag < 2^64 := tagBound a
  obtain ⟨view,spill⟩ := c.stored e (t := u44) fitW bound mem
  have path := r43.1
  simp only [observe,e.width,reg20 slot,List.cons_append,List.nil_append] at path
  refine ⟨u44,?_,⟨k.ok,⟨f,view,spill,c.sp.storeKeep,
    c.state.storeKeep⟩,by rw [e.entry]; exact p44.pc,
    k.conn.storeKeep,slot.storeKeep⟩,id.storeKeep⟩
  rw [tagLog,e.entry]
  exact path

end Quic.StreamNew.RISCV64
