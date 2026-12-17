import Proofs.QuicStreamNewRISCV64Begin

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

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

variable {i n off : Nat}
open Quic.HeapAlloc (noBlock)

def ownerLog (p : Buffers) (l : Layout) (i : Nat) : List Event :=
  [⟨p.entry + 88, 4, [(.read, outputCell p, 8)]⟩,
   ⟨p.entry + 90, 4, [(.write, ptr p (l.base.slot i) + 8, 8)]⟩]

theorem owner_field (e : Loaded load a) (k : Building a i 0 s 88)
    (req : HasWord s 8 ((buffers a).offset))
    (got : mappedBytes (mapping a s) (outputCell (buffers a)) 8 = BitVec.ofNat 64 a.input.layout.owner) :
    ∃ t, Runs a (ownerLog (buffers a) a.input.layout i) s t ∧
      Building a i 1 t 94 ∧ HasWord t 8 ((buffers a).offset) := by
  let c := k.control
  have room := Resources.room (p := buffers a) a.input
  have fit := room.slot i k.ok
  have p36 := c.atPC e (off := 88) k.pc
  have out := outputCell_fit e
  have r36 := one_load8 e p36 (by decide) (src := 2) (dst := 10)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ c.sp 120 rfl
    (outputCell (buffers a)) rfl ⟨.inr rfl,out.aligned,.inr (.inr out.read)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r36
  rw [got] at r36
  let u37 := regStep load.actualEntry 88 s 10 (BitVec.ofNat 64 (a.input.layout.owner))
  have p37 : At (a := a) load u37 90 := r36.2
  have v37 : HasWord u37 10 (BitVec.ofNat 64 (a.input.layout.owner)) := word_set (validReg _ (by decide)) _
  have fitW : (a.input.layout.base.slot i) + 8 + 8 ≤ (buffers a).extent := by omega
  have dst : ptr (buffers a) (a.input.layout.base.slot i) + 8 = ptr (buffers a) ((a.input.layout.base.slot i) + 8) := ptr_add _ _ 8
  have scope : canWrite (buffers a) (ptr (buffers a) ((a.input.layout.base.slot i) + 8)) 8 :=
    ⟨.inr rfl,e.geometry.stateAligned fitW (by have := k.aligned; omega),.inl (e.geometry.state fitW (by decide))⟩
  have slot : HasWord u37 20 (ptr (buffers a) (a.input.layout.base.slot i)) := (k.slot.regKeep (by decide))
  have r37 := one_store8 e p37 (by decide) (base := 20) (src := 10)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ (BitVec.ofNat 64 (a.input.layout.owner)) (ptr (buffers a) ((a.input.layout.base.slot i) + 8))
    slot v37 8 rfl dst scope scope.2.1
  let u38 := storeStep load.actualEntry 90 u37 (a.physical (ptr (buffers a) ((a.input.layout.base.slot i) + 8))) 8 ((BitVec.ofNat 64 (a.input.layout.owner)).setWidth (8*8))
  have p38 : At (a := a) load u38 94 := r37.2
  obtain ⟨f,mem⟩ := store_at e (c.frame.mem (t := u37) p37.frame rfl) (t := u38) p38.frame scope (off := 90) (w := BitVec.ofNat 64 (a.input.layout.owner)) rfl
  have bound : a.input.layout.owner < 2^64 := by
    have : a.input.layout.owner < 65536 := Nat.lt_trans a.input.input.bounds.ownerBound a.input.input.bounds.connBound
    omega
  obtain ⟨view,spill⟩ := c.stored e (t := u38) fitW bound mem
  have path := (r36.1.append r37.1)
  simp only [observe,e.width,reg20 slot,List.cons_append,List.nil_append,reg2 c.sp] at path
  refine ⟨u38,?_,⟨k.ok,⟨f,view,spill,(c.sp.regKeep (by decide)).storeKeep,
    (c.state.regKeep (by decide)).storeKeep⟩,by rw [e.entry]; exact p38.pc,
    (k.conn.regKeep (by decide)).storeKeep,slot.storeKeep⟩,(req.regKeep (by decide)).storeKeep⟩
  rw [ownerLog,e.entry]
  exact path

def generationLog (p : Buffers) (l : Layout) (i : Nat) : List Event :=
  [⟨p.entry + 94, 4, [(.read, ptr p l.base.conn, 4)]⟩,
   ⟨p.entry + 98, 4, [(.write, ptr p (l.base.slot i) + 16, 8)]⟩]

theorem generation_field (e : Loaded load a) (k : Building a i 1 s 94)
    (req : HasWord s 8 ((buffers a).offset)) :
    ∃ t, Runs a (generationLog (buffers a) a.input.layout i) s t ∧
      Building a i 2 t 102 ∧ HasWord t 8 ((buffers a).offset) := by
  let c := k.control
  have room := Resources.room (p := buffers a) a.input
  have fit := room.slot i k.ok
  have p38 := c.atPC e (off := 94) k.pc
  have limit := room.connection
  have genFit : a.input.layout.base.conn + 4 ≤ (buffers a).extent := by omega
  have read := c.read4 e genFit
  rw [k.before (by omega)] at read
  have align : (ptr (buffers a) a.input.layout.base.conn).toNat % 4 = 0 := by
    rw [e.geometry.address genFit (by decide)]
    have := e.geometry.aligned.1
    have := connAligned a
    omega
  have r38 := one_load4 e p38 (by decide) (src := 9) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ k.conn 0 rfl
    (ptr (buffers a) a.input.layout.base.conn) (BitVec.add_zero _) ⟨.inl rfl,align,.inl (e.geometry.state genFit (by decide))⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r38
  rw [read] at r38
  let u39 := regStep load.actualEntry 94 s 5 (BitVec.ofNat 64 (readLE (original a) a.input.layout.base.conn 4))
  have p39 : At (a := a) load u39 98 := r38.2
  have v39 : HasWord u39 5 (BitVec.ofNat 64 (readLE (original a) a.input.layout.base.conn 4)) := word_set (validReg _ (by decide)) _
  have fitW : (a.input.layout.base.slot i) + 16 + 8 ≤ (buffers a).extent := by omega
  have dst : ptr (buffers a) (a.input.layout.base.slot i) + 16 = ptr (buffers a) ((a.input.layout.base.slot i) + 16) := ptr_add _ _ 16
  have scope : canWrite (buffers a) (ptr (buffers a) ((a.input.layout.base.slot i) + 16)) 8 :=
    ⟨.inr rfl,e.geometry.stateAligned fitW (by have := k.aligned; omega),.inl (e.geometry.state fitW (by decide))⟩
  have slot : HasWord u39 20 (ptr (buffers a) (a.input.layout.base.slot i)) := (k.slot.regKeep (by decide))
  have r39 := one_store8 e p39 (by decide) (base := 20) (src := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ (BitVec.ofNat 64 (readLE (original a) a.input.layout.base.conn 4)) (ptr (buffers a) ((a.input.layout.base.slot i) + 16))
    slot v39 16 rfl dst scope scope.2.1
  let u40 := storeStep load.actualEntry 98 u39 (a.physical (ptr (buffers a) ((a.input.layout.base.slot i) + 16))) 8 ((BitVec.ofNat 64 (readLE (original a) a.input.layout.base.conn 4)).setWidth (8*8))
  have p40 : At (a := a) load u40 102 := r39.2
  obtain ⟨f,mem⟩ := store_at e (c.frame.mem (t := u39) p39.frame rfl) (t := u40) p40.frame scope (off := 98) (w := BitVec.ofNat 64 (readLE (original a) a.input.layout.base.conn 4)) rfl
  have bound : readLE (original a) a.input.layout.base.conn 4 < 2^64 := by
    have := Quic.StreamDropRx.readLE_bound (original a) a.input.layout.base.conn 4
    omega
  obtain ⟨view,spill⟩ := c.stored e (t := u40) fitW bound mem
  have path := (r38.1.append r39.1)
  simp only [observe,e.width,reg20 slot,List.cons_append,List.nil_append,reg9 k.conn] at path
  refine ⟨u40,?_,⟨k.ok,⟨f,view,spill,(c.sp.regKeep (by decide)).storeKeep,
    (c.state.regKeep (by decide)).storeKeep⟩,by rw [e.entry]; exact p40.pc,
    (k.conn.regKeep (by decide)).storeKeep,slot.storeKeep⟩,(req.regKeep (by decide)).storeKeep⟩
  rw [generationLog,e.entry]
  exact path

end Quic.StreamNew.RISCV64
