import Proofs.QuicStreamNewRISCV64Limits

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

def directLog (p : Buffers) (l : Layout) (i : Nat) : List Event :=
  [⟨p.entry + 144, 4, []⟩,
   ⟨p.entry + 148, 4, [(.read, ptr p l.base.conn + 2064, 8)]⟩]

theorem direct_field (e : Loaded load a) (k : Building a i 7 s 144)
    (sel : HasWord s 11 (selector a)) :
    ∃ t, Runs a (directLog (buffers a) a.input.layout i) s t ∧
      Building a i 7 t 152 ∧ HasWord t 11 (selector a) ∧
      HasWord t 5 (BitVec.ofNat 64 (readLE (original a) (a.input.layout.base.conn + 2064) 8)) ∧ HasWord t 31 (ptr (buffers a) a.input.layout.base.conn + 2047) := by
  let c := k.control
  have room := Resources.room (p := buffers a) a.input
  have fit := room.slot i k.ok
  have p53 := c.atPC e (off := 144) k.pc
  have limit54 := room.connection
  have fit54 : a.input.layout.base.conn + 2064 + 8 ≤ (buffers a).extent := by omega
  have read := c.read e fit54
  rw [k.before (by omega)] at read
  have r53 := one_addi e p53 (by decide) (src := 9) (dst := 31)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ k.conn 2047 rfl
  let u54 := regStep load.actualEntry 144 s 31 (ptr (buffers a) a.input.layout.base.conn + 2047)
  have p54 : At (a := a) load u54 148 := r53.2
  have v54 : HasWord u54 31 (ptr (buffers a) a.input.layout.base.conn + 2047) := word_set (validReg _ (by decide)) _
  have dst : ptr (buffers a) a.input.layout.base.conn + 2047 + 17 = ptr (buffers a) (a.input.layout.base.conn+2064) := by
    rw [BitVec.add_assoc]; exact ptr_add _ _ 2064
  have src : mappedBytes (mapping a u54) (ptr (buffers a) (a.input.layout.base.conn+2064)) 8 = BitVec.ofNat 64 (readLE (original a) (a.input.layout.base.conn + 2064) 8) := read
  have r54 := one_load8 e p54 (by decide) (src := 31) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ v54 17 rfl
    (ptr (buffers a) (a.input.layout.base.conn+2064)) dst ⟨.inr rfl,e.geometry.stateAligned fit54 (by have := connAligned a; omega),.inl (e.geometry.state fit54 (by decide))⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r54
  rw [src] at r54
  let u55 := regStep load.actualEntry 148 u54 5 (BitVec.ofNat 64 (readLE (original a) (a.input.layout.base.conn + 2064) 8))
  have p55 : At (a := a) load u55 152 := r54.2
  have v55 : HasWord u55 5 (BitVec.ofNat 64 (readLE (original a) (a.input.layout.base.conn + 2064) 8)) := word_set (validReg _ (by decide)) _
  have path := r53.1.append r54.1
  have ea : ptr (buffers a) a.input.layout.base.conn + 2047 + 17 = ptr (buffers a) a.input.layout.base.conn + 2064 := by
    rw [BitVec.add_assoc]; rfl
  simp only [observe,e.width,reg31 v54,ea,List.cons_append,List.nil_append] at path
  refine ⟨u55,?_,⟨k.ok,⟨c.frame.mem p55.frame rfl,c.view,c.spill,((c.sp.regKeep (by decide)).regKeep (by decide)),
    ((c.state.regKeep (by decide)).regKeep (by decide))⟩,by rw [e.entry]; exact p55.pc,
    ((k.conn.regKeep (by decide)).regKeep (by decide)),((k.slot.regKeep (by decide)).regKeep (by decide))⟩,((sel.regKeep (by decide)).regKeep (by decide)),v55,v54.regKeep (by decide)⟩
  rw [directLog,e.entry]
  exact path

def pendingLog (p : Buffers) (l : Layout) : List Event :=
  [⟨p.entry + 154, 4, [(.read, ptr p l.base.conn + 2072, 8)]⟩]

theorem credit_value (e : Loaded load a)
    (k : Building a i 7 s (if (StreamNew.decode (request a)).pending then 154 else 158))
    (v : HasWord s 5 (BitVec.ofNat 64 (readLE (original a) (a.input.layout.base.conn + 2064) 8))) (base : HasWord s 31 (ptr (buffers a) a.input.layout.base.conn + 2047)) :
    ∃ t, Runs a (if (StreamNew.decode (request a)).pending then pendingLog (buffers a) a.input.layout else []) s t ∧
      Building a i 7 t 158 ∧ HasWord t 5 (BitVec.ofNat 64 (credit a.input.layout (original a) (StreamNew.decode (request a)))) ∧
      HasWord t 31 (ptr (buffers a) a.input.layout.base.conn + 2047) := by
  unfold credit
  cases h : (StreamNew.decode (request a)).pending <;> simp only [h,if_true,if_false,Bool.false_eq_true] at k ⊢
  · exact ⟨s,.nil _,k,v,base⟩
  · let c := k.control
    have room := Resources.room (p := buffers a) a.input
    have fit := room.slot i k.ok
    have limit56 := room.connection
    have fit56 : a.input.layout.base.conn + 2072 + 8 ≤ (buffers a).extent := by omega
    have read := c.read e fit56
    rw [k.before (by omega)] at read
    have p56 := c.atPC e (off := 154) k.pc
    have dst : ptr (buffers a) a.input.layout.base.conn + 2047 + 25 = ptr (buffers a) (a.input.layout.base.conn+2072) := by
      rw [BitVec.add_assoc]; exact ptr_add _ _ 2072
    have r56 := one_load8 e p56 (by decide) (src := 31) (dst := 5)
      (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ base 25 rfl
      (ptr (buffers a) (a.input.layout.base.conn+2072)) dst ⟨.inr rfl,e.geometry.stateAligned fit56 (by have := connAligned a; omega),.inl (e.geometry.state fit56 (by decide))⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
    dsimp only at r56
    rw [read] at r56
    let u57 := regStep load.actualEntry 154 s 5 (BitVec.ofNat 64 (readLE (original a) (a.input.layout.base.conn + 2072) 8))
    have p57 : At (a := a) load u57 158 := r56.2
    have v57 : HasWord u57 5 (BitVec.ofNat 64 (readLE (original a) (a.input.layout.base.conn + 2072) 8)) := word_set (validReg _ (by decide)) _
    have path := r56.1
    have ea : ptr (buffers a) a.input.layout.base.conn + 2047 + 25 = ptr (buffers a) a.input.layout.base.conn + 2072 := by
      rw [BitVec.add_assoc]; rfl
    simp only [observe,e.width,reg31 base,ea] at path
    refine ⟨u57,?_,⟨k.ok,⟨c.frame.mem p57.frame rfl,c.view,c.spill,c.sp.regKeep (by decide),
      c.state.regKeep (by decide)⟩,by rw [e.entry]; exact p57.pc,
      k.conn.regKeep (by decide),k.slot.regKeep (by decide)⟩,v57,base.regKeep (by decide)⟩
    rw [pendingLog,e.entry]
    exact path

def creditLog (p : Buffers) (l : Layout) (i : Nat) : List Event :=
  [⟨p.entry + 158, 4, [(.write, ptr p (l.base.slot i) + 120, 8)]⟩]

theorem credit_field (e : Loaded load a) (k : Building a i 7 s 158)
    (v : HasWord s 5 (BitVec.ofNat 64 (credit a.input.layout (original a) (StreamNew.decode (request a))))) (base : HasWord s 31 (ptr (buffers a) a.input.layout.base.conn + 2047)) :
    ∃ t, Runs a (creditLog (buffers a) a.input.layout i) s t ∧
      Building a i 8 t 162 ∧ HasWord t 31 (ptr (buffers a) a.input.layout.base.conn + 2047) := by
  let c := k.control
  have room := Resources.room (p := buffers a) a.input
  have fit := room.slot i k.ok
  have p57 := c.atPC e (off := 158) k.pc
  have fitW : (a.input.layout.base.slot i) + 120 + 8 ≤ (buffers a).extent := by omega
  have dst : ptr (buffers a) (a.input.layout.base.slot i) + 120 = ptr (buffers a) ((a.input.layout.base.slot i) + 120) := ptr_add _ _ 120
  have scope : canWrite (buffers a) (ptr (buffers a) ((a.input.layout.base.slot i) + 120)) 8 :=
    ⟨.inr rfl,e.geometry.stateAligned fitW (by have := k.aligned; omega),.inl (e.geometry.state fitW (by decide))⟩
  have slot : HasWord s 20 (ptr (buffers a) (a.input.layout.base.slot i)) := k.slot
  have r57 := one_store8 e p57 (by decide) (base := 20) (src := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ (BitVec.ofNat 64 (credit a.input.layout (original a) (StreamNew.decode (request a)))) (ptr (buffers a) ((a.input.layout.base.slot i) + 120))
    slot v 120 rfl dst scope scope.2.1
  let u58 := storeStep load.actualEntry 158 s (a.physical (ptr (buffers a) ((a.input.layout.base.slot i) + 120))) 8 ((BitVec.ofNat 64 (credit a.input.layout (original a) (StreamNew.decode (request a)))).setWidth (8*8))
  have p58 : At (a := a) load u58 162 := r57.2
  obtain ⟨f,mem⟩ := store_at e (c.frame.mem (t := s) p57.frame rfl) (t := u58) p58.frame scope (off := 158) (w := BitVec.ofNat 64 (credit a.input.layout (original a) (StreamNew.decode (request a)))) rfl
  have bound : credit a.input.layout (original a) (StreamNew.decode (request a)) < 2^64 := eight_bound _ _
  obtain ⟨view,spill⟩ := c.stored e (t := u58) fitW bound mem
  have path := r57.1
  simp only [observe,e.width,reg20 slot,List.cons_append,List.nil_append] at path
  refine ⟨u58,?_,⟨k.ok,⟨f,view,spill,c.sp.storeKeep,
    c.state.storeKeep⟩,by rw [e.entry]; exact p58.pc,
    k.conn.storeKeep,slot.storeKeep⟩,base.storeKeep⟩
  rw [creditLog,e.entry]
  exact path

def priorLog (p : Buffers) (l : Layout) (i : Nat) : List Event :=
  [⟨p.entry + 162, 4, [(.read, ptr p l.base.conn + 2184, 8)]⟩,
   ⟨p.entry + 166, 4, [(.write, ptr p (l.base.slot i) + 24, 8)]⟩]

theorem prior_field (e : Loaded load a) (k : Building a i 8 s 162)
    (base : HasWord s 31 (ptr (buffers a) a.input.layout.base.conn + 2047)) :
    ∃ t, Runs a (priorLog (buffers a) a.input.layout i) s t ∧
      Building a i 9 t 170 := by
  let c := k.control
  have room := Resources.room (p := buffers a) a.input
  have fit := room.slot i k.ok
  have p58 := c.atPC e (off := 162) k.pc
  have limit58 := room.connection
  have fit58 : a.input.layout.base.conn + 2184 + 8 ≤ (buffers a).extent := by omega
  have read := c.read e fit58
  rw [k.before (by omega)] at read
  have dstR : ptr (buffers a) a.input.layout.base.conn + 2047 + 137 = ptr (buffers a) (a.input.layout.base.conn+2184) := by
    rw [BitVec.add_assoc]; exact ptr_add _ _ 2184
  have ea : ptr (buffers a) a.input.layout.base.conn + 2047 + 137 = ptr (buffers a) a.input.layout.base.conn + 2184 := by
    rw [BitVec.add_assoc]; rfl
  have r58 := one_load8 e p58 (by decide) (src := 31) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ base 137 rfl
    (ptr (buffers a) (a.input.layout.base.conn+2184)) dstR ⟨.inr rfl,e.geometry.stateAligned fit58 (by have := connAligned a; omega),.inl (e.geometry.state fit58 (by decide))⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r58
  rw [read] at r58
  let u59 := regStep load.actualEntry 162 s 5 (BitVec.ofNat 64 (readLE (original a) a.input.layout.base.root 8))
  have p59 : At (a := a) load u59 166 := r58.2
  have v59 : HasWord u59 5 (BitVec.ofNat 64 (readLE (original a) a.input.layout.base.root 8)) := word_set (validReg _ (by decide)) _
  have fitW : (a.input.layout.base.slot i) + 24 + 8 ≤ (buffers a).extent := by omega
  have dst : ptr (buffers a) (a.input.layout.base.slot i) + 24 = ptr (buffers a) ((a.input.layout.base.slot i) + 24) := ptr_add _ _ 24
  have scope : canWrite (buffers a) (ptr (buffers a) ((a.input.layout.base.slot i) + 24)) 8 :=
    ⟨.inr rfl,e.geometry.stateAligned fitW (by have := k.aligned; omega),.inl (e.geometry.state fitW (by decide))⟩
  have slot : HasWord u59 20 (ptr (buffers a) (a.input.layout.base.slot i)) := (k.slot.regKeep (by decide))
  have r59 := one_store8 e p59 (by decide) (base := 20) (src := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ (BitVec.ofNat 64 (readLE (original a) a.input.layout.base.root 8)) (ptr (buffers a) ((a.input.layout.base.slot i) + 24))
    slot v59 24 rfl dst scope scope.2.1
  let u60 := storeStep load.actualEntry 166 u59 (a.physical (ptr (buffers a) ((a.input.layout.base.slot i) + 24))) 8 ((BitVec.ofNat 64 (readLE (original a) a.input.layout.base.root 8)).setWidth (8*8))
  have p60 : At (a := a) load u60 170 := r59.2
  obtain ⟨f,mem⟩ := store_at e (c.frame.mem (t := u59) p59.frame rfl) (t := u60) p60.frame scope (off := 166) (w := BitVec.ofNat 64 (readLE (original a) a.input.layout.base.root 8)) rfl
  have bound : readLE (original a) a.input.layout.base.root 8 < 2^64 := eight_bound _ _
  obtain ⟨view,spill⟩ := c.stored e (t := u60) fitW bound mem
  have path := (r58.1.append r59.1)
  simp only [observe,e.width,reg20 slot,List.cons_append,List.nil_append,reg31 base,ea] at path
  refine ⟨u60,?_,⟨k.ok,⟨f,view,spill,(c.sp.regKeep (by decide)).storeKeep,
    (c.state.regKeep (by decide)).storeKeep⟩,by rw [e.entry]; exact p60.pc,
    (k.conn.regKeep (by decide)).storeKeep,slot.storeKeep⟩⟩
  rw [priorLog,e.entry]
  exact path

end Quic.StreamNew.RISCV64
