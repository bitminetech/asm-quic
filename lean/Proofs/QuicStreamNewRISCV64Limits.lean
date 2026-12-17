import Proofs.QuicStreamNewRISCV64Choice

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

def oriLog (p : Buffers) : List Event :=
  [⟨p.entry + 122, 4, []⟩]

theorem flags_value (e : Loaded load a)
    (k : Building a i 4 s (if (StreamNew.decode (request a)).pending then 122 else 126))
    (sel : HasWord s 11 (selector a)) (mask : HasWord s 5 2) :
    ∃ t, Runs a (if (StreamNew.decode (request a)).pending then oriLog (buffers a) else []) s t ∧
      Building a i 4 t 126 ∧ HasWord t 11 (selector a) ∧ HasWord t 5 (BitVec.ofNat 64 ((if (StreamNew.decode (request a)).pending then 3 else 2))) := by
  cases h : (StreamNew.decode (request a)).pending <;> simp only [h,if_true,if_false,Bool.false_eq_true] at k ⊢
  · exact ⟨s,.nil _,k,sel,mask⟩
  · let c := k.control
    have p47 := c.atPC e (off := 122) k.pc
    have r47 := one_ori e p47 (by decide) (src := 5) (dst := 5)
      (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ mask 1 rfl
    let u48 := regStep load.actualEntry 122 s 5 3
    have p48 : At (a := a) load u48 126 := r47.2
    have path := r47.1
    simp only [observe,e.width] at path
    refine ⟨u48,?_,⟨k.ok,⟨c.frame.mem p48.frame rfl,c.view,c.spill,
      c.sp.regKeep (by decide),c.state.regKeep (by decide)⟩,
      by rw [e.entry]; exact p48.pc,k.conn.regKeep (by decide),k.slot.regKeep (by decide)⟩,
      sel.regKeep (by decide),word_set (validReg _ (by decide)) _⟩
    rw [oriLog,e.entry]
    exact path

def flagsLog (p : Buffers) (l : Layout) (i : Nat) : List Event :=
  [⟨p.entry + 126, 4, [(.write, ptr p (l.base.slot i) + 48, 8)]⟩]

theorem flags_field (e : Loaded load a) (k : Building a i 4 s 126)
    (sel : HasWord s 11 (selector a))
    (mask : HasWord s 5 (BitVec.ofNat 64 ((if (StreamNew.decode (request a)).pending then 3 else 2)))) :
    ∃ t, Runs a (flagsLog (buffers a) a.input.layout i) s t ∧
      Building a i 5 t 130 ∧ HasWord t 11 (selector a) := by
  let c := k.control
  have room := Resources.room (p := buffers a) a.input
  have fit := room.slot i k.ok
  have p48 := c.atPC e (off := 126) k.pc
  have fitW : (a.input.layout.base.slot i) + 48 + 8 ≤ (buffers a).extent := by omega
  have dst : ptr (buffers a) (a.input.layout.base.slot i) + 48 = ptr (buffers a) ((a.input.layout.base.slot i) + 48) := ptr_add _ _ 48
  have scope : canWrite (buffers a) (ptr (buffers a) ((a.input.layout.base.slot i) + 48)) 8 :=
    ⟨.inr rfl,e.geometry.stateAligned fitW (by have := k.aligned; omega),.inl (e.geometry.state fitW (by decide))⟩
  have slot : HasWord s 20 (ptr (buffers a) (a.input.layout.base.slot i)) := k.slot
  have r48 := one_store8 e p48 (by decide) (base := 20) (src := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ (BitVec.ofNat 64 ((if (StreamNew.decode (request a)).pending then 3 else 2))) (ptr (buffers a) ((a.input.layout.base.slot i) + 48))
    slot mask 48 rfl dst scope scope.2.1
  let u49 := storeStep load.actualEntry 126 s (a.physical (ptr (buffers a) ((a.input.layout.base.slot i) + 48))) 8 ((BitVec.ofNat 64 ((if (StreamNew.decode (request a)).pending then 3 else 2))).setWidth (8*8))
  have p49 : At (a := a) load u49 130 := r48.2
  obtain ⟨f,mem⟩ := store_at e (c.frame.mem (t := s) p48.frame rfl) (t := u49) p49.frame scope (off := 126) (w := BitVec.ofNat 64 ((if (StreamNew.decode (request a)).pending then 3 else 2))) rfl
  have bound : (if (StreamNew.decode (request a)).pending then 3 else 2) < 2^64 := by split <;> decide
  obtain ⟨view,spill⟩ := c.stored e (t := u49) fitW bound mem
  have path := r48.1
  simp only [observe,e.width,reg20 slot,List.cons_append,List.nil_append] at path
  refine ⟨u49,?_,⟨k.ok,⟨f,view,spill,c.sp.storeKeep,
    c.state.storeKeep⟩,by rw [e.entry]; exact p49.pc,
    k.conn.storeKeep,slot.storeKeep⟩,sel.storeKeep⟩
  rw [flagsLog,e.entry]
  exact path

def finalSizeLog (p : Buffers) (l : Layout) (i : Nat) : List Event :=
  [⟨p.entry + 130, 2, []⟩,
   ⟨p.entry + 132, 4, [(.write, ptr p (l.base.slot i) + 328, 8)]⟩]

theorem finalSize_field (e : Loaded load a) (k : Building a i 5 s 130)
    (sel : HasWord s 11 (selector a)) :
    ∃ t, Runs a (finalSizeLog (buffers a) a.input.layout i) s t ∧
      Building a i 6 t 136 ∧ HasWord t 11 (selector a) := by
  let c := k.control
  have room := Resources.room (p := buffers a) a.input
  have fit := room.slot i k.ok
  have p49 := c.atPC e (off := 130) k.pc
  have r49 := one_addi e p49 (by decide) (src := 0) (dst := 5)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 rfl (-1) rfl
  let u50 := regStep load.actualEntry 130 s 5 (-1)
  have p50 : At (a := a) load u50 132 := r49.2
  have v50 : HasWord u50 5 (BitVec.ofNat 64 noBlock) := word_set (validReg _ (by decide)) _
  have fitW : (a.input.layout.base.slot i) + 328 + 8 ≤ (buffers a).extent := by omega
  have dst : ptr (buffers a) (a.input.layout.base.slot i) + 328 = ptr (buffers a) ((a.input.layout.base.slot i) + 328) := ptr_add _ _ 328
  have scope : canWrite (buffers a) (ptr (buffers a) ((a.input.layout.base.slot i) + 328)) 8 :=
    ⟨.inr rfl,e.geometry.stateAligned fitW (by have := k.aligned; omega),.inl (e.geometry.state fitW (by decide))⟩
  have slot : HasWord u50 20 (ptr (buffers a) (a.input.layout.base.slot i)) := (k.slot.regKeep (by decide))
  have r50 := one_store8 e p50 (by decide) (base := 20) (src := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ (BitVec.ofNat 64 (noBlock)) (ptr (buffers a) ((a.input.layout.base.slot i) + 328))
    slot v50 328 rfl dst scope scope.2.1
  let u51 := storeStep load.actualEntry 132 u50 (a.physical (ptr (buffers a) ((a.input.layout.base.slot i) + 328))) 8 ((BitVec.ofNat 64 (noBlock)).setWidth (8*8))
  have p51 : At (a := a) load u51 136 := r50.2
  obtain ⟨f,mem⟩ := store_at e (c.frame.mem (t := u50) p50.frame rfl) (t := u51) p51.frame scope (off := 132) (w := BitVec.ofNat 64 (noBlock)) rfl
  have bound : noBlock < 2^64 := by decide
  obtain ⟨view,spill⟩ := c.stored e (t := u51) fitW bound mem
  have path := (r49.1.append r50.1)
  simp only [observe,e.width,reg20 slot,List.cons_append,List.nil_append] at path
  refine ⟨u51,?_,⟨k.ok,⟨f,view,spill,(c.sp.regKeep (by decide)).storeKeep,
    (c.state.regKeep (by decide)).storeKeep⟩,by rw [e.entry]; exact p51.pc,
    (k.conn.regKeep (by decide)).storeKeep,slot.storeKeep⟩,(sel.regKeep (by decide)).storeKeep⟩
  rw [finalSizeLog,e.entry]
  exact path

def receiveLog (p : Buffers) (l : Layout) (i : Nat) : List Event :=
  [⟨p.entry + 136, 4, [(.read, p.state + 128, 8)]⟩,
   ⟨p.entry + 140, 4, [(.write, ptr p (l.base.slot i) + 336, 8)]⟩]

theorem receive_field (e : Loaded load a) (k : Building a i 6 s 136)
    (sel : HasWord s 11 (selector a)) :
    ∃ t, Runs a (receiveLog (buffers a) a.input.layout i) s t ∧
      Building a i 7 t 144 ∧ HasWord t 11 (selector a) := by
  let c := k.control
  have room := Resources.room (p := buffers a) a.input
  have fit := room.slot i k.ok
  have p51 := c.atPC e (off := 136) k.pc
  have limit := room.metadata
  have fitR : 128 + 8 ≤ (buffers a).extent := by omega
  have read := c.read e fitR
  rw [k.before (by omega)] at read
  have r51 := one_load8 e p51 (by decide) (src := 25) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ c.state 128 rfl
    (ptr (buffers a) 128) rfl ⟨.inr rfl,e.geometry.stateAligned fitR (by decide),.inl (e.geometry.state fitR (by decide))⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r51
  rw [read] at r51
  let u52 := regStep load.actualEntry 136 s 5 (BitVec.ofNat 64 (readLE (original a) 128 8))
  have p52 : At (a := a) load u52 140 := r51.2
  have v52 : HasWord u52 5 (BitVec.ofNat 64 (readLE (original a) 128 8)) := word_set (validReg _ (by decide)) _
  have fitW : (a.input.layout.base.slot i) + 336 + 8 ≤ (buffers a).extent := by omega
  have dst : ptr (buffers a) (a.input.layout.base.slot i) + 336 = ptr (buffers a) ((a.input.layout.base.slot i) + 336) := ptr_add _ _ 336
  have scope : canWrite (buffers a) (ptr (buffers a) ((a.input.layout.base.slot i) + 336)) 8 :=
    ⟨.inr rfl,e.geometry.stateAligned fitW (by have := k.aligned; omega),.inl (e.geometry.state fitW (by decide))⟩
  have slot : HasWord u52 20 (ptr (buffers a) (a.input.layout.base.slot i)) := (k.slot.regKeep (by decide))
  have r52 := one_store8 e p52 (by decide) (base := 20) (src := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ (BitVec.ofNat 64 (readLE (original a) 128 8)) (ptr (buffers a) ((a.input.layout.base.slot i) + 336))
    slot v52 336 rfl dst scope scope.2.1
  let u53 := storeStep load.actualEntry 140 u52 (a.physical (ptr (buffers a) ((a.input.layout.base.slot i) + 336))) 8 ((BitVec.ofNat 64 (readLE (original a) 128 8)).setWidth (8*8))
  have p53 : At (a := a) load u53 144 := r52.2
  obtain ⟨f,mem⟩ := store_at e (c.frame.mem (t := u52) p52.frame rfl) (t := u53) p53.frame scope (off := 140) (w := BitVec.ofNat 64 (readLE (original a) 128 8)) rfl
  have bound : readLE (original a) 128 8 < 2^64 := eight_bound _ _
  obtain ⟨view,spill⟩ := c.stored e (t := u53) fitW bound mem
  have path := (r51.1.append r52.1)
  simp only [observe,e.width,reg20 slot,List.cons_append,List.nil_append,reg25 c.state] at path
  refine ⟨u53,?_,⟨k.ok,⟨f,view,spill,(c.sp.regKeep (by decide)).storeKeep,
    (c.state.regKeep (by decide)).storeKeep⟩,by rw [e.entry]; exact p53.pc,
    (k.conn.regKeep (by decide)).storeKeep,slot.storeKeep⟩,(sel.regKeep (by decide)).storeKeep⟩
  rw [receiveLog,e.entry]
  exact path

end Quic.StreamNew.RISCV64
