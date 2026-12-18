import Proofs.QuicOnResetStreamRISCV64PeerCode


noncomputable section
namespace Quic.OnResetStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnResetStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def chargeLog (p : Buffers) (sent counter : Address) : List Event :=
  [⟨p.entry + 98, 4, [(.read,p.request+24,8)]⟩,
   ⟨p.entry + 102, 4, [(.read,sent,8)]⟩,
   ⟨p.entry + 106, 4, []⟩,
   ⟨p.entry + 110, 4, []⟩,
   ⟨p.entry + 114, 4, [(.read,counter,8)]⟩,
   ⟨p.entry + 118, 2, []⟩,
   ⟨p.entry + 120, 4, []⟩,
   ⟨p.entry + 124, 4, [(.write,counter,8)]⟩]

def differenceLog (p : Buffers) (sent : Address) : List Event :=
  [⟨p.entry + 98, 4, [(.read,p.request+24,8)]⟩,
   ⟨p.entry + 102, 4, [(.read,sent,8)]⟩,
   ⟨p.entry + 106, 4, []⟩]

def increaseLog (p : Buffers) (counter : Address) : List Event :=
  [⟨p.entry + 110, 4, []⟩,
   ⟨p.entry + 114, 4, [(.read,counter,8)]⟩,
   ⟨p.entry + 118, 2, []⟩,
   ⟨p.entry + 120, 4, []⟩,
   ⟨p.entry + 124, 4, [(.write,counter,8)]⟩]

theorem difference (e : Loaded load a) (k : Active a s 98)
    (nz : (resolved a.input).offset ≠ 0)
    (read : wordAt (bytes a s) (location a.input 312) = deliveredWord a.input) :
    ∃ t, Runs a (differenceLog a.b (location a.input 312)) s t ∧ Active a t 110 ∧
      HasWord t 28 (sizeWord a.input) ∧ HasWord t 6 (sizeWord a.input - deliveredWord a.input) ∧
      bytes a t = bytes a s := by
  have c := k.base
  have g := e.geometry
  have d := deliveredCell a.input g nz
  have p35 := c.atPC e k.pc
  have finalSize := sizeRead a.input g (Framed.requestSame e c.frame)
  have r35 := one_load8 e p35 (by decide) (src := 19) (dst := 28)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ k.inputAddr 24 rfl (a.b.request+24) rfl
    ⟨.inr (.inr rfl),g.sizeCell.align,.inl g.sizeCell.hit⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r35
  rw [mappedWord (a := a) (s := s) g.sizeCell.fit (show bytes a s = bytes a s from rfl),finalSize] at r35
  let u36 := regStep load.actualEntry 98 s 28 (sizeWord a.input)
  have p36 : At (a := a) load u36 102 := r35.2
  have v36 : HasWord u36 28 (sizeWord a.input) := word_set (validReg _ (by decide)) _
  have r36 := one_load8 e p36 (by decide) (src := 20) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ (k.ptr.regKeep (by decide)) 312 rfl (location a.input 312) rfl
    ⟨.inr (.inr rfl),d.align,.inr (.inl d.hit)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r36
  rw [mappedWord (a := a) (s := u36) d.fit (show bytes a u36 = bytes a s from rfl),read] at r36
  let u37 := regStep load.actualEntry 102 u36 5 (deliveredWord a.input)
  have p37 : At (a := a) load u37 106 := r36.2
  have v37 : HasWord u37 5 (deliveredWord a.input) := word_set (validReg _ (by decide)) _
  have r37 := one_sub e p37 (by decide) (lhs := 28) (rhs := 5) (dst := 6)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ (v36.regKeep (by decide)) v37 rfl
  let u38 := regStep load.actualEntry 106 u37 6 (sizeWord a.input - deliveredWord a.input)
  have p38 : At (a := a) load u38 110 := r37.2
  have v38 : HasWord u38 6 (sizeWord a.input - deliveredWord a.input) := word_set (validReg _ (by decide)) _
  have adr35 : reg s .x19 = a.b.request := by
    have hw : s.regs.get? .x19 = some (a.b.request) := k.inputAddr
    simp [reg,hw]
  have adr36 : reg u36 .x20 = pointer a.input := by
    have hw : u36.regs.get? .x20 = some (pointer a.input) := (k.ptr.regKeep (by decide))
    simp [reg,hw]
  refine ⟨u38,?_,⟨⟨c.frame.mem p38.frame rfl,fun _ _ => rfl,c.spill,(((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide))⟩,?_,
    (((k.state.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)),
    (((k.output.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)),
    (((k.inputAddr.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)),
    (((k.ptr.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)),
    (((k.owner.regKeep (by decide)).regKeep (by decide)).regKeep (by decide))⟩,((v36.regKeep (by decide)).regKeep (by decide)),v38,rfl⟩
  · have run := ((r35.1.append r36.1).append r37.1)
    simp only [observe,e.width,List.cons_append,List.nil_append,adr35,adr36] at run
    unfold differenceLog
    rw [e.entry]
    exact run
  · rw [e.entry]; exact p38.pc

def sumLog (p : Buffers) (counter : Address) : List Event :=
  [⟨p.entry + 110, 4, []⟩,
   ⟨p.entry + 114, 4, [(.read,counter,8)]⟩,
   ⟨p.entry + 118, 2, []⟩]

def saveTotalLog (p : Buffers) (counter : Address) : List Event :=
  [⟨p.entry + 120, 4, []⟩,
   ⟨p.entry + 124, 4, [(.write,counter,8)]⟩]

theorem sumTotal (e : Loaded load a) (k : Active a s 110)
    (nz : (resolved a.input).offset ≠ 0) (sz : HasWord s 28 (sizeWord a.input))
    (diff : HasWord s 6 (sizeWord a.input - deliveredWord a.input))
    (amount : wordAt (bytes a s) (totalAddress a.input) = priorTotal a.input) :
    ∃ t, Runs a (sumLog a.b (totalAddress a.input)) s t ∧ Active a t 120 ∧
      HasWord t 28 (sizeWord a.input) ∧
      HasWord t 7 (newTotal a.input) ∧ bytes a t = bytes a s := by
  have c := k.base
  have g := e.geometry
  have f := totalCell a.input g nz
  have p38 := c.atPC e k.pc
  have eq : connection a.input + 2047 + 97 = totalAddress a.input := by
    rw [BitVec.add_assoc]; rfl
  have r38 := one_addi e p38 (by decide) (src := 21) (dst := 31)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ k.owner 2047 rfl
  let u39 := regStep load.actualEntry 110 s 31 (connection a.input + 2047)
  have p39 : At (a := a) load u39 114 := r38.2
  have v39 : HasWord u39 31 (connection a.input + 2047) := word_set (validReg _ (by decide)) _
  have r39 := one_load8 e p39 (by decide) (src := 31) (dst := 7)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ v39 97 rfl (totalAddress a.input) eq
    ⟨.inr (.inr rfl),f.align,.inr (.inl f.hit)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r39
  rw [mappedWord (a := a) (s := u39) f.fit (show bytes a u39 = bytes a s from rfl),amount] at r39
  let u40 := regStep load.actualEntry 114 u39 7 (priorTotal a.input)
  have p40 : At (a := a) load u40 118 := r39.2
  have v40 : HasWord u40 7 (priorTotal a.input) := word_set (validReg _ (by decide)) _
  have r40 := one_add e p40 (by decide) (lhs := 7) (rhs := 6) (dst := 7)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ v40 ((diff.regKeep (by decide)).regKeep (by decide)) rfl
  let u41 := regStep load.actualEntry 118 u40 7 (newTotal a.input)
  have p41 : At (a := a) load u41 120 := r40.2
  have v41 : HasWord u41 7 (newTotal a.input) := word_set (validReg _ (by decide)) _
  have adr39 : reg u39 .x31 = connection a.input + 2047 := by
    have hw : u39.regs.get? .x31 = some (connection a.input + 2047) := v39
    simp [reg,hw]
  refine ⟨u41,?_,⟨⟨c.frame.mem p41.frame rfl,fun _ _ => rfl,c.spill,(((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide))⟩,?_,
    (((k.state.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)),
    (((k.output.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)),
    (((k.inputAddr.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)),
    (((k.ptr.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)),
    (((k.owner.regKeep (by decide)).regKeep (by decide)).regKeep (by decide))⟩,(((sz.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)),v41,rfl⟩
  · have run := ((r38.1.append r39.1).append r40.1)
    simp only [observe,e.width,List.cons_append,List.nil_append,adr39,eq] at run
    unfold sumLog
    rw [e.entry]
    exact run
  · rw [e.entry]; exact p41.pc

theorem saveTotal (e : Loaded load a) (k : Active a s 120)
    (nz : (resolved a.input).offset ≠ 0) (sz : HasWord s 28 (sizeWord a.input))
    (value : HasWord s 7 (newTotal a.input)) :
    ∃ t, Runs a (saveTotalLog a.b (totalAddress a.input)) s t ∧ Active a t 128 ∧
      HasWord t 28 (sizeWord a.input) ∧
      bytes a t = written (bytes a s) (totalAddress a.input) (newTotal a.input) := by
  have c := k.base
  have g := e.geometry
  have f := totalCell a.input g nz
  have p41 := c.atPC e k.pc
  have eq : connection a.input + 2047 + 97 = totalAddress a.input := by
    rw [BitVec.add_assoc]; rfl
  have r41 := one_addi e p41 (by decide) (src := 21) (dst := 31)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ k.owner 2047 rfl
  let u42 := regStep load.actualEntry 120 s 31 (connection a.input + 2047)
  have p42 : At (a := a) load u42 124 := r41.2
  have v42 : HasWord u42 31 (connection a.input + 2047) := word_set (validReg _ (by decide)) _
  have adr42 : reg u42 .x31 = connection a.input + 2047 := by
    have hw : u42.regs.get? .x31 = some (connection a.input + 2047) := v42
    simp [reg,hw]
  have allowed : canWrite a.b (totalAddress a.input) 8 := ⟨.inr (.inr rfl),f.align,.inr (.inl f.hit)⟩
  have step := one_store8 e p42 (by decide) (base := 31) (src := 7)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (newTotal a.input) _ v42 (value.regKeep (by decide)) 97 rfl eq allowed f.align
  let t := storeStep load.actualEntry 124 u42 (a.physical (totalAddress a.input)) 8
    ((newTotal a.input).setWidth (8*8))
  have pt : At (a := a) load t 128 := step.2
  have mem : bytes a t = written (bytes a s) (totalAddress a.input) (newTotal a.input) :=
    store_bytes (s := u42) e f.fit allowed (newTotal a.input)
  have frame := c.frame.word pt.frame allowed mem
  have spill : Spill (saveBase (buffers a)) (saved a) (bytes a t) := by
    rw [mem]
    intro i hi
    exact (arena_preserves f.hit (g.stateApart (by simp)) (save_cell e i hi).read _ _).trans
      (c.spill i hi)
  refine ⟨t,?_,⟨⟨frame,fun _ _ => rfl,spill,(c.sp.regKeep (by decide)).storeKeep⟩,?_,
    (k.state.regKeep (by decide)).storeKeep,
    (k.output.regKeep (by decide)).storeKeep,
    (k.inputAddr.regKeep (by decide)).storeKeep,
    (k.ptr.regKeep (by decide)).storeKeep,
    (k.owner.regKeep (by decide)).storeKeep⟩,(sz.regKeep (by decide)).storeKeep,mem⟩
  · have run := r41.1.append step.1
    simp only [observe,e.width,List.cons_append,List.nil_append,adr42,eq] at run
    unfold saveTotalLog
    rw [e.entry]
    exact run
  · rw [e.entry]
    exact pt.pc

theorem charge (e : Loaded load a) (k : Active a s 98) (nz : (resolved a.input).offset ≠ 0)
    {m : Bytes}
    (same : PeerStream.Registered.Agree a.b.extent (view m a.b.state) (creditArena a.input))
    (mem : bytes a s = withCode a.input m) :
    ∃ t, Runs a (chargeLog a.b (location a.input 312) (totalAddress a.input)) s t ∧
      Active a t 128 ∧ HasWord t 28 (sizeWord a.input) ∧
      bytes a t = written (bytes a s) (totalAddress a.input) (newTotal a.input) := by
  have g := e.geometry
  have read : wordAt (bytes a s) (location a.input 312) = deliveredWord a.input := by
    rw [mem]; exact deliveryRead a.input g nz same
  obtain ⟨u,left,active,sz,diff,unchanged⟩ := difference e k nz read
  have amount : wordAt (bytes a u) (totalAddress a.input) = priorTotal a.input := by
    rw [unchanged,mem]; exact totalRead a.input g nz same
  obtain ⟨v,mid,ready,size,value,eq⟩ := sumTotal e active nz sz diff amount
  obtain ⟨t,right,after,finalSize,eff⟩ := saveTotal e ready nz size value
  rw [eq,unchanged] at eff
  exact ⟨t,(left.append mid).append right,after,finalSize,eff⟩

end Quic.OnResetStream.RISCV64
