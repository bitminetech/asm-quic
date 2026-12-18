import Proofs.QuicOnResetStreamRISCV64Charge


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

def sizeStoreLog (p : Buffers) (loc : Address) : List Event :=
  [⟨p.entry + 128, 4, [(.write,loc,8)]⟩]

theorem sizeStore (e : Loaded load a) (k : Active a s 128)
    (nz : (resolved a.input).offset ≠ 0)
    (value : HasWord s 28 (sizeWord a.input)) :
    ∃ t, Runs a (sizeStoreLog a.b (location a.input 312)) s t ∧ Active a t 132 ∧
      bytes a t = written (bytes a s) (location a.input 312) (sizeWord a.input) := by
  have g := e.geometry
  have c := k.base
  have pc := k.pc
  have f := deliveredCell a.input g nz
  have p43 := c.atPC e pc
  have adr43 : reg s .x20 = pointer a.input := by
    have hw : s.regs.get? .x20 = some (pointer a.input) := k.ptr
    simp [reg,hw]
  have allowed : canWrite a.b (location a.input 312) 8 := ⟨.inr (.inr rfl),f.align,.inr (.inl f.hit)⟩
  have step := one_store8 e p43 (by decide) (base := 20) (src := 28)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (sizeWord a.input) _ k.ptr value 312 rfl rfl allowed f.align
  let t := storeStep load.actualEntry 128 s (a.physical (location a.input 312)) 8
    ((sizeWord a.input).setWidth (8*8))
  have pt : At (a := a) load t 132 := step.2
  have mem : bytes a t = written (bytes a s) (location a.input 312) (sizeWord a.input) :=
    store_bytes (s := s) e f.fit allowed (sizeWord a.input)
  have frame := c.frame.word pt.frame allowed mem
  have spill : Spill (saveBase (buffers a)) (saved a) (bytes a t) := by
    rw [mem]
    intro i hi
    exact (arena_preserves f.hit (g.stateApart (by simp)) (save_cell e i hi).read _ _).trans
      (c.spill i hi)
  refine ⟨t,?_,⟨⟨frame,fun _ _ => rfl,spill,c.sp.storeKeep⟩,?_,
    k.state.storeKeep,
    k.output.storeKeep,
    k.inputAddr.storeKeep,
    k.ptr.storeKeep,
    k.owner.storeKeep⟩,mem⟩
  · have run := step.1
    simp only [observe,e.width,List.cons_append,List.nil_append,adr43] at run
    unfold sizeStoreLog
    rw [e.entry]
    exact run
  · rw [e.entry]
    exact pt.pc

def signalLog (p : Buffers) (loc : Address) : List Event :=
  [⟨p.entry + 132, 4, [(.read,loc,8)]⟩,
   ⟨p.entry + 136, 4, []⟩,
   ⟨p.entry + 140, 4, []⟩,
   ⟨p.entry + 144, 4, [(.write,loc,8)]⟩]

def bitsLog (p : Buffers) (loc : Address) : List Event :=
  [⟨p.entry + 132, 4, [(.read,loc,8)]⟩,
   ⟨p.entry + 136, 4, []⟩,
   ⟨p.entry + 140, 4, []⟩]

def emitLog (p : Buffers) (loc : Address) : List Event :=
  [⟨p.entry + 144, 4, [(.write,loc,8)]⟩]

theorem bits (e : Loaded load a) (k : Active a s 132)
    (nz : (resolved a.input).offset ≠ 0)
    (read : wordAt (bytes a s) (location a.input 48) = flags a.input) :
    ∃ t, Runs a (bitsLog a.b (location a.input 48)) s t ∧ Active a t 144 ∧
      HasWord t 5 (notify a.input) ∧ bytes a t = bytes a s := by
  have g := e.geometry
  have c := k.base
  have pc := k.pc
  have f := field a.input g nz 48 (by decide) (by decide)
  have p44 := c.atPC e pc
  have r44 := one_load8 e p44 (by decide) (src := 20) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ k.ptr 48 rfl (location a.input 48) rfl
    ⟨.inr (.inr rfl),f.aligned,.inr (.inl f.scope)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r44
  rw [mappedWord (a := a) (s := s) f.fit (show bytes a s = bytes a s from rfl),read] at r44
  let u45 := regStep load.actualEntry 132 s 5 (flags a.input)
  have p45 : At (a := a) load u45 136 := r44.2
  have v45 : HasWord u45 5 (flags a.input) := word_set (validReg _ (by decide)) _
  have r45 := one_ori e p45 (by decide) (src := 5) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ v45 264 rfl
  let u46 := regStep load.actualEntry 136 u45 5 (flags a.input ||| 264)
  have p46 : At (a := a) load u46 140 := r45.2
  have v46 : HasWord u46 5 (flags a.input ||| 264) := word_set (validReg _ (by decide)) _
  have r46 := one_andi e p46 (by decide) (src := 5) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ v46 (-5) rfl
  let u47 := regStep load.actualEntry 140 u46 5 (notify a.input)
  have p47 : At (a := a) load u47 144 := r46.2
  have v47 : HasWord u47 5 (notify a.input) := word_set (validReg _ (by decide)) _
  have adr44 : reg s .x20 = pointer a.input := by
    have hw : s.regs.get? .x20 = some (pointer a.input) := k.ptr
    simp [reg,hw]
  refine ⟨u47,?_,⟨⟨c.frame.mem p47.frame rfl,fun _ _ => rfl,c.spill,(((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide))⟩,?_,
    (((k.state.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)),
    (((k.output.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)),
    (((k.inputAddr.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)),
    (((k.ptr.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)),
    (((k.owner.regKeep (by decide)).regKeep (by decide)).regKeep (by decide))⟩,v47,rfl⟩
  · have run := ((r44.1.append r45.1).append r46.1)
    simp only [observe,e.width,List.cons_append,List.nil_append,adr44] at run
    unfold bitsLog
    rw [e.entry]
    exact run
  · rw [e.entry]; exact p47.pc

theorem emit (e : Loaded load a) (k : Active a s 144)
    (nz : (resolved a.input).offset ≠ 0) (value : HasWord s 5 (notify a.input)) :
    ∃ t, Runs a (emitLog a.b (location a.input 48)) s t ∧ Active a t 148 ∧
      bytes a t = written (bytes a s) (location a.input 48) (notify a.input) := by
  have c := k.base
  have g := e.geometry
  have f := field a.input g nz 48 (by decide) (by decide)
  have p47 := c.atPC e k.pc
  have adr47 : reg s .x20 = pointer a.input := by
    have hw : s.regs.get? .x20 = some (pointer a.input) := k.ptr
    simp [reg,hw]
  have allowed : canWrite a.b (location a.input 48) 8 := ⟨.inr (.inr rfl),f.aligned,.inr (.inl f.scope)⟩
  have step := one_store8 e p47 (by decide) (base := 20) (src := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (notify a.input) _ k.ptr value 48 rfl rfl allowed f.aligned
  let t := storeStep load.actualEntry 144 s (a.physical (location a.input 48)) 8
    ((notify a.input).setWidth (8*8))
  have pt : At (a := a) load t 148 := step.2
  have mem : bytes a t = written (bytes a s) (location a.input 48) (notify a.input) :=
    store_bytes (s := s) e f.fit allowed (notify a.input)
  have frame := c.frame.word pt.frame allowed mem
  have spill : Spill (saveBase (buffers a)) (saved a) (bytes a t) := by
    rw [mem]
    intro i hi
    exact (arena_preserves f.scope (g.stateApart (by simp)) (save_cell e i hi).read _ _).trans
      (c.spill i hi)
  refine ⟨t,?_,⟨⟨frame,fun _ _ => rfl,spill,c.sp.storeKeep⟩,?_,
    k.state.storeKeep,
    k.output.storeKeep,
    k.inputAddr.storeKeep,
    k.ptr.storeKeep,
    k.owner.storeKeep⟩,mem⟩
  · have run := step.1
    simp only [observe,e.width,List.cons_append,List.nil_append,adr47] at run
    unfold emitLog
    rw [e.entry]
    exact run
  · rw [e.entry]
    exact pt.pc

theorem signal (e : Loaded load a) (k : Active a s 132)
    (nz : (resolved a.input).offset ≠ 0)
    (read : wordAt (bytes a s) (location a.input 48) = flags a.input) :
    ∃ t, Runs a (signalLog a.b (location a.input 48)) s t ∧ Active a t 148 ∧
      bytes a t = written (bytes a s) (location a.input 48) (notify a.input) := by
  obtain ⟨u,left,active,mask,eq⟩ := bits e k nz read
  obtain ⟨t,right,after,store⟩ := emit e active nz mask
  rw [eq] at store
  exact ⟨t,left.append right,after,store⟩

end Quic.OnResetStream.RISCV64
