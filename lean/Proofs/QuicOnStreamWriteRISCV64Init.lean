import Proofs.QuicOnStreamWriteRISCV64Attempt
import Proofs.QuicOnStreamWriteArena

noncomputable section
namespace Quic.OnStreamWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem carry_stack (e : Loaded load a) (m : Bytes) (c : Control a m s)
    (h : StackSame .linuxRV a.b (bytes a s) (bytes a t)) :
    Spill (saveBase a.b) (saved a) (bytes a t) := by
  intro j hj
  exact (h _ (save_cell e j hj).read).trans (c.spill j hj)

theorem reg20 {v : Address} (h : HasWord s 20 v) : reg s .x20 = v := by
  change s.regs.get? .x20 = some v at h
  simp [reg,h]

def initLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 128, 4, []⟩,
   ⟨p.entry + 130, 4, []⟩,
   ⟨p.entry + 134, 4, [(.write,chunkPtr p x,8)]⟩,
   ⟨p.entry + 138, 4, [(.write,chunkPtr p x + 8,8)]⟩]

theorem init_scope (e : Loaded load a) (room : Space a.x) :
    Scoped .linuxRV a.b (initLog a.b a.x) := by
  obtain ⟨head,len⟩ := e.input.chunkFields e.geometry room
  have size : (a.b.code .linuxRV).size = 244 := by rfl
  refine Scoped.cons (e.geometry.observed (d := 128) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 130) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 134) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl head.hit))) ?_
  refine Scoped.cons (e.geometry.observed (d := 138) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl len.hit))) ?_
  exact Scoped.empty

def initArena (a : Invocation) := placed a.b (original a) a.x.initialized

theorem init_chunk (e : Loaded load a) (c : Control a (allocatedArena a) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 128)) (live : Active a s)
    (value : HasWord s 10 (BitVec.ofNat 64 a.x.chunk)) (room : Space a.x) :
    ∃ t, Runs a (initLog a.b a.x) s t ∧ Control a (initArena a) t ∧ Active a t ∧
      t.regs.get? .PC = some (address (buffers a).entry 142) ∧ HasWord t 19 (BitVec.ofNat 64 a.x.chunk) ∧
      HasWord t 20 (chunkPtr a.b a.x) := by
  obtain ⟨head,len⟩ := e.input.chunkFields e.geometry room
  have p45 := c.atPC e (off := 128) pc
  have r45 := one_add e p45 (by decide) (lhs := 0) (rhs := 10) (dst := 19)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 _ rfl value rfl
  dsimp only at r45
  rw [BitVec.zero_add] at r45
  let u46 := regStep load.actualEntry 128 s 19 (BitVec.ofNat 64 a.x.chunk)
  have p46 : At (a := a) load u46 130 := r45.2
  have v46 : HasWord u46 19 (BitVec.ofNat 64 a.x.chunk) := word_set (validReg _ (by decide)) _
  have r46 := one_add e p46 (by decide) (lhs := 9) (rhs := 19) (dst := 20)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ (c.state.regKeep (by decide)) v46 rfl
  let u47 := regStep load.actualEntry 130 u46 20 (chunkPtr a.b a.x)
  have p47 : At (a := a) load u47 134 := r46.2
  have v47 : HasWord u47 20 (chunkPtr a.b a.x) := word_set (validReg _ (by decide)) _
  have one : canWrite a.b (chunkPtr a.b a.x) 8 :=
    ⟨.inr (.inr rfl),head.aligned,.inl head.hit⟩
  have r47 := one_store8 e p47 (by decide) (base := 20) (src := 0)
    (.inr (validReg _ (by decide))) (.inl rfl) _ 0 _ v47 rfl 0 rfl
    (by change chunkPtr a.b a.x + 0 = _; bv_omega) one head.aligned
  let u48 := storeStep load.actualEntry 134 u47 (a.physical (chunkPtr a.b a.x)) 8
    ((0#64).setWidth 64)
  have p48 : At (a := a) load u48 138 := r47.2
  obtain ⟨f47,m47⟩ := store_at e (c.frame.mem p47.frame rfl) p48.frame one (t := u48)
    (w := 0#64) (off := 134) rfl
  have cnt : HasWord u48 22 (BitVec.ofNat 64 a.x.count) := ((live.count.regKeep (by decide)).regKeep (by decide)).storeKeep
  have addr : HasWord u48 20 (chunkPtr a.b a.x) := v47.storeKeep
  have two : canWrite a.b (chunkPtr a.b a.x + 8) 8 :=
    ⟨.inr (.inr rfl),len.aligned,.inl len.hit⟩
  have r48 := one_store8 e p48 (by decide) (base := 20) (src := 22)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ _ addr cnt 8 rfl
    rfl two len.aligned
  let u49 := storeStep load.actualEntry 138 u48 (a.physical (chunkPtr a.b a.x + 8)) 8
    ((BitVec.ofNat 64 a.x.count).setWidth 64)
  have p49 : At (a := a) load u49 142 := r48.2
  obtain ⟨f48,m48⟩ := store_at e f47 p49.frame two (t := u49)
    (w := BitVec.ofNat 64 a.x.count) (off := 138) rfl
  obtain ⟨view1,same1⟩ := head.store e.geometry (orig := original a)
    (r := a.x.allocation.after a.x.arena) c.view (w := 0) (by decide) m47
  obtain ⟨view,same2⟩ := len.store e.geometry view1 e.input.smallCount m48
  have spill := carry_stack e _ c (t := u49) (same1.trans same2)
  refine ⟨u49,?_,⟨f48,view,spill,((c.sp.regKeep (by decide)).regKeep (by decide)).storeKeep.storeKeep,
    ((c.state.regKeep (by decide)).regKeep (by decide)).storeKeep.storeKeep,((c.event.regKeep (by decide)).regKeep (by decide)).storeKeep.storeKeep⟩,
    ⟨((live.ptr.regKeep (by decide)).regKeep (by decide)).storeKeep.storeKeep,cnt.storeKeep⟩,by rw [e.entry];exact p49.pc,
    (v46.regKeep (by decide)).storeKeep.storeKeep,addr.storeKeep⟩
  have run := (((r45.1.append r46.1).append r47.1).append r48.1)
  simp only [observe,e.width,List.cons_append,List.nil_append,reg20 v47,reg20 addr] at run
  rw [initLog,e.entry]
  exact run

end Quic.OnStreamWrite.RISCV64
