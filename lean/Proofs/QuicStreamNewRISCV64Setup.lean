import Proofs.QuicStreamNewRISCV64Place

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

variable {m : Bytes} {i : Nat} {v : Address}

def connCall (p : Buffers) : List Event :=
  [⟨p.entry + 76, 4, []⟩,
   ⟨p.entry + 80, 4, []⟩,
   ⟨p.entry + 82, 2, []⟩,
   ⟨p.entry + 84, 4, []⟩]

structure OwnerCall (a : Invocation) (s : RAMMachine) (m : Bytes) (base ret v : Address) : Prop extends Held a m s where
  pc : s.regs.get? .PC = some base
  link : s.regs.get? .x1 = some ret
  stack : HasWord s 2 (frameBase (buffers a))
  table : HasWord s 10 (ptr (buffers a) 912)
  arg : HasWord s 11 (inputCell (buffers a))
  out : HasWord s 12 (outputCell (buffers a))
  input : wordAt (bytes a s) (inputCell (buffers a)) = v

variable {base ret result : Address}

theorem OwnerCall.ready (e : Loaded load a) (c : OwnerCall a s m base ret v)
    (d : readLE m ConnAt.metadataOffset 8 = ConnAt.tableOffset) :
    LookupReady a s base ret (ptr (buffers a) 912) (inputCell (buffers a))
      (BitVec.ofNat 64 ConnAt.tableOffset) v := by
  have fit : ConnAt.metadataOffset + 8 ≤ (buffers a).extent := by
    have high : 944 ≤ (buffers a).extent := (Resources.room (p := buffers a) a.input).metadata
    unfold ConnAt.metadataOffset
    omega
  have table := c.read e fit
  rw [d] at table
  refine ⟨c.frame,c.pc,c.link,c.stack,c.state,c.table,c.arg,c.out,table,?_⟩
  exact (mappedWord (a := a) (s := s) (inputCell_fit e).fit rfl).trans c.input

theorem conn_site (e : Loaded load a) :
    a.calls.conn.actualCall = (buffers a).entry + BitVec.ofNat 64 84 := by
  rw [e.link.connPC e.incoming.1]
  have eq : (buffers a).entry = load.actualEntry := congrArg (·.actualEntry) e.caller
  rw [eq]
  rfl

theorem conn_setup (e : Loaded load a) (h : Staged a m s 76 v)
    (conn : HasWord s 9 (ptr (buffers a) a.input.layout.base.conn))
    (req : HasWord s 8 ((buffers a).offset))
    (slot : HasWord s 20 (ptr (buffers a) (a.input.layout.base.slot i))) :
    ∃ t, Runs a (connCall (buffers a)) s t ∧
      OwnerCall a t m a.calls.conn.actualEntry (a.calls.conn.actualCall + 4) v ∧
      HasWord t 8 ((buffers a).offset) ∧
      HasWord t 20 (ptr (buffers a) (a.input.layout.base.slot i)) := by
  let c := h.control
  have p0 : At (a := a) load s 76 := c.atPC e h.pc
  have r0 := one_addi e p0 (by decide) (src := 25) (dst := 10)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ c.state 912 rfl
  let u1 := regStep load.actualEntry 76 s 10 (ptr (buffers a) 912)
  have p1 : At (a := a) load u1 80 := r0.2
  have arg0 : HasWord u1 10 (ptr (buffers a) 912) := word_set (validReg _ (by decide)) _
  have sp1 : HasWord u1 2 (frameBase (buffers a)) := c.sp.regKeep (by decide)
  have r1 := one_addi e p1 (by decide) (src := 2) (dst := 11)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp1 112 rfl
  let u2 := regStep load.actualEntry 80 u1 11 (inputCell (buffers a))
  have p2 : At (a := a) load u2 82 := r1.2
  have arg1 : HasWord u2 11 (inputCell (buffers a)) := word_set (validReg _ (by decide)) _
  have sp2 : HasWord u2 2 (frameBase (buffers a)) := sp1.regKeep (by decide)
  have r2 := one_addi e p2 (by decide) (src := 2) (dst := 12)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp2 120 rfl
  let u3 := regStep load.actualEntry 82 u2 12 (outputCell (buffers a))
  have p3 : At (a := a) load u3 84 := r2.2
  have arg2 : HasWord u3 12 (outputCell (buffers a)) := word_set (validReg _ (by decide)) _
  have sp3 : HasWord u3 2 (frameBase (buffers a)) := sp2.regKeep (by decide)
  obtain ⟨r3,pc,frame,link⟩ := one_call e p3 (by decide) rfl (-37556) rfl _ (conn_target e) e.connAligned
  let t := callStep load.actualEntry 84 (buffers a).connEntry u3
  have held : Held a m t :=
    ⟨c.frame.mem frame rfl,c.view,c.spill,(((c.state.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide),
      (((conn.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)⟩
  refine ⟨t,?_,⟨held,pc,?_,sp3.callKeep (by decide),
    ((arg0.regKeep (by decide)).regKeep (by decide)).callKeep (by decide),(arg1.regKeep (by decide)).callKeep (by decide),
    arg2.callKeep (by decide),h.arg⟩,(((req.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide),(((slot.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)⟩
  · have run := ((r0.1.append r1.1).append r2.1).append r3
    simp only [observe,e.width,List.cons_append,List.nil_append] at run
    unfold connCall
    rw [e.entry]
    exact run
  · rw [conn_site e,BitVec.add_assoc]
    exact link

def indexCall (p : Buffers) : List Event :=
  [⟨p.entry + 176, 4, []⟩,
   ⟨p.entry + 180, 4, []⟩,
   ⟨p.entry + 182, 2, []⟩,
   ⟨p.entry + 184, 4, []⟩]

structure IndexCall (a : Invocation) (s : RAMMachine) (m : Bytes) (base ret v : Address) : Prop extends Held a m s where
  pc : s.regs.get? .PC = some base
  link : s.regs.get? .x1 = some ret
  stack : HasWord s 2 (frameBase (buffers a))
  table : HasWord s 10 (ptr (buffers a) 928)
  arg : HasWord s 11 (inputCell (buffers a))
  out : HasWord s 12 (outputCell (buffers a))
  input : wordAt (bytes a s) (inputCell (buffers a)) = v

variable {base ret result : Address}

theorem IndexCall.ready (e : Loaded load a) (c : IndexCall a s m base ret v)
    (d : readLE m StreamAt.metadataOffset 8 = a.input.layout.base.table) :
    LookupReady a s base ret (ptr (buffers a) 928) (inputCell (buffers a))
      (BitVec.ofNat 64 a.input.layout.base.table) v := by
  have fit : StreamAt.metadataOffset + 8 ≤ (buffers a).extent := by
    have high : 944 ≤ (buffers a).extent := (Resources.room (p := buffers a) a.input).metadata
    unfold StreamAt.metadataOffset
    omega
  have table := c.read e fit
  rw [d] at table
  refine ⟨c.frame,c.pc,c.link,c.stack,c.state,c.table,c.arg,c.out,table,?_⟩
  exact (mappedWord (a := a) (s := s) (inputCell_fit e).fit rfl).trans c.input

theorem index_site (e : Loaded load a) :
    a.calls.index.actualCall = (buffers a).entry + BitVec.ofNat 64 184 := by
  rw [e.link.indexPC e.incoming.1]
  have eq : (buffers a).entry = load.actualEntry := congrArg (·.actualEntry) e.caller
  rw [eq]
  rfl

theorem index_setup (e : Loaded load a) (h : Staged a m s 176 v)
    (conn : HasWord s 9 (ptr (buffers a) a.input.layout.base.conn)) :
    ∃ t, Runs a (indexCall (buffers a)) s t ∧
      IndexCall a t m a.calls.index.actualEntry (a.calls.index.actualCall + 4) v := by
  let c := h.control
  have p0 : At (a := a) load s 176 := c.atPC e h.pc
  have r0 := one_addi e p0 (by decide) (src := 25) (dst := 10)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ c.state 928 rfl
  let u1 := regStep load.actualEntry 176 s 10 (ptr (buffers a) 928)
  have p1 : At (a := a) load u1 180 := r0.2
  have arg0 : HasWord u1 10 (ptr (buffers a) 928) := word_set (validReg _ (by decide)) _
  have sp1 : HasWord u1 2 (frameBase (buffers a)) := c.sp.regKeep (by decide)
  have r1 := one_addi e p1 (by decide) (src := 2) (dst := 11)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp1 112 rfl
  let u2 := regStep load.actualEntry 180 u1 11 (inputCell (buffers a))
  have p2 : At (a := a) load u2 182 := r1.2
  have arg1 : HasWord u2 11 (inputCell (buffers a)) := word_set (validReg _ (by decide)) _
  have sp2 : HasWord u2 2 (frameBase (buffers a)) := sp1.regKeep (by decide)
  have r2 := one_addi e p2 (by decide) (src := 2) (dst := 12)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp2 120 rfl
  let u3 := regStep load.actualEntry 182 u2 12 (outputCell (buffers a))
  have p3 : At (a := a) load u3 184 := r2.2
  have arg2 : HasWord u3 12 (outputCell (buffers a)) := word_set (validReg _ (by decide)) _
  have sp3 : HasWord u3 2 (frameBase (buffers a)) := sp2.regKeep (by decide)
  obtain ⟨r3,pc,frame,link⟩ := one_call e p3 (by decide) rfl (-37560) rfl _ (index_target e) e.indexAligned
  let t := callStep load.actualEntry 184 (buffers a).indexEntry u3
  have held : Held a m t :=
    ⟨c.frame.mem frame rfl,c.view,c.spill,(((c.state.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide),
      (((conn.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)⟩
  refine ⟨t,?_,⟨held,pc,?_,sp3.callKeep (by decide),
    ((arg0.regKeep (by decide)).regKeep (by decide)).callKeep (by decide),(arg1.regKeep (by decide)).callKeep (by decide),
    arg2.callKeep (by decide),h.arg⟩⟩
  · have run := ((r0.1.append r1.1).append r2.1).append r3
    simp only [observe,e.width,List.cons_append,List.nil_append] at run
    unfold indexCall
    rw [e.entry]
    exact run
  · rw [index_site e,BitVec.add_assoc]
    exact link

end Quic.StreamNew.RISCV64
