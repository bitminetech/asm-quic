import Proofs.QuicConnFreeRISCV64Grant
import Expected.QuicConnFreeRISCV64Complete
import Proofs.QuicHeapFreeRISCV64
import Proofs.RISCV64Resident
import Proofs.QuicConnFreeRISCV64Fetch

noncomputable section
namespace Quic.ConnFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.ConnFree.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def slotState (a : Invocation) (s : RAMMachine) (i : Nat) : Quic.StreamAt.RISCV64.CallState :=
  ⟨s,a.calls.slot.actualEntry,(ptr (buffers a) 928),(inputCell (buffers a)),
    outputCell (buffers a),a.physical (lookupOutput a),
    (Quic.StreamFree.word a.input.layout.base.table),(Quic.StreamFree.word i),(a.calls.slot.actualCall + 4)⟩

theorem slot_entry (e : Loaded load a) {i : Nat} (ok : i < a.input.layout.streams)
    (r : LookupReady a s a.calls.slot.actualEntry (a.calls.slot.actualCall + 4)
      (ptr (buffers a) 928) (inputCell (buffers a))
      (Quic.StreamFree.word a.input.layout.base.table) (Quic.StreamFree.word i)) :
    ∃ c : Quic.StreamAt.RISCV64.Context, c.p = slotState a s i ∧
      Quic.StreamAt.RISCV64.Entry a.calls.slot ⟨c,s⟩ ∧ check a .slot s := by
  have len := (sizes (buffers a)).slot
  have out := outputCell_fit e
  have t0 : Borrow .linuxRV (buffers a) (inputCell (buffers a))
      (outputCell (buffers a)) (ptr (buffers a) 928) := by
    have fit : 944 ≤ (buffers a).extent := a.input.room.metadata
    exact e.geometry.borrow out (by omega) (by decide)
  have t1 : Borrow .linuxRV (buffers a) (inputCell (buffers a))
      (outputCell (buffers a)) (inputCell (buffers a)) :=
    Borrow.stack (inputCell_fit e) (cells_apart e)
  have linked := (lookup_code e r.frame).slot_link
  obtain ⟨ts,tr,tu⟩ := lookup_input e r.frame t0
  obtain ⟨iscope,ir,iu⟩ := lookup_input e r.frame t1
  obtain ⟨status,mode,st,mprv,translation⟩ := e.translation _ r.frame.1
  have spec : ∀ d ∈ Quic.StreamAt.RISCV64.offsets, d < 20 ∧ d % 2 = 0 := by decide
  have align : Sail.BitVec.access (a.calls.slot.actualCall + 4) 0 = 0#1 := by
    rw [e.link.slotPC e.incoming.1,BitVec.add_assoc]
    exact address_aligned e 198 (by decide)
  have store := e.lookupStore _ r.frame.1
  conv at store => arg 2; rw [← lookup_dest]
  have separate : ∀ i < 8, ¬ protectedExceptOutput a
      (a.physical (lookupOutput a) + BitVec.ofNat 64 i).toNat :=
    fun i hi bad => bad i hi rfl
  have keep := r.frame.1.regs
  have code : (Region.mk (outputCell (buffers a)) 8).Disjoint
      ⟨a.calls.slot.actualEntry,20⟩ :=
    fun v dst src => e.geometry.stackApart _ (Part.member .slot _ _) v (submem out.read dst) src
  let c : Quic.StreamAt.RISCV64.Context :=
    ⟨slotState a s i,mapping a s,protectedExceptOutput a,lookupScope a,
      e.lookupPlatform _ r.frame.1,e.wordPlatform _ r.frame.1,separate,r.pc,r.arg0,r.arg1,r.arg2,r.link,
      frameBase (buffers a),r.sp,lookup_stack e,align,
      (keep .misa (by simp [duringCall,volatileReg,ScratchRegister])).symm.trans e.misa,
      (keep .senvcfg (by simp [duringCall,volatileReg,ScratchRegister])).symm.trans e.supervisor,
      (keep .menvcfg (by simp [duringCall,volatileReg,ScratchRegister])).symm.trans e.machine,
      (e.live _ r.frame.1).1,⟨status,st,mprv⟩,⟨mode,translation⟩,
      t0.aligned,t1.aligned,out.aligned,t0.valid,t1.valid,out.fit,e.geometry.leaf_valid .slot len,
      fun _ _ => trivial,fun _ _ => trivial,fun _ _ => trivial,t0.apart,t1.apart,code,
      fun d hd => lookup_even _ e.slotAligned _ (spec d hd).2,
      fun d hd => lookup_fetch e .slot (i := d) (spec d hd).1,e.slotFetch _ r.frame.1,
      ts,tr,tu,r.tableWord.symm,iscope,ir,iu,r.indexWord.symm,store⟩
  have entry : Quic.StreamAt.RISCV64.Entry a.calls.slot ⟨c,s⟩ :=
    ⟨rfl,rfl,e.slotAligned,⟨(a.input.arena e.geometry).lookup ok,r.state,rfl,
      e.geometry.output_state out.read⟩,rfl,linked⟩
  exact ⟨c,rfl,entry,fun _ => ⟨⟨c,s⟩,rfl,rfl,Or.inl ⟨rfl,entry⟩⟩⟩

end Quic.ConnFree.RISCV64
