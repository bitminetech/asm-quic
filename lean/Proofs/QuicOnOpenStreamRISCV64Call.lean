import Proofs.QuicOnOpenStreamRISCV64Header

noncomputable section
namespace Quic.OnOpenStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def callStep (base : Address) (off : Nat) (dest : Address) (s : RAMMachine) : RAMMachine :=
  put (put (put (stage base off s) .nextPC dest) .x1 (address base (off+4))) .PC dest

theorem one_call (e : Loaded load a) {i : Nat} (h : At (a := a) load s i)
    (site : i ∈ rvSites) (width : instructionWidth i = 4)
    (delta : BitVec 21) (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt i)) =
      .JAL (delta, r 1)) (dest : Address)
    (target : (buffers a).entry + BitVec.ofNat 64 i + sign_extend (m := 64) delta = dest)
    (align : dest.toNat % 4 = 0) :
    let t := callStep load.actualEntry i dest s
    Runs a [observe (address load.actualEntry i) i s] s t ∧
      t.regs.get? .PC = some dest ∧ CallFrame a t ∧
      t.regs.get? .x1 = some (address (buffers a).entry (i+4)) := by
  let st := stage load.actualEntry i s
  have f := h.frame.trans (stage_frame a load.actualEntry i s)
  have pc : st.regs.get? .PC = some (address load.actualEntry i) :=
    (read_put_other _ _ _ _ (by decide)).trans h.pc
  have next : st.regs.get? .nextPC = some (address load.actualEntry (i+4)) := by
    unfold st stage
    rw [read_put,address,address,width,BitVec.add_assoc,BitVec.ofNat_add]
  have aligned : Sail.BitVec.access dest 0 = 0#1 := halfword_aligned_of_toNat _ (by omega)
  rw [e.entry] at target
  change address load.actualEntry i + sign_extend (m := 64) delta = dest at target
  have effect := callEffect st _ _ delta pc next (target.symm ▸ aligned) (e.controls _ f).2.1
  rw [target] at effect
  have ran := retire_linked_at e h site dest (after :=
    put (put st .nextPC dest) .x1 (address load.actualEntry (i+4))) (by
      unfold executeLeaf Quic.HeapFree.RISCV64.executeLeaf
      rw [encoding]
      exact effect)
    ((read_put_other _ .x1 .nextPC _ (by decide)).trans (read_put _ _ _))
  refine ⟨ran,read_put _ _ _,((f.next _).update _ _ (by simp [duringCall])).pc _,?_⟩
  rw [e.entry]
  exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem HasWord.callKeep {k i : Nat} {v dest base : Address}
    (h : HasWord s k v) (diff : xreg k ≠ .x1) : HasWord (callStep base i dest s) k v := by
  have p : xreg k ≠ .PC := by unfold xreg; split <;> decide
  have n : xreg k ≠ .nextPC := by unfold xreg; split <;> decide
  unfold HasWord at *
  split at h <;> rename_i test
  · simpa only [if_pos test] using h
  simpa only [if_neg test,callStep,stage,read_put_other _ _ _ _ p,read_put_other _ _ _ _ n,
    read_put_other _ _ _ _ diff] using h

open Quic.StreamFree.Registered (Child)

theorem call_target (e : Loaded load a) {edge : Edge} {target : Address}
    {callee : Load .linuxRV} (child : Child load callee target edge)
    (delta : Address) (eq : (linkMap .linuxRV).entry + delta = target) :
    (buffers a).entry + delta = callee.actualEntry := by
  have entry : (buffers a).entry = load.actualEntry := e.located.entry
  rw [entry,load.entryIdentity,e.incoming.1,callee.entryIdentity,child.1,child.2.2,← eq]
  ac_rfl

theorem conn_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 36 + sign_extend (m := 64) (-38660 : BitVec 21) = (buffers a).lookup := by
  have h := call_target e e.link.conn (-38624) (by decide +kernel)
  rw [BitVec.add_assoc]
  exact h.trans e.located.lookup.symm

theorem conn_aligned (e : Loaded load a) : a.b.lookup.toNat % 4 = 0 := by
  let image := (a.b.connBuffers .linuxRV).code .linuxRV .connection
  have ok : image ∈ a.b.images .linuxRV := by
    simp [Buffers.images,StreamNew.Registered.Buffers.images,image]
  exact e.aligned _ ok

theorem create_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 72 + sign_extend (m := 64) (-712 : BitVec 21) = (buffers a).create := by
  have h := call_target e e.link.create (-640) (by decide +kernel)
  rw [BitVec.add_assoc]
  exact h.trans e.located.create.symm

theorem create_aligned (e : Loaded load a) : a.b.create.toNat % 4 = 0 := by
  let image := (a.b.newBuffers .linuxRV).code .linuxRV
  have ok : image ∈ a.b.images .linuxRV := by
    simp [Buffers.images,StreamNew.Registered.Buffers.images,image]
  exact e.aligned _ ok

theorem assign_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 86 + sign_extend (m := 64) (-182 : BitVec 21) = (buffers a).assign := by
  have h := call_target e e.link.assign (-96) (by decide +kernel)
  rw [BitVec.add_assoc]
  exact h.trans e.located.assign.symm

theorem assign_aligned (e : Loaded load a) : a.b.assign.toNat % 4 = 0 := by
  let image := Region.mk a.b.assign (AssignIDs.fetchExtent .linuxRV)
  have ok : image ∈ a.b.images .linuxRV := by
    simp [Buffers.images,StreamNew.Registered.Buffers.images,image]
  exact e.aligned _ ok

theorem action_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 108 + sign_extend (m := 64) (-38940 : BitVec 21) = (buffers a).action := by
  have h := call_target e e.link.action (-38832) (by decide +kernel)
  rw [BitVec.add_assoc]
  exact h.trans e.located.action.symm

theorem action_aligned (e : Loaded load a) : a.b.action.toNat % 4 = 0 := by
  let image := Region.mk a.b.action (actionImage .linuxRV).length
  have ok : image ∈ a.b.images .linuxRV := by
    simp [Buffers.images,StreamNew.Registered.Buffers.images,image]
  exact e.aligned _ ok

end Quic.OnOpenStream.RISCV64
