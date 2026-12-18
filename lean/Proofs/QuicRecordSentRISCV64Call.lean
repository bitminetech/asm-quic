import Proofs.QuicRecordSentRISCV64Connect

noncomputable section
namespace Quic.RecordSent.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.RecordSent.Registered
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
      unfold executeLeaf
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

theorem record_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 52 + sign_extend (m := 64) (-100 : BitVec 21) = (buffers a).record := by
  have h := call_target e e.link.record (-48) (by decide +kernel)
  rw [BitVec.add_assoc]
  exact h.trans e.located.record.symm

theorem record_aligned (e : Loaded load a) : a.b.record.toNat % 4 = 0 := by
  exact e.aligned (a.b.recordCode .linuxRV) (by simp [Buffers.images])

theorem copy_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 148 + sign_extend (m := 64) (-35172 : BitVec 21) = (buffers a).copy := by
  have h := call_target e e.link.copy (-35024) (by decide +kernel)
  rw [BitVec.add_assoc]
  exact h.trans e.located.copy.symm

theorem copy_aligned (e : Loaded load a) : a.b.copy.toNat % 4 = 0 := by
  exact e.aligned (a.b.copyCode .linuxRV) (by simp [Buffers.images])

theorem space_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 196 + sign_extend (m := 64) (-2116 : BitVec 21) = (buffers a).space := by
  have h := call_target e e.link.space (-1920) (by decide +kernel)
  rw [BitVec.add_assoc]
  exact h.trans e.located.space.symm

theorem space_aligned (e : Loaded load a) : a.b.space.toNat % 4 = 0 := by
  exact e.aligned (a.b.spaceCode) (by simp [Buffers.images])

theorem timer_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 230 + sign_extend (m := 64) (2858 : BitVec 21) = (buffers a).timer := by
  have entry : (buffers a).entry = load.actualEntry := e.located.entry
  have delta : (linkMap .linuxRV).entry + (3088) = (linkMap .linuxRV).timerEntry := by
    decide +kernel
  rw [entry,load.entryIdentity,e.incoming.1,e.located.timer,
    SetLossTimer.RFC9002.Registered.Load.base,e.link.slide,← e.link.timer,← delta]
  rw [show sign_extend (m := 64) (2858 : BitVec 21) = (2858 : Address) by rfl]
  bv_omega

theorem timer_aligned (e : Loaded load a) : a.b.timer.toNat % 4 = 0 := by
  exact e.aligned (a.b.timerCode .linuxRV) (by simp [Buffers.images])

end Quic.RecordSent.RISCV64
