import Proofs.QuicConnFreeRISCV64Execute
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

variable {m : Bytes} {rx : Site} {off : Nat}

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
  have effect := callEffect st _ _ delta pc next (target.symm ▸ aligned) (e.live _ f).2.1
  rw [target] at effect
  have ran := retire_linked_at e h site dest (after :=
    put (put st .nextPC dest) .x1 (address load.actualEntry (i+4))) (by
      unfold executeLeaf Quic.HeapFree.RISCV64.executeLeaf
      rw [encoding]
      exact effect)
    ((read_put_other _ .x1 .nextPC _ (by decide)).trans (read_put _ _ _))
  refine ⟨ran,read_put _ _ _,((f.next _).update _ _ (.inl (by simp [duringCall]))).pc _,?_⟩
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

theorem park (e : Loaded load a) (c : Control a m s)
    (arg0 : HasWord s 10 (buffers a).state) (arg1 : HasWord s 11 (releaseCell (buffers a)))
    (offset : readLE (bytes a s) (releaseCell (buffers a)).toNat 8 = off)
    {i : Nat} (pc : s.regs.get? .PC = some (address (buffers a).entry i))
    (site : i ∈ rvSites) (width : instructionWidth i = 4)
    (delta : BitVec 21) (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt i)) =
      .JAL (delta,r 1))
    (target : (buffers a).entry + BitVec.ofNat 64 i + sign_extend (m := 64) delta = (buffers a).heapEntry)
    (ret : address (buffers a).entry (i+4) = (heapArgs (buffers a) rx).continuation) :
    let u := callStep load.actualEntry i (buffers a).heapEntry s
    Runs a [observe (address load.actualEntry i) i s] s u ∧ Parked a u rx off m := by
  obtain ⟨run,dest,frame,link⟩ := one_call e (c.atPC e pc) site width delta encoding _ target e.codeAligned.2
  refine ⟨run,⟨⟨c.frame.mem frame rfl,offset,dest,?_,?_,?_,link.trans (congrArg some ret)⟩,
    c.view,c.spill,c.state.callKeep (by decide),c.conn.callKeep (by decide)⟩⟩
  · exact arg0.callKeep (i := i) (base := load.actualEntry) (dest := (buffers a).heapEntry) (by decide)
  · exact arg1.callKeep (i := i) (base := load.actualEntry) (dest := (buffers a).heapEntry) (by decide)
  · exact c.sp.callKeep (i := i) (base := load.actualEntry) (dest := (buffers a).heapEntry) (by decide)

open Quic.StreamFree.Registered (Child)

theorem call_target (e : Loaded load a) {edge : Edge} {target : Address}
    {callee : Load .linuxRV} (child : Child load callee target edge)
    (delta : Address) (eq : (linkMap .linuxRV).entry + delta = target) :
    (buffers a).entry + delta = callee.actualEntry := by
  have entry : (buffers a).entry = load.actualEntry := congrArg (·.actualEntry) e.caller
  rw [entry,load.entryIdentity,e.incoming.1,callee.entryIdentity,child.1,child.2.2,← eq]
  ac_rfl

theorem tls_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 44 + sign_extend (m := 64) (-32476 : BitVec 21) = (buffers a).heapEntry := by
  have h := call_target e (e.link.heap .tls) (-32432) (by decide +kernel)
  rw [e.link.heap_target .tls] at h
  rw [BitVec.add_assoc]
  exact h

theorem history_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 88 + sign_extend (m := 64) (-32520 : BitVec 21) = (buffers a).heapEntry := by
  have h := call_target e (e.link.heap .history) (-32432) (by decide +kernel)
  rw [e.link.heap_target .history] at h
  rw [BitVec.add_assoc]
  exact h

theorem ring_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 100 + sign_extend (m := 64) (-32532 : BitVec 21) = (buffers a).heapEntry := by
  have h := call_target e (e.link.heap .ring) (-32432) (by decide +kernel)
  rw [e.link.heap_target .ring] at h
  rw [BitVec.add_assoc]
  exact h

theorem token_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 114 + sign_extend (m := 64) (-32546 : BitVec 21) = (buffers a).heapEntry := by
  have h := call_target e (e.link.heap .token) (-32432) (by decide +kernel)
  rw [e.link.heap_target .token] at h
  rw [BitVec.add_assoc]
  exact h

theorem tx_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 134 + sign_extend (m := 64) (-32566 : BitVec 21) = (buffers a).heapEntry := by
  have h := call_target e (e.link.heap .tx) (-32432) (by decide +kernel)
  rw [e.link.heap_target .tx] at h
  rw [BitVec.add_assoc]
  exact h

theorem rx_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 148 + sign_extend (m := 64) (-32580 : BitVec 21) = (buffers a).heapEntry := by
  have h := call_target e (e.link.heap .rx) (-32432) (by decide +kernel)
  rw [e.link.heap_target .rx] at h
  rw [BitVec.add_assoc]
  exact h

theorem slot_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 194 + sign_extend (m := 64) (-31266 : BitVec 21) = (buffers a).slotEntry := by
  have h := call_target e e.link.slot (-31072) (by decide +kernel)
  rw [BitVec.add_assoc]
  exact h

theorem stream_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 210 + sign_extend (m := 64) (6366 : BitVec 21) = (buffers a).streamEntry := by
  have h := call_target e e.link.stream (6576) (by decide +kernel)
  rw [BitVec.add_assoc]
  exact h

variable {d n : Nat}

theorem Control.stored (c : Control a m s) (e : Loaded load a)
    (fit : d + 8 ≤ (buffers a).extent) (bound : n < 2^64)
    (store : bytes a t = written (bytes a s) (ptr (buffers a) d) (BitVec.ofNat 64 n)) :
    View (buffers a) (bytes a t) ((Write.mk d 8 n).apply m) ∧
    Spill (saveBase (buffers a)) (saved a) (bytes a t) := by
  have result : Updated (buffers a) (bytes a s) (bytes a t) ((Write.mk d 8 n).apply m) :=
    store.symm ▸ c.view.modify e.geometry fit bound
  exact ⟨result.view,c.spill.keep (fun i hi => result.word e.geometry (spill_scope e i hi))⟩

end Quic.ConnFree.RISCV64
