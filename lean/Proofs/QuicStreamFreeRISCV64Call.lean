import Proofs.QuicStreamFreeRISCV64Transfer
import Expected.QuicStreamFreeRISCV64
import Proofs.QuicHeapFreeRISCV64
import Proofs.RISCV64Resident
import Proofs.QuicStreamFreeRISCV64Fetch

noncomputable section
namespace Quic.StreamFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFree.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {m : Bytes} {rx : Bool} {off : Nat}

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
    c.view,c.spill,c.state.callKeep (by decide),c.stream.callKeep (by decide),c.conn.callKeep (by decide)⟩⟩
  · exact arg0.callKeep (i := i) (base := load.actualEntry) (dest := (buffers a).heapEntry) (by decide)
  · exact arg1.callKeep (i := i) (base := load.actualEntry) (dest := (buffers a).heapEntry) (by decide)
  · exact c.sp.callKeep (i := i) (base := load.actualEntry) (dest := (buffers a).heapEntry) (by decide)

end Quic.StreamFree.RISCV64
