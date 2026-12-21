import Proofs.QuicFramesOutRISCV64CopyIteration

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {r : Quic.FramesOut.State} {d : Nat}
variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open Quic.Copy.RISCV64 (EntryInput LoopInput setPCs advanceRegister ReadGrant Reachable needsTransfer nextInput enterTail)
open Quic.RISCV64.WordRAM (patchWord)
open Quic.HeapAlloc.Registered (offset_in inside_offset offset_nat)

variable {q : LoopInput} {mode : Bool} {v : Address} {w : Nat}

theorem CopyState.live (e : Loaded load a) (z : CopyImage a) (f : CallFrame a s)
    (h : CopyState a q mode) (g : CallFrame a t)
    {off : Nat} (site : off ∈ Quic.Copy.RISCV64.sites)
    (pc : t.regs.get? .PC = some (address q.entry off)) :
    Quic.Copy.RISCV64.Live (mapping a s) t (address q.entry off) off := by
  rw [h.entry] at pc ⊢
  exact copy_live e z f g site pc

theorem CopyState.word (e : Loaded load a) (z : CopyImage a) (f : CallFrame a s)
    (h : CopyState a q true) (need : needsTransfer q true) :
    Quic.Copy.RISCV64.WordLoopReady q (mapping a s) := by
  let m := mapping a s
  have load : CallFrame a (q.loadState true) := h.frame.set _
  have store : CallFrame a (q.storeState m true) := load.advance _ _ _ (by simp [ScratchRegister])
  have dst := h.destFrame e need m
  have src : CallFrame a (q.srcState m true) := dst.advance _ _ _ (by simp [ScratchRegister])
  have cnt : CallFrame a (q.countState m true) := src.advance _ _ _ (by simp [ScratchRegister])
  have jump : CallFrame a (q.jumpState m true) := cnt.advance _ _ _ (by simp [ScratchRegister])
  obtain ⟨ok,hit⟩ := h.read e.geometry need
  refine ⟨h.count,(h.wide rfl).1,need,h.src,h.dst,
    (h.wide rfl).2.1,(h.wide rfl).2.2,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [h.entry,BitVec.add_assoc]
    exact copy_even e z (i := 28) (by decide)
  · rw [h.entry];exact copy_even e z (i := 12) (by decide)
  · exact h.live e z f h.frame (off := 12) (by decide) h.pc
  · exact h.live e z f load (off := 16) (by decide) (read_put _ _ _)
  · exact h.live e z f store (off := 18) (by decide) (read_put _ _ _)
  · exact h.live e z f dst (off := 20) (by decide) (read_put _ _ _)
  · exact h.live e z f src (off := 22) (by decide) (read_put _ _ _)
  · exact h.live e z f cnt (off := 24) (by decide) (read_put _ _ _)
  · exact h.live e z f jump (off := 26) (by decide) (read_put _ _ _)
  · exact copy_source e z f (load.next _) ok hit
  · rw [h.physical]
    exact e.words _ (store.next _).platform _ (h.write need)

theorem CopyState.byte (e : Loaded load a) (z : CopyImage a) (f : CallFrame a s)
    (h : CopyState a q false) (need : needsTransfer q false) :
    Quic.Copy.RISCV64.ByteLoopReady q (mapping a s) := by
  let m := mapping a s
  have load : CallFrame a (q.loadState false) := h.frame.set _
  have store : CallFrame a (q.storeState m false) := load.advance _ _ _ (by simp [ScratchRegister])
  have dst := h.destFrame e need m
  have src : CallFrame a (q.srcState m false) := dst.advance _ _ _ (by simp [ScratchRegister])
  have cnt : CallFrame a (q.countState m false) := src.advance _ _ _ (by simp [ScratchRegister])
  have jump : CallFrame a (q.jumpState m false) := cnt.advance _ _ _ (by simp [ScratchRegister])
  obtain ⟨ok,hit⟩ := h.read e.geometry need
  refine ⟨h.count,need,h.src,h.dst,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [h.entry,BitVec.add_assoc]
    exact copy_even e z (i := 46) (by decide)
  · rw [h.entry];exact copy_even e z (i := 28) (by decide)
  · exact h.live e z f h.frame (off := 28) (by decide) h.pc
  · exact h.live e z f load (off := 30) (by decide) (read_put _ _ _)
  · exact h.live e z f store (off := 34) (by decide) (read_put _ _ _)
  · exact h.live e z f dst (off := 38) (by decide) (read_put _ _ _)
  · exact h.live e z f src (off := 40) (by decide) (read_put _ _ _)
  · exact h.live e z f cnt (off := 42) (by decide) (read_put _ _ _)
  · exact h.live e z f jump (off := 44) (by decide) (read_put _ _ _)
  · exact copy_source e z f (load.next _) ok hit
  · rw [h.physical]
    exact e.byteStores _ (store.next _).platform _ (h.write need)


theorem copy_grants (e : Loaded load a) (z : CopyImage a) (k : AtCopy a r d s) :
    let p := (copyInput a r d s).call
    Quic.Copy.RISCV64.LoopGrants (mapping a s) a.physical (p.start (mapping a s) a.physical)
      p.eight (continuation (a.calls (copySite .linuxRV))) := by
  have f := k.frame
  refine ⟨fun u r => (copy_reached e k r).word e z f,
    fun u r => (copy_reached e k r).byte e z f,?_,?_⟩
  · intro u reach _
    have h := copy_reached e k reach
    refine ⟨h.live e z f h.frame (off := 12) (by decide) h.pc,h.count,(h.wide rfl).1,?_⟩
    rw [h.entry];exact copy_even e z (i := 28) (by decide)
  · intro u reach _
    have h := copy_reached e k reach
    have status := h.frame.set (u.entry + 46#64)
    have leave := status.advance (u.entry + 48#64) .x10 0 (by simp [ScratchRegister])
    refine ⟨h.live e z f h.frame (off := 28) (by decide) h.pc,h.count,?_,
      h.live e z f status (off := 46) (by decide) (read_put _ _ _),
      h.live e z f leave (off := 48) (by decide) (read_put _ _ _),?_⟩
    · rw [h.entry];exact copy_even e z (i := 46) (by decide)
    · simp (disch := decide) only [setPCs,advanceRegister,read_put_other,h.link]

end Quic.FramesOut.RISCV64
