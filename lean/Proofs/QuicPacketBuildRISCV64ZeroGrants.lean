import Proofs.QuicPacketBuildRISCV64ZeroIteration

noncomputable section
namespace Quic.PacketBuild.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.PacketBuild.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open Quic.Zero.RISCV64 (EntryInput LoopInput setPCs advanceRegister ReadGrant Reachable needsTransfer nextInput enterTail)
open Quic.RISCV64.WordRAM (patchWord)
open Quic.HeapAlloc.Registered (offset_in inside_offset offset_nat)

variable {q : LoopInput} {mode : Bool} {v : Address} {w : Nat}

theorem ZeroState.live (e : Loaded load a) (z : ZeroImage a) (f : CallFrame a s)
    (h : ZeroState a q mode) (g : CallFrame a t)
    {off : Nat} (site : off ∈ Quic.Zero.RISCV64.sites)
    (pc : t.regs.get? .PC = some (address q.entry off)) :
    Quic.Zero.RISCV64.Live (mapping a s) t (address q.entry off) off := by
  rw [h.entry] at pc ⊢
  exact zero_live e z f g site pc

theorem ZeroState.word (e : Loaded load a) (z : ZeroImage a) (f : CallFrame a s)
    (h : ZeroState a q true) (need : needsTransfer q true) :
    Quic.Zero.RISCV64.WordLoopReady q (mapping a s) := by
  have store : CallFrame a (q.storeState true) := h.frame.set _
  have dst := h.destFrame e need
  have cnt : CallFrame a (q.countState true) := dst.advance _ _ _ (by simp [ScratchRegister])
  have jump : CallFrame a (q.jumpState true) := cnt.advance _ _ _ (by simp [ScratchRegister])
  refine ⟨h.count,(h.wide rfl).1,need,h.dst,
    (h.wide rfl).2,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [h.entry,BitVec.add_assoc]
    exact zero_even e z (i := 18) (by decide)
  · rw [h.entry];exact zero_even e z (i := 4) (by decide)
  · exact h.live e z f h.frame (off := 4) (by decide) h.pc
  · exact h.live e z f store (off := 8) (by decide) (read_put _ _ _)
  · exact h.live e z f dst (off := 12) (by decide) (read_put _ _ _)
  · exact h.live e z f cnt (off := 14) (by decide) (read_put _ _ _)
  · exact h.live e z f jump (off := 16) (by decide) (read_put _ _ _)
  · rw [h.physical]
    exact e.words _ (store.next _).platform _ (h.write need)

theorem ZeroState.byte (e : Loaded load a) (z : ZeroImage a) (f : CallFrame a s)
    (h : ZeroState a q false) (need : needsTransfer q false) :
    Quic.Zero.RISCV64.ByteLoopReady q (mapping a s) := by
  have store : CallFrame a (q.storeState false) := h.frame.set _
  have dst := h.destFrame e need
  have cnt : CallFrame a (q.countState false) := dst.advance _ _ _ (by simp [ScratchRegister])
  have jump : CallFrame a (q.jumpState false) := cnt.advance _ _ _ (by simp [ScratchRegister])
  refine ⟨h.count,need,h.dst,
    ?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [h.entry,BitVec.add_assoc]
    exact zero_even e z (i := 30) (by decide)
  · rw [h.entry];exact zero_even e z (i := 18) (by decide)
  · exact h.live e z f h.frame (off := 18) (by decide) h.pc
  · exact h.live e z f store (off := 20) (by decide) (read_put _ _ _)
  · exact h.live e z f dst (off := 24) (by decide) (read_put _ _ _)
  · exact h.live e z f cnt (off := 26) (by decide) (read_put _ _ _)
  · exact h.live e z f jump (off := 28) (by decide) (read_put _ _ _)
  · rw [h.physical]
    exact e.byteStores _ (store.next _).platform _ (h.write need)


theorem zero_grants (e : Loaded load a) (z : ZeroImage a) (k : AtZero a s) :
    let p := (zeroInput a s).call
    Quic.Zero.RISCV64.LoopGrants (mapping a s) a.physical (p.start (mapping a s) a.physical)
      true (continuation (a.calls (zeroSite .linuxRV))) := by
  have f := k.frame
  refine ⟨fun u r => (zero_reached e k r).word e z f,
    fun u r => (zero_reached e k r).byte e z f,?_,?_⟩
  · intro u reach _
    have h := zero_reached e k reach
    refine ⟨h.live e z f h.frame (off := 4) (by decide) h.pc,h.count,(h.wide rfl).1,?_⟩
    rw [h.entry];exact zero_even e z (i := 18) (by decide)
  · intro u reach _
    have h := zero_reached e k reach
    have status := h.frame.set (u.entry + 30#64)
    have leave := status.advance (u.entry + 32#64) .x10 0 (by simp [ScratchRegister])
    refine ⟨h.live e z f h.frame (off := 18) (by decide) h.pc,h.count,?_,
      h.live e z f status (off := 30) (by decide) (read_put _ _ _),
      h.live e z f leave (off := 32) (by decide) (read_put _ _ _),?_⟩
    · rw [h.entry];exact zero_even e z (i := 30) (by decide)
    · simp (disch := decide) only [setPCs,advanceRegister,read_put_other,h.link]

end Quic.PacketBuild.RISCV64
