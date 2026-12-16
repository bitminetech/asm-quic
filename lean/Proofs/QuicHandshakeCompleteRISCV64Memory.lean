import Expected.QuicHandshakeCompleteRISCV64Invocation
import Proofs.QuicHandshakeCompleteRISCV64Steps
import Proofs.QuicHeapFreeRISCV64

noncomputable section
namespace Quic.HandshakeComplete.Machine.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.HandshakeComplete.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def executeLeaf (ins : instruction) := execute ins

theorem site_bound {off : Nat} (h : off ∈ rvSites) : off < 110 := by
  have checked : ∀ k ∈ rvSites, k < 110 := by decide +kernel
  exact checked off h

theorem site_even {off : Nat} (h : off ∈ rvSites) : off % 2 = 0 := by
  have checked : ∀ k ∈ rvSites, k % 2 = 0 := by decide +kernel
  exact checked off h

theorem fetch_at {load : Load .linuxRV} {a : Invocation} {s : RAMMachine} {off : Nat}
    (entry : Loaded load a) (frame : CallFrame a s)
    (site : off ∈ rvSites) (pc : s.regs.get? .PC = some (load.actualEntry + BitVec.ofNat 64 off)) :
    (fetch ()).run s = .ok
      (if isRVC (halfword off) then .F_RVC (halfword off) else .F_Base (imageWord off)) s := by
  let address := load.actualEntry + BitVec.ofNat 64 off
  have even : address.toNat % 2 = 0 := by
    have aligned := entry.codeAligned
    have offAligned := site_even site
    simp only [address, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  obtain ⟨_, compressed, _⟩ := entry.live s frame
  have grant := entry.wrapperFetch s frame off site
  simpa only [imageWord] using fetch_from_mapping address (halfword off) (halfword (off+2))
    pc (halfword_aligned_of_toNat address even) compressed ⟨grant.word, grant.low, grant.upper⟩

theorem retire_at {load : Load .linuxRV} {a : Invocation} {s after : RAMMachine} {off : Nat}
    (entry : Loaded load a) (frame : CallFrame a s)
    (site : off ∈ rvSites) (pc : s.regs.get? .PC = some (load.actualEntry + BitVec.ofNat 64 off))
    (ins : instruction) (next : Address)
    (decode :
      (if isRVC (halfword off) then encdec_compressed_backwards (halfword off)
        else encdec_backwards (imageWord off)).run s = .ok ins s)
    (effect : (executeLeaf ins).run
      (put s .nextPC (load.actualEntry + BitVec.ofNat 64 off + BitVec.ofNat 64 (instructionWidth off))) =
        .ok (.Retire_Success ()) after)
    (atNext : after.regs.get? .nextPC = some next) :
    retire.run s = .ok true (put after .PC next) := by
  have f := fetch_at entry frame site pc
  cases c : isRVC (halfword off)
  · simp only [c, Bool.false_eq_true, if_false] at f decode
    simp only [instructionWidth, c, Bool.false_eq_true, if_false] at effect
    exact retire_base executeLeaf _ _ _ next pc f decode effect atNext
  · simp only [c, if_true] at f decode
    simp only [instructionWidth, c, if_true] at effect
    exact retire_compressed executeLeaf _ _ _ next pc f decode effect atNext

theorem site_injective {base : Address} {i j : Nat} (hi : i ∈ rvSites) (hj : j ∈ rvSites)
    (pc : base + BitVec.ofNat 64 i = base + BitVec.ofNat 64 j) : i = j := by
  have a := congrArg (· - base) pc
  have iBound := site_bound hi
  have jBound := site_bound hj
  simp only [BitVec.add_comm base, BitVec.add_sub_cancel] at a
  have b := congrArg BitVec.toNat a
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show j < 2^64 by omega)] using b


end Quic.HandshakeComplete.Machine.RISCV64
