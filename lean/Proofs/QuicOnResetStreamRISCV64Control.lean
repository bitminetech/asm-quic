import Proofs.QuicOnResetStreamRISCV64Step
import Proofs.QuicOnResetStreamSaving

noncomputable section
namespace Quic.OnResetStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnResetStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def Framed (a : Invocation) (s : RAMMachine) : Prop :=
  CallFrame a s ∧ ∀ v : Address, untouched .linuxRV (buffers a) v →
    bytes a s v.toNat = bytes a a.initial v.toNat

theorem Framed.start (a : Invocation) : Framed a a.initial :=
  ⟨CallFrame.start _, fun _ _ => rfl⟩

theorem Loaded.entry (e : Loaded load a) : (buffers a).entry = load.actualEntry :=
  e.located.entry

theorem Loaded.width (e : Loaded load a) (off : Nat) :
    fetchWidth (address load.actualEntry off) off =
      (if decide (off % 4 = 0) || !isRVC (halfword off) then 4 else 2) := by
  have align := e.alignment
  have mod : (address load.actualEntry off).toNat % 4 = off % 4 := by
    simp only [address, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [fetchWidth,word_aligned_of_toNat,mod]

theorem reg10 {v : Address} (h : HasWord s 10 v) : reg s .x10 = v := by
  change s.regs.get? .x10 = some v at h
  simp [reg,h]

theorem reg18 {v : Address} (h : HasWord s 18 v) : reg s .x18 = v := by
  change s.regs.get? .x18 = some v at h
  simp [reg,h]

def frameBase (p : Buffers) := p.sp - 112

def frame_eq (p : Buffers) : frameBase p = p.fp .linuxRV := rfl

def saved (a : Invocation) : List Address :=
  [reg a.initial .x1, reg a.initial .x8, reg a.initial .x9, reg a.initial .x18, reg a.initial .x19, reg a.initial .x20, reg a.initial .x21, reg a.initial .x22, reg a.initial .x23, reg a.initial .x24, reg a.initial .x25, reg a.initial .x26, reg a.initial .x27]

def saveBase (p : Buffers) := frameBase p

variable {v w : Address}

theorem Framed.word (f : Framed a s) (frame : CallFrame a t)
    (allowed : canWrite (buffers a) v 8)
    (store : bytes a t = written (bytes a s) v w) : Framed a t := by
  refine ⟨frame,?_⟩
  intro x away
  rw [store, ← f.2 _ away]
  unfold written Write.apply
  dsimp only
  rw [if_neg]
  intro hit
  exact allowed.2.2.elim (fun h => away.1 (submem h hit)) (fun rest =>
    rest.elim (fun h => away.2.1 (submem h hit)) (fun h => away.2.2 (submem h hit)))


end Quic.OnResetStream.RISCV64
