import Proofs.QuicStreamNewRISCV64Step
import Proofs.QuicStreamNewProgress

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

def Framed (a : Invocation) (s : RAMMachine) : Prop :=
  CallFrame a s ∧ ∀ v : Address, untouched .linuxRV (buffers a) v →
    bytes a s v.toNat = bytes a a.initial v.toNat

theorem Framed.start (a : Invocation) : Framed a a.initial :=
  ⟨CallFrame.start _, fun _ _ => rfl⟩

theorem Loaded.entry (e : Loaded load a) : (buffers a).entry = load.actualEntry :=
  congrArg (·.actualEntry) e.caller

theorem Loaded.width (e : Loaded load a) (off : Nat) :
    fetchWidth (address load.actualEntry off) off =
      (if decide (off % 4 = 0) || !isRVC (halfword off) then 4 else 2) := by
  have align := e.codeAligned.1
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

def frameBase (p : Buffers) := p.sp - 128
def inputCell (p : Buffers) := frameBase p + 112
def outputCell (p : Buffers) := frameBase p + 120

def pushLog (p : Buffers) : List Event :=
  [⟨p.entry + 0, 4, []⟩,
   ⟨p.entry + 2, 2, [(.write, frameBase p + 0, 8)]⟩,
   ⟨p.entry + 4, 4, [(.write, frameBase p + 8, 8)]⟩,
   ⟨p.entry + 6, 2, [(.write, frameBase p + 16, 8)]⟩,
   ⟨p.entry + 8, 4, [(.write, frameBase p + 24, 8)]⟩,
   ⟨p.entry + 10, 2, [(.write, frameBase p + 32, 8)]⟩,
   ⟨p.entry + 12, 4, [(.write, frameBase p + 40, 8)]⟩,
   ⟨p.entry + 14, 2, [(.write, frameBase p + 48, 8)]⟩,
   ⟨p.entry + 16, 4, [(.write, frameBase p + 56, 8)]⟩,
   ⟨p.entry + 18, 2, [(.write, frameBase p + 64, 8)]⟩,
   ⟨p.entry + 20, 4, [(.write, frameBase p + 72, 8)]⟩,
   ⟨p.entry + 22, 2, [(.write, frameBase p + 80, 8)]⟩,
   ⟨p.entry + 24, 4, [(.write, frameBase p + 88, 8)]⟩,
   ⟨p.entry + 26, 2, [(.write, frameBase p + 96, 8)]⟩]

def saved (a : Invocation) : List Address :=
  [reg a.initial .x1, reg a.initial .x8, reg a.initial .x9,
   reg a.initial .x18, reg a.initial .x19, reg a.initial .x20,
   reg a.initial .x21, reg a.initial .x22, reg a.initial .x23,
   reg a.initial .x24, reg a.initial .x25, reg a.initial .x26,
   reg a.initial .x27]

def saveBase (p : Buffers) := frameBase p

structure Control (a : Invocation) (m : Bytes) (s : RAMMachine) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes a s) m
  spill : Spill (saveBase (buffers a)) (saved a) (bytes a s)
  sp : HasWord s 2 (frameBase (buffers a))
  state : HasWord s 25 (buffers a).state

variable {m : Bytes}

theorem Control.atPC (c : Control a m s) (e : Loaded load a) {off : Nat}
    (pc : s.regs.get? .PC = some (address (buffers a).entry off)) : At (a := a) load s off :=
  ⟨by rwa [← e.entry], c.frame.1⟩

end Quic.StreamNew.RISCV64
