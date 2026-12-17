import Proofs.QuicStreamFreeRISCV64Step
import Proofs.QuicStreamFreeSaved
import Proofs.QuicStreamFreeRISCV64Bound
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
  stream : HasWord s 18 (ptr (buffers a) a.input.layout.stream)
  conn : HasWord s 19 (ptr (buffers a) a.input.layout.conn)

variable {m : Bytes}

theorem Control.atPC (c : Control a m s) (e : Loaded load a) {off : Nat}
    (pc : s.regs.get? .PC = some (address (buffers a).entry off)) : At (a := a) load s off :=
  ⟨by rwa [← e.entry], c.frame.1⟩

theorem Control.transport (c : Control a m s) (frame : CallFrame a t) (ram : s.mem = t.mem)
    (sp : HasWord t 2 (frameBase (buffers a))) (state : HasWord t 25 (buffers a).state)
    (stream : HasWord t 18 (ptr (buffers a) a.input.layout.stream))
    (conn : HasWord t 19 (ptr (buffers a) a.input.layout.conn)) : Control a m t := by
  have same := bytes_mem_congr (a := a) (s := s) (t := t) ram
  exact ⟨⟨frame, by rw [← same]; exact c.frame.2⟩, same ▸ c.view, same ▸ c.spill,
    sp,state,stream,conn⟩

end Quic.StreamFree.RISCV64
