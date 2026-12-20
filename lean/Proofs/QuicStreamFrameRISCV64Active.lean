import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64CheckSites

noncomputable section
namespace Quic.StreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)


structure Active (l : Load .linuxRV) (a : Invocation) (t : RAMMachine) (off : Nat) : Prop where
  pc : At (origin := t) (a := a) l t off
  bank : Installed .linuxRV a.b (bytes a a.initial) (bytes a t)
    (saved a.initial)
  sp : HasWord t 2 (a.b.fp .linuxRV)
  arena : HasWord t 25 (a.b.arena)
  stream : HasWord t 18 (a.b.stream)
  request : HasWord t 20 (a.b.request)
  packet : HasWord t 21 (a.b.packet)
  output : HasWord t 19 (a.b.output)
  report : HasWord t 23 (a.b.report)

theorem AfterGate.start (h : AfterGate l a s) : Active l a s 70 :=
  ⟨h.pc,h.bank,h.sp,h.arena,h.stream,h.request,h.packet,h.output,h.report⟩

theorem At.reset {d : Nat} {origin : RAMMachine} (h : At (a := a) l s d origin) :
    At (a := a) l s d s :=
  ⟨h.pc,h.frame.regs,h.frame.ram,h.frame.retains,RetainsRegs.refl s⟩

variable {i j d off : Nat} {v base dest : Address} {origin : RAMMachine}

theorem Active.regNext (h : Active l a s i)
    (next : At (a := a) l (regStep base off s d v) j origin)
    (safe : d ∈ [5,6,7,10,11,12,13,14,15,16,17,28,29,30,31]) :
    Active l a (regStep base off s d v) j := by
  refine ⟨next.reset,h.bank,?_,?_,?_,?_,?_,?_,?_⟩
  · exact h.sp.regKeep (by simp at safe;rcases safe with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  · exact h.arena.regKeep (by simp at safe;rcases safe with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  · exact h.stream.regKeep (by simp at safe;rcases safe with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  · exact h.request.regKeep (by simp at safe;rcases safe with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  · exact h.packet.regKeep (by simp at safe;rcases safe with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  · exact h.output.regKeep (by simp at safe;rcases safe with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  · exact h.report.regKeep (by simp at safe;rcases safe with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)

theorem Active.skipNext (h : Active l a s i)
    (next : At (a := a) l (skipStep base off s) j origin) :
    Active l a (skipStep base off s) j := by
  refine ⟨next.reset,h.bank,?_,?_,?_,?_,?_,?_,?_⟩
  · exact skip_keeps h.sp (by decide) (by decide)
  · exact skip_keeps h.arena (by decide) (by decide)
  · exact skip_keeps h.stream (by decide) (by decide)
  · exact skip_keeps h.request (by decide) (by decide)
  · exact skip_keeps h.packet (by decide) (by decide)
  · exact skip_keeps h.output (by decide) (by decide)
  · exact skip_keeps h.report (by decide) (by decide)

theorem Active.jumpNext (h : Active l a s i)
    (next : At (a := a) l (jumpStep base off s dest) j origin) :
    Active l a (jumpStep base off s dest) j := by
  refine ⟨next.reset,h.bank,?_,?_,?_,?_,?_,?_,?_⟩
  · exact jump_keeps h.sp (by decide) (by decide)
  · exact jump_keeps h.arena (by decide) (by decide)
  · exact jump_keeps h.stream (by decide) (by decide)
  · exact jump_keeps h.request (by decide) (by decide)
  · exact jump_keeps h.packet (by decide) (by decide)
  · exact jump_keeps h.output (by decide) (by decide)
  · exact jump_keeps h.report (by decide) (by decide)

end Quic.StreamFrame.RISCV64
