import Proofs.QuicRefAckedRISCV64Separate
import Proofs.QuicRefAckedGeometry

noncomputable section
namespace Quic.RefAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}




def backTrace (p : Buffers) : List Event := [event p 94]

theorem back_run (e : Loaded l a) (h : Control a s)
    (pc : AtSite a s (resumeOffset .stream)) (temps : StreamAdvance.RISCV64.Scratch s) :
    let p := buffers a
    ∃ t, Steps p.entry (backTrace p ++ returnTrace p) s t ∧ Returned a t ∧
      arena a t = arena a s := by
  let p := buffers a
  have loc : At (a := a) l s 94 := ⟨by rw [← buffer_entry e];exact pc,h.fixed⟩
  have go := one_jal (dest := 106) e loc (by decide) 12 rfl
    (by unfold address; rw [BitVec.add_assoc];rfl) (by decide)
  let u := jumpStep l.actualEntry 94 s (address l.actualEntry 106)
  have jump : Steps p.entry (backTrace p) s u := by
    unfold backTrace event p
    rw [buffer_entry e]
    exact go.1
  have landed : AtSite a u (resumeOffset .reset) := by
    unfold AtSite
    rw [buffer_entry e];exact go.2.pc
  have control : Control a u :=
    ⟨jump_keeps h.sp (by decide) (by decide),go.2.frame,h.saved,h.writes⟩
  have present : StreamAdvance.RISCV64.Scratch u :=
    ((temps.putReg _ _).putReg _ _).putReg _ _
  obtain ⟨t,tail,abi,mem⟩ := return_run e control landed present
  refine ⟨t,jump.append tail,abi,?_⟩
  unfold arena
  rw [mem]
  rfl

end Quic.RefAcked.RISCV64
