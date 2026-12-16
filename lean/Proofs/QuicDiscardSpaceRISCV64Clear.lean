import Proofs.QuicDiscardSpaceRISCV64ResetZero
import Proofs.QuicDiscardSpaceRISCV64ResetNone
import Proofs.QuicDiscardSpaceRISCV64ResetBackoff
import Proofs.QuicDiscardSpaceGeometry

noncomputable section
namespace Quic.DiscardSpace.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



def resetTrace (a : Invocation) : List Event :=
  [event (buffers a) 104 [(.write,pn a + 368,8)],
   event (buffers a) 108 [(.write,pn a + 392,8)],
   event (buffers a) 112 [(.write,pn a + 376,8)],
   event (buffers a) 116 [(.write,pn a + 384,8)],
   event (buffers a) 120 [(.write,pn a + 40,8)],
   event (buffers a) 124,event (buffers a) 126 [(.write,pn a + 48,8)],
   event (buffers a) 130 [(.write,pn a + 56,8)],
   event (buffers a) 134 [(.write,pn a + 64,8)],
   event (buffers a) 138,event (buffers a) 142 [(.write,connection a + 2296,8)]]

theorem FreeReturn.clear_all (h : FreeReturn a .receive s) (e : Loaded l a) :
    ∃ t, Steps (buffers a).entry (resetTrace a) s t ∧
      ResetAt a t 146 (clear (arena a s) (req a)) := by
  obtain ⟨s0,p0,h0⟩ := reset0 e h.reset
  obtain ⟨s1,p1,h1⟩ := reset1 e h0
  obtain ⟨s2,p2,h2⟩ := reset2 e h1
  obtain ⟨s3,p3,h3⟩ := reset3 e h2
  obtain ⟨s4,p4,h4⟩ := reset4 e h3
  obtain ⟨s5,p5,h5⟩ := reset5 e h4
  obtain ⟨s6,p6,h6⟩ := reset6 e h5
  obtain ⟨s7,p7,h7⟩ := reset7 e h6
  obtain ⟨s8,p8,h8⟩ := reset8 e h7
  exact ⟨s8,p0.append (p1.append (p2.append (p3.append (p4.append (p5.append (p6.append (p7.append (p8)))))))),h8⟩

end Quic.DiscardSpace.Machine.RISCV64
