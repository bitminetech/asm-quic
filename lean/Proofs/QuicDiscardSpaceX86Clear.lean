import Proofs.QuicDiscardSpaceX86ResetZero
import Proofs.QuicDiscardSpaceX86ResetNone
import Proofs.QuicDiscardSpaceX86ResetBackoff
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)



def resetTrace (a : Invocation os) : List Event :=
  [⟨addr (buffers a).entry 133,12,[(.write,pn a + 368,8)]⟩,
   ⟨addr (buffers a).entry 145,12,[(.write,pn a + 392,8)]⟩,
   ⟨addr (buffers a).entry 157,12,[(.write,pn a + 376,8)]⟩,
   ⟨addr (buffers a).entry 169,12,[(.write,pn a + 384,8)]⟩,
   ⟨addr (buffers a).entry 181,9,[(.write,pn a + 40,8)]⟩,
   ⟨addr (buffers a).entry 190,9,[(.write,pn a + 48,8)]⟩,
   ⟨addr (buffers a).entry 199,9,[(.write,pn a + 56,8)]⟩,
   ⟨addr (buffers a).entry 208,9,[(.write,pn a + 64,8)]⟩,
   ⟨addr (buffers a).entry 217,11,[(.write,connection a + 2296,8)]⟩]

theorem FreeReturn.clear_all (h : FreeReturn a .receive s) (e : Loaded l a) :
    ∃ t, Steps (buffers a).entry (resetTrace a) s t ∧
      ResetAt a t 228 (clear (arena a s) (req a)) := by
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

end Quic.DiscardSpace.Machine.X86_64
