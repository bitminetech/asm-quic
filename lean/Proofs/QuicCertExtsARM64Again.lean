import Proofs.QuicCertExtsResultSlots
import Proofs.QuicCertExtsARM64Host

namespace Quic.CertExts.ARM64

open Arm64
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}



variable {d : Target} {i start : Nat} {critical : Bool}

structure Rejoin (a : Invocation os) (s : State) (d : Target) (i : Nat) : Prop where
  ready : Ready a s 704 i (d.count+1)
  limit : reg s 22 = BitVec.ofNat 64 d.stop


def againLog (b : Buffers) : List Event :=
  [⟨b.entry + 704,4,[]⟩,
   ⟨b.entry + 708,4,[]⟩]

theorem againScope (e : Loaded load a) :
    Scoped os.profile a.b (againLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  refine Scoped.cons (g.observed (d := 704) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 708) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem again (e : Loaded load a) (c : Rejoin a s d i) :
    ∃ t, Runs a (againLog a.b) s t ∧ bytes t.mem = bytes s.mem ∧
      Ready a t 124 d.stop (d.count+1) := by
  have b := c.ready
  have h := b.active
  have p := h.atPC
  let u177 := opaa1603f4 s
  have r176 := site176 e p
  have p177 : At a u177 708 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let t := op17ffff6e u177
  have pc : u177.pc + (-584) = a.b.entry + 124 := by
    rw [p177.pc];unfold buffers;bv_omega
  have q := site177 e p177
  have path := r176.append q
  have live : Live a t 124 := ⟨⟨pc,p.live,p.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩
  exact ⟨t,path,rfl,live,b.base,c.limit,b.stop,b.table⟩

end Quic.CertExts.ARM64
