import Proofs.QuicCertExtsResultSlots
import Proofs.QuicCertExtsX86Host

namespace Quic.CertExts.X86_64

open X86
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}



variable {d : Target} {i start : Nat} {critical : Bool}

structure Rejoin (a : Invocation os) (s : Cpu) (d : Target) (i : Nat) : Prop where
  ready : Ready a s 834 i (d.count+1)
  limit : s.regs.r13 = BitVec.ofNat 64 d.stop


def againLog (b : Buffers) : List Event :=
  [⟨b.entry + 834,3,[]⟩,
   ⟨b.entry + 837,5,[]⟩]

theorem againScope (e : Loaded load a) :
    Scoped os.profile a.b (againLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 834) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 837) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem again (e : Loaded load a) (c : Rejoin a s d i) :
    ∃ t, Runs a (againLog a.b) s t ∧ bytes t.mem = bytes s.mem ∧
      Ready a t 150 d.stop (d.count+1) := by
  have b := c.ready
  have h := b.active
  have p := h.atPC
  let u200 := op4c89ed s
  have r199 := site199 e p
  have p200 : At a u200 837 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let t := ope94cfdffff u200
  have pc : u200.rip + 5 + (-692) = a.b.entry + 150 := by
    rw [p200.pc];unfold buffers;bv_omega
  have q := site200 e p200 (by rw [pc];exact canonicalSite e _ (by decide))
  have path := r199.append q
  simp only [observe,p.pc,p200.pc,List.cons_append,List.nil_append] at path
  have live : Live a t 150 := ⟨⟨pc,p.live,p.frame⟩,h.stack,h.bank,h.ambient,h.out⟩
  exact ⟨t,path,rfl,live,b.base,c.limit,b.stop,b.table⟩

end Quic.CertExts.X86_64
