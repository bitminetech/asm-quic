import Proofs.QuicCertExtsARM64Halfword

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



structure SavedKey (a : Invocation os) (s : State) (pc : Nat) (d : Target) : Prop where
  measured : Measured a s pc d.pos d.width d.stop d.count
  packedWord : reg s 28 = d.suffix

structure Lookup (a : Invocation os) (s : State) (pc : Nat) (d : Target) : Prop where
  key : SavedKey a s pc d

structure Searching (a : Invocation os) (s : State) (pc : Nat) (d : Target) (j : Nat) : Prop where
  lookup : Lookup a s pc d
  index : reg s 9 = rowAt os.profile a.b j

variable {d : Target} {j old len k : Nat} {x y : UInt8}

def startRowsLog (b : Buffers) : List Event :=
  [⟨b.entry + 316,4,[]⟩]

theorem startRowsScope (e : Loaded load a) :
    Scoped os.profile a.b (startRowsLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  refine Scoped.cons (g.observed (d := 316) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem startRows (e : Loaded load a)
    (c : Scanned a s d.pos d.width d.stop d.count d.suffix) :
    ∃ t, Runs a (startRowsLog a.b) s t ∧ Work os.profile a.b (bytes s.mem) (bytes t.mem) ∧
      Searching a t 320 d 0 := by
  obtain ⟨prev,scan⟩ := c
  have h := scan.measured.ready.active
  have p := h.atPC
  let u80 := op910183e9 s
  have r79 := site79 e p
  have p80 : At a u80 320 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r79
  have live : Live a u80 320 := ⟨p80,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩
  refine ⟨u80,run,ChangedWithin.refl _ _ _,⟨⟨⟨⟨live,scan.measured.ready.base,scan.measured.ready.pos,scan.measured.ready.stop,scan.measured.ready.table⟩,scan.measured.limit,scan.measured.first,scan.measured.widthWord⟩,scan.packedWord⟩⟩,?_⟩
  change s.sp + 96 = _
  rw [h.stack];exact slotAt a.b os 96

end Quic.CertExts.ARM64
