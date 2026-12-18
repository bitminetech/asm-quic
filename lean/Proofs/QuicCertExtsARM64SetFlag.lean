import Proofs.QuicCertExtsARM64Pending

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



open EthLib.Serialization

variable {d : Target} {i tag first last : Nat} {critical : Bool}

def noncriticalLog (b : Buffers) : List Event :=
  [⟨b.entry + 392,4,[]⟩]

theorem noncriticalScope (e : Loaded load a) :
    Scoped os.profile a.b (noncriticalLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  refine Scoped.cons (g.observed (d := 392) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem noncritical (e : Loaded load a) (c : Lookup a s 392 d) :
    ∃ t, Runs a (noncriticalLog a.b) s t ∧ Work os.profile a.b (bytes s.mem) (bytes t.mem) ∧
      Pending a t (prepOffset .field 0) d (d.pos+d.width) false := by
  have m := c.key.measured
  have b := m.ready
  have h := b.active
  have p := h.atPC
  let u99 := opd280001b s
  have r98 := site98 e p
  have p99 : At a u99 396 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r98
  have live : Live a u99 396 := ⟨p99,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩
  exact ⟨u99,run,ChangedWithin.refl _ _ _,
    ⟨live,b.base,b.pos,b.stop,b.table⟩,m.limit,
    m.first,m.widthWord,c.key.packedWord,rfl⟩

def criticalFlagLog (b : Buffers) : List Event :=
  [⟨b.entry + 472,4,[]⟩,
   ⟨b.entry + 476,4,[]⟩]

theorem criticalFlagScope (e : Loaded load a) :
    Scoped os.profile a.b (criticalFlagLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  refine Scoped.cons (g.observed (d := 472) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 476) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem criticalFlag (e : Loaded load a) (c : Pending a s 472 d i false) (vals : Values s tag first last) :
    ∃ t, Runs a (criticalFlagLog a.b) s t ∧ Work os.profile a.b (bytes s.mem) (bytes t.mem) ∧
      Pending a t (prepOffset .octets 0) d (last) true := by
  have m := c
  have b := m.ready
  have h := b.active
  have p := h.atPC
  let u119 := opd280003b s
  have r118 := site118 e p
  have p119 : At a u119 476 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u120 := opaa0503f4 u119
  have r119 := site119 e p119
  have p120 : At a u120 480 := by
    refine ⟨?_,p119.live,p119.frame⟩
    change u119.pc + 4 = _
    rw [p119.pc,BitVec.add_assoc]
    rfl
  have run := r118.append (r119)
  have live : Live a u120 480 := ⟨p120,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩
  exact ⟨u120,run,ChangedWithin.refl _ _ _,
    ⟨live,b.base,vals.lastWord,b.stop,b.table⟩,m.limit,
    m.first,m.widthWord,c.packedWord,rfl⟩

end Quic.CertExts.ARM64
