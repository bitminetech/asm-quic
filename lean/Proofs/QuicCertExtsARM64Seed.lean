import Proofs.QuicCertExtsARM64Width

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



structure Folding (a : Invocation os) (s : State) (off pos width stop n cursor : Nat)
    (prev : UInt8) (acc : Address) : Prop where
  measured : Measured a s off pos width stop n
  index : reg s 9 = BitVec.ofNat 64 cursor
  prior : reg s 10 = prev.toBitVec.setWidth 64
  packedWord : reg s 28 = acc

def seedLog (b : Buffers) : List Event :=
  [⟨b.entry + 256,4,[]⟩,
   ⟨b.entry + 260,4,[]⟩,
   ⟨b.entry + 264,4,[]⟩,
   ⟨b.entry + 268,4,[]⟩]

theorem seedScope (e : Loaded load a) :
    Scoped os.profile a.b (seedLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  refine Scoped.cons (g.observed (d := 256) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 260) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 264) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 268) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem seed (e : Loaded load a) {i n pos width stop : Nat}
    (c : Width a s 256 i pos width stop n) :
    ∃ t, Runs a (seedLog a.b) s t ∧ Work os.profile a.b (bytes s.mem) (bytes t.mem) ∧
      Folding a t 272 pos width stop n pos 0 0 := by
  have b := c.ready
  have h := b.active
  have p := h.atPC
  let u65 := opaa0503f4 s
  have r64 := site64 e p
  have p65 : At a u65 260 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u66 := opaa1903e9 u65
  have r65 := site65 e p65
  have p66 : At a u66 264 := by
    refine ⟨?_,p65.live,p65.frame⟩
    change u65.pc + 4 = _
    rw [p65.pc,BitVec.add_assoc]
    rfl
  let u67 := opd280000a u66
  have r66 := site66 e p66
  have p67 : At a u67 268 := by
    refine ⟨?_,p66.live,p66.frame⟩
    change u66.pc + 4 = _
    rw [p66.pc,BitVec.add_assoc]
    rfl
  let u68 := opd280001c u67
  have r67 := site67 e p67
  have p68 : At a u68 272 := by
    refine ⟨?_,p67.live,p67.frame⟩
    change u67.pc + 4 = _
    rw [p67.pc,BitVec.add_assoc]
    rfl
  have run := r64.append (r65.append (r66.append (r67)))
  have live : Live a u68 272 := ⟨p68,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩
  exact ⟨u68,run,ChangedWithin.refl _ _ _,
    ⟨⟨live,b.base,c.cursor,b.stop,b.table⟩,c.limit,c.first,c.widthWord⟩,c.first,rfl,rfl⟩

end Quic.CertExts.ARM64
