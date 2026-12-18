import Proofs.QuicCertExtsScope
import Proofs.QuicCertExtsDelivery
import Proofs.QuicCertExtsARM64Resumed
import Proofs.QuicCertExtsWorkspace
import Expected.QuicCertExtsARM64Machine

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

structure Live (a : Invocation os) (s : State) (off : Nat) : Prop where
  atPC : At a s off
  stack : s.sp = frameBase a.b
  bank : Bank a (bytes s.mem)
  out : reg s 23 = a.b.output
  vector : s.vregs = a.initial.vregs
  thread : s.tpidrEl0 = a.initial.tpidrEl0
  fpsr : s.fpsr = a.initial.fpsr
  reserved : s.regs.read 18 = a.initial.regs.read 18
  zero : reg s 31 = reg a.initial 31

structure Answer (a : Invocation os) (s : State) (r : Result) : Prop where
  active : Live a s 740
  flagWord : reg s 3 = flag r
  loWord : reg s 4 = lo r
  hiWord : reg s 5 = hi r

def rejectLog (b : Buffers) : List Event :=
  [⟨b.entry + 728,4,[]⟩,
   ⟨b.entry + 732,4,[]⟩,
   ⟨b.entry + 736,4,[]⟩]

theorem rejectPath (e : Loaded load a) (h : Live a s 728) :
    ∃ t, Runs a (rejectLog a.b) s t ∧ Answer a t reject := by
  have p := h.atPC
  let u183 := opd2800003 s
  have r182 := site182 e p
  have p183 : At a u183 732 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u184 := opd2800004 u183
  have r183 := site183 e p183
  have p184 : At a u184 736 := by
    refine ⟨?_,p183.live,p183.frame⟩
    change u183.pc + 4 = _
    rw [p183.pc,BitVec.add_assoc]
    rfl
  let u185 := opd2800005 u184
  have r184 := site184 e p184
  have p185 : At a u185 740 := by
    refine ⟨?_,p184.live,p184.frame⟩
    change u184.pc + 4 = _
    rw [p184.pc,BitVec.add_assoc]
    rfl
  have run := r182.append (r183.append (r184))
  exact ⟨u185,run,⟨p185,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩,rfl,rfl,rfl⟩

theorem rejectScope (e : Loaded load a) :
    Scoped os.profile a.b (rejectLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  refine Scoped.cons (g.observed (d := 728) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 732) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 736) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

end Quic.CertExts.ARM64
