import Proofs.QuicCertExtsScope
import Proofs.QuicCertExtsDelivery
import Proofs.QuicCertExtsX86Resumed
import Proofs.QuicCertExtsWorkspace
import Expected.QuicCertExtsX86Machine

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

structure Live (a : Invocation os) (s : Cpu) (off : Nat) : Prop where
  atPC : At a s off
  stack : s.regs.rsp = frameBase a.b
  bank : Bank a (bytes s.mem)
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial
  out : s.regs.r14 = a.b.output

structure Answer (a : Invocation os) (s : Cpu) (r : Result) : Prop where
  active : Live a s 872
  flagWord : s.regs.rcx = flag r
  loWord : s.regs.r8 = lo r
  hiWord : s.regs.r9 = hi r

def rejectLog (b : Buffers) : List Event :=
  [⟨b.entry + 864,2,[]⟩,
   ⟨b.entry + 866,3,[]⟩,
   ⟨b.entry + 869,3,[]⟩]

theorem rejectPath (e : Loaded load a) (h : Live a s 864) :
    ∃ t, Runs a (rejectLog a.b) s t ∧ Answer a t reject := by
  have p := h.atPC
  let u208 := op31c9 s
  have r207 := site207 e p
  have p208 : At a u208 866 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 2 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u209 := op4531c0 u208
  have r208 := site208 e p208
  have p209 : At a u209 869 := by
    refine ⟨?_,p208.live,p208.frame⟩
    change u208.rip + 3 = _
    rw [p208.pc,BitVec.add_assoc]
    rfl
  let u210 := op4531c9 u209
  have r209 := site209 e p209
  have p210 : At a u210 872 := by
    refine ⟨?_,p209.live,p209.frame⟩
    change u209.rip + 3 = _
    rw [p209.pc,BitVec.add_assoc]
    rfl
  have run := r207.append (r208.append (r209))
  simp only [observe,p.pc,p208.pc,p209.pc,List.cons_append,List.nil_append] at run
  exact ⟨u210,run,⟨p210,h.stack,h.bank,h.ambient,h.out⟩,rfl,rfl,rfl⟩

theorem rejectScope (e : Loaded load a) :
    Scoped os.profile a.b (rejectLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 864) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 866) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 869) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

end Quic.CertExts.X86_64
