import Proofs.QuicDerTimeCivil
import Proofs.QuicDerTimeARM64Validation

namespace Quic.DerTime.ARM64

open Arm64
open Quic.Baseline Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

variable {n : Nat}

structure WithTime (a : Invocation os) (s : State) (n off : Nat) : Prop where
  live : Live a s off
  year : reg s 20 = yearWord a.input n
  month : reg s 21 = (value a.input n 1)
  day : reg s 22 = (value a.input n 2)
  clock : reg s 23 = clockWord a.input n

def sumLog (b : Buffers) : List Event :=
  [⟨b.entry + 352,4,[]⟩,
   ⟨b.entry + 356,4,[]⟩,
   ⟨b.entry + 360,4,[]⟩,
   ⟨b.entry + 364,4,[]⟩]

theorem sumTime (e : Loaded load a) (c : ClockRegs a s n 352) :
    ∃ t, Runs a (sumLog a.b) s t ∧ WithTime a t n 368 := by
  have h := c.fields.live
  have p := h.atPC
  let u89 := opd281c20c s
  have r88 := site88 e p
  have p89 : At a u89 356 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u90 := op9b0c2d37 u89
  have r89 := site89 e p89
  have p90 : At a u90 360 := by
    refine ⟨?_,p89.live,p89.frame⟩
    change u89.pc + 4 = _
    rw [p89.pc,BitVec.add_assoc]
    rfl
  let u91 := opd280078c u90
  have r90 := site90 e p90
  have p91 : At a u91 364 := by
    refine ⟨?_,p90.live,p90.frame⟩
    change u90.pc + 4 = _
    rw [p90.pc,BitVec.add_assoc]
    rfl
  let u92 := op9b0c5d57 u91
  have r91 := site91 e p91
  have p92 : At a u92 368 := by
    refine ⟨?_,p91.live,p91.frame⟩
    change u91.pc + 4 = _
    rw [p91.pc,BitVec.add_assoc]
    rfl
  have run := r88.append (r89.append (r90.append (r91)))
  refine ⟨u92,run,⟨⟨p92.pc,p.live,p.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved⟩,c.year,c.month,c.day,?_⟩
  change reg s 11 + reg s 9 * 3600 + reg s 10 * 60 = _
  rw [c.second,c.hour,c.minute,clockWord]
  ac_rfl

theorem sumScope (e : Loaded load a) :
    Scoped os.profile a.b (sumLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 580 := size os a.b
  refine Scoped.cons (g.observed (d := 352) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 356) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 360) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 364) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

end Quic.DerTime.ARM64
