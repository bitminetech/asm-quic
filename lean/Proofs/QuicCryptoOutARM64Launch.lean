import Proofs.QuicCryptoOutARM64Pack
import Proofs.QuicCryptoOutWords

namespace Quic.CryptoOut.ARM64

open Arm64
open Quic.Baseline Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def launchLog (p : Buffers) : List Event :=
  [⟨p.entry + 92, 4, []⟩,
   ⟨p.entry + 96, 4, []⟩,
   ⟨p.entry + 100, 4, []⟩,
   ⟨p.entry + 104, 4, []⟩]

theorem launchScope (e : Loaded load a) :
    Scoped os.profile a.b (launchLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 268 := size os a.b
  refine Scoped.cons (g.observed (d := 92) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 96) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 100) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 104) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem launch (e : Loaded load a) (d : Packed a s) :
    ∃ t, Runs a (launchLog a.b) s t ∧ InCall a t := by
  have c := d.held
  have h := d.base
  have p := h.here
  let u24 := opaa1303e0 s
  have r23 := site23 e p
  have p24 : At a u24 96 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u25 := op910183e1 u24
  have r24 := site24 e p24
  have p25 : At a u25 100 := by
    refine ⟨?_,p24.live,p24.frame⟩
    change u24.pc + 4 = _
    rw [p24.pc,BitVec.add_assoc]
    rfl
  let u26 := op9101a3e2 u25
  have r25 := site25 e p25
  have p26 : At a u26 104 := by
    refine ⟨?_,p25.live,p25.frame⟩
    change u25.pc + 4 = _
    rw [p25.pc,BitVec.add_assoc]
    rfl
  have run := r23.append (r24.append (r25))
  let t := op97ffeae6 u26
  have call := site26 e p26
  refine ⟨t,run.append call,⟨p.frame,h.sp,p.live,?_,?_,c.state,?_,?_⟩,d.stage,c.bank,
    c.state,c.msg,c.slot,c.tls,c.count,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28⟩
  · change u26.pc + (-21608) = _
    rw [p26.pc];exact alloc_target e
  · change u26.pc + 4 = _
    rw [p26.pc,BitVec.add_assoc];rfl
  · change s.sp + 96 = _
    rw [h.sp,requestAddr]
  · change s.sp + 104 = _
    rw [h.sp,outputAddr]

end Quic.CryptoOut.ARM64
