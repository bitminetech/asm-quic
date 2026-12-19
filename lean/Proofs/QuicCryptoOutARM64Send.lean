import Proofs.QuicCryptoOutARM64Form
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

def sendLog (p : Buffers) : List Event :=
  [⟨p.entry + 160, 4, []⟩,
   ⟨p.entry + 164, 4, []⟩,
   ⟨p.entry + 168, 4, []⟩,
   ⟨p.entry + 172, 4, []⟩]

theorem sendScope (e : Loaded load a) :
    Scoped os.profile a.b (sendLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 268 := size os a.b
  refine Scoped.cons (g.observed (d := 160) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 164) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 168) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 172) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

structure Transfer (a : Invocation os) (s : State) : Prop where
  frame : Framed a s
  held : Held a s
  args : Descriptor os.profile a.b a.x (bytes s.mem)
  live : s.status = .Running
  pc : s.pc = a.b.append
  link : reg s 30 = a.b.entry + 176
  sp : s.sp = frameBase a.b
  state : reg s 0 = a.b.state + BitVec.ofNat 64 a.x.request.transcript
  msg : reg s 1 = a.b.msg
  desc : reg s 2 = a.b.descriptor os.profile

theorem send (e : Loaded load a) (d : Formed a s) :
    ∃ t, Runs a (sendLog a.b) s t ∧ Transfer a t := by
  have c := d.held
  have h := d.base
  have p := h.here
  let u41 := opaa1403e0 s
  have r40 := site40 e p
  have p41 : At a u41 164 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u42 := opaa1603e1 u41
  have r41 := site41 e p41
  have p42 : At a u42 168 := by
    refine ⟨?_,p41.live,p41.frame⟩
    change u41.pc + 4 = _
    rw [p41.pc,BitVec.add_assoc]
    rfl
  let u43 := op910183e2 u42
  have r42 := site42 e p42
  have p43 : At a u43 172 := by
    refine ⟨?_,p42.live,p42.frame⟩
    change u42.pc + 4 = _
    rw [p42.pc,BitVec.add_assoc]
    rfl
  have run := r40.append (r41.append (r42))
  let t := op97fffdc1 u43
  have call := site43 e p43
  refine ⟨t,run.append call,p.frame,⟨c.bank,c.state,c.msg,c.slot,c.tls,c.count,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28⟩,d.args,p.live,?_,?_,h.sp,c.tls,c.msg,?_⟩
  · change u43.pc + (-2300) = _
    rw [p43.pc];exact append_target e
  · change u43.pc + 4 = _
    rw [p43.pc,BitVec.add_assoc];rfl
  · change s.sp + 96 = _
    rw [h.sp,descriptorAddr]

end Quic.CryptoOut.ARM64
