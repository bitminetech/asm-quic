import Proofs.QuicCryptoOutARM64Bank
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

def packLog (os : OS) (p : Buffers) : List Event :=
  [⟨p.entry + 84, 4, []⟩,
   ⟨p.entry + 88, 4, [(.write, p.allocRequest os.profile,8)]⟩]

theorem packScope (e : Loaded load a) :
    Scoped os.profile a.b (packLog os a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 268 := size os a.b
  refine Scoped.cons (g.observed (d := 84) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 88) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, a.b.allocRequest os.profile,8) from .inr g.request.1))) ?_
  exact Scoped.empty

structure Packed (a : Invocation os) (s : State) : Prop where
  base : Base a s 92
  held : Held a s
  stage : Staged os.profile a.b (bytes s.mem) a.x.arena

theorem pack (e : Loaded load a) (c : Active a s 84) :
    ∃ t, Runs a (packLog os a.b) s t ∧ Packed a t := by
  have bank : Bank a (bytes s.mem) := ⟨c.bank⟩
  have p := c.here
  let u22 := opd281fe09 s
  have r21 := site21 e p
  have p22 : At a u22 88 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r21
  let u23 := opf90033e9 u22
  have sp : u22.sp = frameBase a.b := c.sp
  have r := site22 e p22 (aligned_sp e sp) (by
    rw [sp,←requestAddr os];exact p.frame.write e _ _ (.inr e.geometry.request.1))
  have store : u23.mem = s.mem.write64 (a.b.allocRequest os.profile) 4080 := by
    change s.mem.write64 (s.sp+96) 4080 = _
    rw [c.sp,requestAddr]
  obtain ⟨frame,mem⟩ := store_at e p.frame (.inr e.geometry.request.1) store
  have carried : Held a u23 := by
    refine ⟨?_,c.state,c.msg,c.slot,c.tls,c.count,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28⟩
    rw [mem];exact bank.store e (requestLocal e).1 _
  refine ⟨u23,?_,carried.base ⟨?_,p.live,frame⟩ c.sp,carried,?_⟩
  · simp only [observe,sp] at r
    unfold packLog;rw [requestAddr];exact run.append r
  · change u22.pc + 4 = _
    rw [p22.pc,BitVec.add_assoc];rfl
  · rw [mem];exact staging e c.view

end Quic.CryptoOut.ARM64
