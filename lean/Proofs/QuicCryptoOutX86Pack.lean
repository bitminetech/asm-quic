import Proofs.QuicCryptoOutX86Bank
import Proofs.QuicCryptoOutWords

namespace Quic.CryptoOut.X86_64

open X86
open Quic.Baseline Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def packLog (os : OS) (p : Buffers) : List Event :=
  [⟨p.entry + 77, 9, [(.write, p.allocRequest os.profile,8)]⟩]

theorem packScope (e : Loaded load a) :
    Scoped os.profile a.b (packLog os a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 256 := size os a.b
  refine Scoped.cons (g.observed (d := 77) (w := 9) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, a.b.allocRequest os.profile,8) from .inr g.request.1))) ?_
  exact Scoped.empty

structure Packed (a : Invocation os) (s : Cpu) : Prop where
  base : Base a s 86
  held : Held a s
  stage : Staged os.profile a.b (bytes s.mem) a.x.arena

theorem pack (e : Loaded load a) (c : Active a s 77) :
    ∃ t, Runs a (packLog os a.b) s t ∧ Packed a t := by
  have bank : Bank a (bytes s.mem) := ⟨c.bank,c.savedCount⟩
  have p := c.here
  let u22 := op48c7442410f00f0000 s
  have r := site21 e p
  have store : u22.mem = s.mem.writeSize .q (a.b.allocRequest os.profile) 4080 := by
    change s.mem.writeSize .q (s.regs.rsp+16) 4080 = _
    rw [c.sp,requestAddr]
  obtain ⟨frame,mem⟩ := store_at e p.frame (.inr e.geometry.request.1) store
  have carried : Held a u22 := by
    refine ⟨?_,c.state,c.msg,c.slot,c.tls,c.ambient,c.r14,c.r15⟩
    rw [mem];exact bank.store e (requestLocal e).1 _
  refine ⟨u22,?_,carried.base ⟨?_,p.live,frame⟩ c.sp,carried,?_⟩
  · simp only [observe,p.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,c.sp,Bool.false_eq_true,if_false,
      show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at r
    unfold packLog;rw [requestAddr];exact r
  · change s.rip + 9 = _
    rw [p.pc,BitVec.add_assoc];rfl
  · rw [mem];exact staging e c.view

end Quic.CryptoOut.X86_64
