import Proofs.QuicInitialKeysARM64Gate
namespace Quic.InitialKeys.ARM64
open Quic.HkdfExtract (atByte within plus Stack Delta inside)
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}



theorem safeSaved (e : Entry os base s) (p : Address) (hp : protectedAt s p) :
    (p.toNat < s.sp.toNat-2000 ∨ s.sp.toNat-96 ≤ p.toNat) ∧ ¬within (pointers base s).dst 96 p := by
  have := e.room
  rcases hp with free|saved
  · have off := free.1
    unfold stackFree at off
    exact ⟨by omega,free.2⟩
  · exact ⟨.inr saved.1,fun h => e.buffers.output.apart _ h (by rw [within,e.low];omega)⟩

def exitLog (base : Address) (s : State) : List Event := [⟨base+64,4,[]⟩] ++ restoreLog base (stack s)

theorem finish (e : Entry os base s) (ok : count s ≤ 20)
    (path : Path (win os) base s (launchLog base s) t) (h : Issued base s t)
    (child : Quic.InitialDerive.ARM64.Entry os (childPC base) t ∧ Quic.InitialDerive.ARM64.Grants os (childPC base) t)
    {log} (run : Quic.InitialDerive.ARM64.RunTo os (childPC base) t u log) :
    Run os base s (.accept (launchLog base s) log (exitLog base s)) := by
  have steps := run
  obtain ⟨_,_,_,_,_,_,_,_,live,pc,sp,_,_,kept,post⟩ := steps
  rw [h.low,h.args,h.length e] at post
  have stable : Stable s u.mem := by
    refine ⟨h.fixed.stable.keep.trans kept.keep,?_⟩
    intro a ha
    obtain ⟨off,sep⟩ := safeSaved e a ha
    refine (kept.clearRead child.1 ?_).trans (h.fixed.stable.frame a ha)
    unfold Quic.InitialDerive.ARM64.free Quic.InitialDerive.ARM64.stackFree
    rw [h.output,h.sp,stackNat e]
    have := e.room
    exact ⟨by omega,sep⟩
  have retPC : u.pc = base+64 := pc.trans h.ret
  have step := one (s:=u) (k:=16) (stable.code e) (by decide) retPC live (dec16 (win os)) (op16_eq _ _)
  have pos : (op16 u).pc = base+68 := by
    change u.pc+4 = _
    rw [retPC,BitVec.add_assoc];rfl
  obtain ⟨out,exit,mem,sp',ret,live',res,regs⟩ :=
    restorePath (t:=op16 u) e ⟨pos,live,sp.trans h.sp,stable⟩
  refine ⟨out,⟨ok,t,u,path,rfl,child,run,step.trans exit,rfl⟩,live',ret,sp',regs,?_⟩
  rw [mem,res]
  exact accepted (depth:=1904) e.buffers (by decide) ok (h.same e) post

#print axioms finish
end Quic.InitialKeys.ARM64
