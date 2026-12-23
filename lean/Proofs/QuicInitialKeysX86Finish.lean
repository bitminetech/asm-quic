import Proofs.QuicInitialKeysX86Gate
namespace Quic.InitialKeys.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InitialKeys.Registered
open Quic.HkdfExtract (atByte within inside plus Delta)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}


theorem safeSaved (e : Entry os base s) (p : Val)
    (hp : free s p ∨ (s.regs.rsp.toNat-48 ≤ p.toNat ∧ p.toNat < s.regs.rsp.toNat+8)) :
    ¬within (bottom s) 1936 p ∧ ¬within (pointers base s).dst 96 p := by
  have := e.stackLower
  rcases hp with free|saved
  · exact ⟨Quic.DeriveKeys.subspan (by decide) (e.off.mp free.1),free.2⟩
  · rw [within,e.low]
    exact ⟨by omega,fun h => e.buffers.output.apart _ h (by rw [within,e.low];omega)⟩

theorem Fixed.stable (h : Fixed s m) (e : Entry os base s) : Stable s m := by
  intro p hp
  apply h
  rw [within,e.stack.index (by decide),e.low]
  have := e.stackLower
  rcases hp with off|spill
  · have := off.1
    unfold stackFree outside at this
    omega
  · omega

def exitLog (base : Val) (s : Cpu) : List Event := [⟨base+45,5,[]⟩] ++ popLog base s.regs.rsp

theorem finish (e : Entry os base s) (ok : count s ≤ 20)
    (path : Path base s (launchLog base s) t) (h : Issued base s t)
    (child : Quic.InitialDerive.X86_64.Entry os (childPC base) t ∧ Quic.InitialDerive.X86_64.Grants os (childPC base) t)
    {log} (run : Quic.InitialDerive.X86_64.RunTo os (childPC base) t u log) :
    Run os base s (.accept (launchLog base s) log (exitLog base s)) := by
  have steps := run
  obtain ⟨_,_,_,_,_,_,_,_,live,pc,sp,_,_,df,post⟩ := steps
  rw [h.low,h.args,h.length e] at post
  have stable : Stable s u.mem := by
    intro a ha
    obtain ⟨off,sep⟩ := safeSaved e a ha
    refine (post.frame a off ?_).trans (h.fixed.stable e a ha)
    rw [Quic.InitialDerive.size]
    exact sep
  have step := single45 (s:=u) (stable.code e) (pc.trans h.ret) live
  have pos : (op45 u).rip = base+50 := by
    change u.rip+5 = _
    rw [pc,h.ret,BitVec.add_assoc];rfl
  have stack : (op45 u).regs.rsp = s.regs.rsp-88 := by
    change u.regs.rsp = _
    rw [sp,h.sp];unfold spot atByte bottom;bv_omega
  obtain ⟨out,exit,mem,sp',ret,live',regs,res,f⟩ :=
    restorePath (t:=op45 u) e ⟨pos,live,stack,stable⟩
  refine ⟨out,⟨ok,t,u,path,rfl,child,run,step.trans exit,rfl⟩,live',ret,sp',regs,f.trans df,?_⟩
  rw [mem,res]
  exact accepted (depth:=1936) e.buffers (by decide) ok (fun _ => h.fixed.same e) post

#print axioms finish
end Quic.InitialKeys.X86_64
