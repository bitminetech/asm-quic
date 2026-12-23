import Proofs.QuicInitialInstallPrepared
import Proofs.QuicInitialInstallX86Gate
namespace Quic.InitialInstall.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InitialInstall.Registered
open Quic.HkdfExtract (atByte within inside plus Delta)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}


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

structure Ready (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base+30
  live : t.ms = none
  df : t.flags.df = false
  sp : t.regs.rsp = spot s 1936
  conn : t.regs.rbx = s.regs.rbx
  stable : Stable s t.mem
  data : Prepared (bottom s) 2144 (pointers base s) (count s) s.mem.read t.mem.read (spot s 1968) []

theorem ready (h : Issued base s t) (e : Entry os base s)
    {log} (run : Quic.InitialDerive.X86_64.RunTo os (childPC base) t u log) : Ready base s u := by
  obtain ⟨_,_,_,_,_,_,_,_,live,pc,sp,_,regs,df,post⟩ := run
  rw [h.low,h.args,h.length e] at post
  refine ⟨pc.trans h.ret,live,df,?_,(congrArg Prod.fst regs).trans h.conn,?_,
    prepared e.buffers e.stack (by decide) (by decide) e.length (fun _ => h.fixed.same e) post⟩
  · rw [sp,h.sp];exact plus _ 1928 8
  · intro a ha
    refine (post.frame a ?_ ?_).trans (h.fixed.stable e a ha)
    · rw [within,e.low]
      have := e.stackLower
      rcases ha with off|saved
      · have := off.1;unfold stackFree outside at this;omega
      · omega
    · rw [Quic.InitialDerive.size]
      change ¬within (atByte (bottom s) 1968) 96 a
      rw [within,e.stack.index (by decide),e.low]
      have := e.stackLower
      rcases ha with off|saved
      · have := off.1;unfold stackFree outside at this;omega
      · omega

#print axioms ready
end Quic.InitialInstall.X86_64
