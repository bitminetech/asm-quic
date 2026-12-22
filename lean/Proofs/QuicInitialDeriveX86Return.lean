import Proofs.QuicInitialDeriveX86Gate
import Proofs.QuicInstallKeysX86Bridge
import Proofs.QuicDeriveSecretX86Exit

namespace Quic.InitialDerive.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InitialDerive.Registered
open Quic.HkdfExtract (atByte within Delta inside plus)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}



open Quic.ExpandLabel (collect collect_eq)
variable {done : List UInt8} {side : Side} {ra start : Nat} {target : Val}


theorem safeSaved (e : Entry os base s) (p : Val)
    (hp : free s p ∨ (s.regs.rsp.toNat-48 ≤ p.toNat ∧ p.toNat < s.regs.rsp.toNat+8)) :
    ¬within (bottom s) 1856 p ∧ ¬within (pointers base s).dst 96 p := by
  have := e.stackLower
  rcases hp with free|saved
  · exact ⟨Quic.DeriveKeys.subspan (by decide) (e.off.mp free.1),free.2⟩
  · rw [within,e.low]
    exact ⟨by omega,fun h => e.buffers.output.apart _ h (by rw [within,e.low];omega)⟩

theorem ForExpand.finish (r : ForExpand base s t side ra done) (e : Entry os base s)
    (le : done.length ≤ 96) {log}
    (run : Quic.ExpandLabel.X86_64.RunTo os (expandPC base) t u log) :
    Phase base s u ra done ∧ keyAt base s u side := by
  obtain ⟨_,_,_,_,_,⟨sp,pc,live,regs,df,ret,post⟩,_⟩ := run
  rw [r.low,r.args] at post
  have layout := x86Layout e.stack
  obtain ⟨prog,seed,key⟩ := r.progress.expand e.buffers le layout.workspace
    (inStack e.stack (i:=96) (j:=1432) (by decide))
    (stackSpan e.stack (by decide) (by decide) (by decide) (by decide)) r.seed e.literal post
  refine ⟨⟨pc.trans r.link,live,df,?_,(congrArg (fun z => z.2.1) regs).trans r.dst,?_,prog,seed⟩,key⟩
  · rw [sp,r.sp];exact plus _ 1528 8
  · intro p hp
    have off := (safeSaved e p hp).1
    have g : Quic.HkdfExtract.Stack (bottom s) 1856 := by
      exact ⟨by have := e.stack.fits;omega,e.stack.aligned⟩
    refine Eq.trans (post.2 p ?_ ?_) (r.stable p hp)
    · exact fun h => off (inStack g (by decide) p h)
    · change ¬within (spot s 1696) 32 p
      exact fun h => off (inStack g (by decide) p h)

theorem ForDerive.finish (r : ForDerive base s t side ra done) (e : Entry os base s)
    (pos : done.length = side.start) {log}
    (run : Quic.DeriveKeys.X86_64.RunTo os (derivePC base) t u log)
    (df : u.flags.df = false) :
    Phase base s u ra (done ++ keys (input (pointers base s) (count s) s.mem.read) side) ∧
    u.regs.rax = atByte s.regs.rdi side.start + 48 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,live,pc,sp,ret,regs,post⟩ := run
  rw [r.low,r.args] at post
  have layout := x86Layout e.stack
  obtain ⟨prog,seed⟩ := r.progress.derive e.buffers pos layout.workspace (by decide)
    (layout.late (by decide) (by decide)) r.seed r.key post
  refine ⟨⟨pc.trans r.link,live,df,?_,(congrArg (fun z => z.2.1) regs).trans r.dst,?_,prog,seed⟩,?_⟩
  · rw [sp,r.sp];exact plus _ 1528 8
  · intro p hp
    obtain ⟨off,sep⟩ := safeSaved e p hp
    refine Eq.trans (post.frame p (Quic.DeriveKeys.subspan (by decide) off) ?_) (r.stable p hp)
    rw [Quic.DeriveKeys.length]
    exact fun h => sep (e.buffers.half (k:=side) h)
  · have dst : t.regs.rsi = atByte s.regs.rdi side.start := congrArg Quic.DeriveKeys.Args.dst r.args
    rw [ret,dst]

#print axioms ForExpand.finish
#print axioms ForDerive.finish
end Quic.InitialDerive.X86_64
