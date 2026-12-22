import Proofs.QuicInitialDeriveX86Link
import Proofs.QuicInitialDeriveX86Restore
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



structure Phase (base : Val) (s t : Cpu) (off : Nat) (done : List UInt8) : Prop where
  pc : t.rip = atByte base off
  live : t.ms = none
  df : t.flags.df = false
  sp : t.regs.rsp = spot s 1536
  dst : t.regs.rbp = s.regs.rdi
  stable : Stable s t.mem
  progress : Progress (bottom s) 1936 (pointers base s) s.mem.read t.mem.read done
  seed : Quic.ExpandLabel.collect t.mem.read (spot s 1664) 32 =
    InitialDerive.initial (input (pointers base s) (count s) s.mem.read)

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

theorem resume (e : Entry os base s) (h : ForExtract os base s t)
    (eff : Extract.Effect (hmacPC (win os) base) (spot s 688) (spot s 1664) t u
      (input (pointers base s) (count s) s.mem.read)) : Phase base s u 289 [] := by
  have d : Delta (bottom s) 688 1168 t.mem.read u.mem.read := by
    intro p off
    apply eff.frame
    rintro (g|g|g)
    · apply off;unfold spot within at g;unfold within;omega
    · exact off (inStack (stackSlice e.stack (i:=688) (n:=1168) (by decide) (by decide) (by decide))
        (by decide) p g)
    · rw [show spot s 1664 = atByte (spot s 688) 976 from (plus (bottom s) 688 976).symm] at g
      exact off (inStack (stackSlice e.stack (i:=688) (n:=1168) (by decide) (by decide) (by decide))
        (by decide) p g)
  have f := h.fixed.next e d (by decide)
  refine ⟨eff.pc.trans ?_,eff.live,?_,eff.sp.trans (plus _ 688 848), (eff.preserved ⟨1,by decide⟩).trans h.dst,
    f.stable e,beginFrame (fun _ hit => f.same e hit),extracted eff.result⟩
  · change t.mem.readSize .q t.regs.rsp = _
    rw [h.sp];exact h.ret
  · exact (congrArg (fun p => p.2.2.2.2.2) eff.platform).trans h.df

#print axioms resume
end Quic.InitialDerive.X86_64
