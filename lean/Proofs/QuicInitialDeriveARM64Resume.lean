import Proofs.QuicInitialDeriveARM64Link
import Proofs.QuicInitialDeriveARM64Restore
import Proofs.QuicHkdfExtractARM64End
namespace Quic.InitialDerive.ARM64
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



structure Phase (base : Address) (s t : State) (off : Nat) (done : List UInt8) : Prop where
  pc : t.pc = atByte base off
  live : t.status = .Running
  sp : t.sp = work s
  dst : reg t 20 = reg s 0
  stable : Stable s t.mem
  progress : Progress (bottom s) 1904 (pointers base s) s.mem.read8 t.mem.read8 done
  seed : Quic.ExpandLabel.collect t.mem.read8 (spot s 1600) 32 =
    InitialDerive.initial (input (pointers base s) (count s) s.mem.read8)

theorem resume (e : Entry os base s) (h : ForExtract os base s t)
    {xs} (run : Quic.HkdfExtract.ARM64.Run (hmacPC (win os) base) t xs u)
    (eff : Extract.ChildEffect (spot s 688) (spot s 1600) t u
      (input (pointers base s) (count s) s.mem.read8)) : Phase base s u 340 [] := by
  have d : Changed s 688 1104 t.mem u.mem := by
    refine ⟨run.keeps,?_⟩
    intro p off
    have g : Stack (spot s 688) 1104 := stackSlice e.stack (by decide) (by decide) (by decide)
    apply eff.frame
    · intro hit;apply off;unfold within at *;omega
    · exact fun hit => off (inStack g (by decide) p hit)
    · rw [show spot s 1600 = atByte (spot s 688) 912 from (plus (bottom s) 688 912).symm]
      exact fun hit => off (inStack g (by decide) p hit)
  have f := h.fixed.next e d (by decide) (by decide) (by decide)
  refine ⟨eff.pc.trans h.ret,eff.live,eff.sp.trans ((plus _ 688 816).trans (workSpot s).symm),
    (eff.preserved ⟨3,by decide⟩).trans h.dst,f.stable,beginFrame ?_,extracted eff.result⟩
  intro p hp
  simp only [Memory.read8,f.unchanged p (e.off.mpr hp)]

#print axioms resume
end Quic.InitialDerive.ARM64
