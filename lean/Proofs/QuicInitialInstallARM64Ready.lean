import Proofs.QuicInitialDeriveARM64Frame
import Proofs.QuicInitialInstallPrepared
import Proofs.QuicInitialInstallARM64Gate
namespace Quic.InitialInstall.ARM64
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



structure Ready (base : Address) (s t : State) : Prop where
  pc : t.pc = base+44
  live : t.status = .Running
  sp : t.sp = spot s 1904
  conn : reg t 19 = reg s 19
  stable : Stable s t.mem
  data : Prepared (bottom s) 2112 (pointers base s) (count s) s.mem.read8 t.mem.read8 (spot s 1904) []

theorem ready (h : Issued base s t) (e : Entry os base s)
    (entry : Quic.InitialDerive.ARM64.Entry os (childPC base) t)
    {log} (run : Quic.InitialDerive.ARM64.RunTo os (childPC base) t u log) : Ready base s u := by
  obtain ⟨_,_,_,_,_,_,_,_,live,pc,sp,_,regs,kept,post⟩ := run
  rw [h.low,h.args,h.length e] at post
  refine ⟨pc.trans h.ret,live,sp.trans h.sp,(regs ⟨0,by decide⟩).trans h.conn,
    ⟨h.fixed.stable.keep.trans kept.keep,?_⟩,
    prepared e.buffers e.stack (by decide) (by decide) e.length (h.same e) post⟩
  intro a ha
  refine (kept.clearRead entry ?_).trans (h.fixed.stable.frame a ha)
  unfold Quic.InitialDerive.ARM64.free Quic.InitialDerive.ARM64.stackFree
  rw [h.output,h.sp,spot,e.stack.index (by decide),e.low]
  have := e.room
  rw [within,e.stack.index (by decide),e.low]
  rcases ha with off|saved
  · have := off.1;unfold stackFree at this;constructor <;> omega
  · constructor <;> omega

#print axioms ready
end Quic.InitialInstall.ARM64
