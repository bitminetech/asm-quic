import Proofs.QuicInitialKeysMemory
import Expected.QuicInitialKeysARM64Outcome
import Proofs.QuicInitialKeysARM64Bridge
import Proofs.QuicInitialKeysARM64Init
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


def rejectLog (base : Address) (s : State) := initLog base s ++ restoreLog base (stack s)

theorem reject (e : Entry os base s) (bad : 20 < count s) :
    Run os base s (.reject (rejectLog base s)) := by
  obtain ⟨t,path,h⟩ := test e
  have pc : t.pc = base+68 := by rw [h.pc,if_neg (Nat.not_le.mpr bad)]
  have stable : Stable s t.mem := by rw [h.mem];exact (initial e).stable
  obtain ⟨out,exit,mem,sp,ret,live,res,regs⟩ :=
    restorePath (t:=t) e ⟨pc,h.live,h.sp,stable⟩
  refine ⟨out,⟨bad,path.trans exit,rfl⟩,live,ret,sp,regs,?_⟩
  rw [res,h.status,mem,h.mem]
  apply rejected bad
  intro a off
  simp only [Memory.read8,(initial e).unchanged a (e.off.mpr off)]

#print axioms reject
end Quic.InitialKeys.ARM64
