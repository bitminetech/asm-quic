import Proofs.QuicInitialKeysMemory
import Expected.QuicInitialKeysRISCV64Outcome
import Proofs.QuicInitialKeysRISCV64Bridge
import Proofs.QuicInitialKeysRISCV64Init
noncomputable section
namespace Quic.InitialKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InitialKeys.Registered
open Quic.HkdfExtract (atByte within)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}


def rejectLog (base : Address) (s : RAMMachine) := initLog base s ++ restoreLog base (stack s)

theorem unchanged (h : u.mem = t.mem) : (view p u).byteAt = (view p t).byteAt :=
  by rw [Quic.InitialDerive.RISCV64.sameView p h]

theorem reject (e : Entry p base s perm) (bad : 20 < count p s) :
    Run p base s perm (.reject (rejectLog base s)) := by
  obtain ⟨t,path,h⟩ := test e
  have pc := h.pos
  rw [if_neg (Nat.not_le.mpr bad)] at pc
  obtain ⟨out,exit,ret,sp,regs,res,mem,frame⟩ :=
    restorePath (t:=t) (result:=2) e ⟨pc,h.kept.sp,h.status,h.kept.slots⟩
  refine ⟨out,⟨bad,path.trans exit,rfl⟩,ret,sp,regs,frame,2,res,?_⟩
  rw [unchanged (p:=p) mem]
  exact rejected bad (fun a off => h.kept.same a (fun hit => off (narrow e hit)))

#print axioms reject
end Quic.InitialKeys.RISCV64
