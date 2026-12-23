import Expected.QuicInitialInstallRISCV64Outcome
import Proofs.QuicInitialInstallRISCV64Flag
noncomputable section
namespace Quic.InitialInstall.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InitialInstall.Registered
open Quic.HkdfExtract (atByte within)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}


open Quic.HkdfExtract (plus)

open Quic.InstallKeys (Direction)
open Quic.InstallKeys.RISCV64 (wordRead)
variable {d : Direction} {done : List UInt8}


def rxLog (p : Placement) (base : Address) (s : RAMMachine) :=
  initialLog base s ++ (rxChooseLog p base s ++ (rxCountLog base s ++ rxDispatchLog base))

def txLog (p : Placement) (base : Address) (s : RAMMachine) :=
  rxReloadLog base s ++
  ([touch base 138 false (conn s+16) 8] ++ (txChooseLog p base s ++ (txCountLog base s ++ txDispatchLog base)))

def tailLog (base : Address) (s : RAMMachine) :=
  txReloadLog base s ++ (flagLog base (conn s+344) ++ restoreLog base (stack s))

def trace (p : Placement) (base : Address) (s : RAMMachine) (log : Quic.InitialDerive.RISCV64.Trace) : Trace :=
  ⟨launchLog base s,log,rxLog p base s,copyLog p base s .rx,txLog p base s,copyLog p base s .tx,tailLog base s⟩

theorem rxBound (p : Placement) (base : Address) (s : RAMMachine) : (rxLog p base s).length ≤ 17 := by
  simp only [rxLog,rxChooseLog,rxCountLog,rxDispatchLog,initialLog,
    List.length_append,List.length_cons,List.length_nil]
  split <;> simp

theorem txBound (p : Placement) (base : Address) (s : RAMMachine) : (txLog p base s).length ≤ 16 := by
  simp only [txLog,txChooseLog,txCountLog,txDispatchLog,rxReloadLog,
    List.length_append,List.length_cons,List.length_nil]
  split <;> simp

theorem sameTrace (pub : Public p s t) (base : Address) (log : Quic.InitialDerive.RISCV64.Trace) :
    trace p base s log = trace p base t log := by
  have roleEq : role (pointers base s) (view p s).byteAt = role (pointers base t) (view p t).byteAt := by
    have eq := pub.2.2.2.2.1
    unfold roleWord at eq
    rw [wordRead,wordRead] at eq
    exact eq
  simp only [trace,launchLog,rxLog,txLog,tailLog,rxReloadLog,txReloadLog,copyLog,
    initialLog,rxChooseLog,txChooseLog,rxCountLog,txCountLog,selectedRole,
    source,roleEq]
  simp only [target,dest,record,pointers,slot,stack,bottom,pub.1,pub.2.1] <;> rfl

end Quic.InitialInstall.RISCV64
