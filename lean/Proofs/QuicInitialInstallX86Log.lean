import Expected.QuicInitialInstallX86Outcome
import Proofs.QuicExpandLabelX86If
import Proofs.QuicInitialInstallX86Flag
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


open Quic.InstallKeys (Direction)
open Quic.InstallKeys.X86_64 (wordRead)
variable {d : Direction} {done : List UInt8}


def rxLog (base : Val) (s : Cpu) :=
  rxSelectLog base s ++ (rxAlignLog base ++ rxStoreLog base s)

def txLog (base : Val) (s : Cpu) :=
  rxReloadLog base s ++
  (txSelectLog base s ++ (txAlignLog base ++ txStoreLog base s))

def tailLog (base : Val) (s : Cpu) :=
  txReloadLog base s ++ (flagLog base (s.regs.rbx+344) ++ popLog base s.regs.rsp)

def trace (base : Val) (s : Cpu) (log : Quic.InitialDerive.X86_64.Trace) : Trace :=
  ⟨launchLog base s,log,rxLog base s,copyLog base s .rx,txLog base s,copyLog base s .tx,tailLog base s⟩

theorem rxBound (base : Val) (s : Cpu) : (rxLog base s).length ≤ 18 := by
  simp only [rxLog,rxSelectLog,rxChooseLog,rxAlignLog,rxStoreLog,
    List.length_append,List.length_cons,List.length_nil]
  split <;> simp

theorem txBound (base : Val) (s : Cpu) : (txLog base s).length ≤ 18 := by
  simp only [txLog,txSelectLog,txChooseLog,txAlignLog,txStoreLog,rxReloadLog,
    List.length_append,List.length_cons,List.length_nil]
  split <;> simp

theorem copyBound (base : Val) (s : Cpu) (d : Direction) : (copyLog base s d).length ≤ 52 := by
  simp [copyLog,Quic.Copy.X86_64.expectedTrace,Quic.Copy.X86_64.transfers]

theorem sameTrace (pub : Public s t) (base : Val) (log : Quic.InitialDerive.X86_64.Trace) :
    trace base s log = trace base t log := by
  have roleEq : role (pointers base s) s.mem.read = role (pointers base t) t.mem.read := by
    have eq := pub.2.2.2.1
    unfold roleWord at eq
    rw [wordRead,wordRead] at eq
    exact eq
  simp only [trace,launchLog,rxLog,txLog,tailLog,rxReloadLog,txReloadLog,copyLog,
    rxSelectLog,txSelectLog,rxChooseLog,txChooseLog,rxStoreLog,txStoreLog,
    source,roleEq]
  simp only [target,dest,record,pointers,spot,bottom,pub.1,pub.2.1]

end Quic.InitialInstall.X86_64
