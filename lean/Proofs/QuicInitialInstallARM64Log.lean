import Expected.QuicInitialInstallARM64Outcome
import Proofs.QuicSendVNAlign
import Proofs.QuicInitialInstallARM64Flag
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



open Quic.InstallKeys (Direction)
open Quic.InstallKeys.ARM64 (wordRead)
variable {d : Direction} {done : List UInt8}


def rxLog (base : Address) (s : State) :=
  rxSelectLog base s ++ (rxStageLog base s ++ (rxAlignLog base ++ rxSetup base))

def txLog (base : Address) (s : State) :=
  rxReloadLog base s ++
  (txSelectLog base s ++ (txStageLog base s ++ (txAlignLog base ++ txSetup base)))

def tailLog (base : Address) (s : State) :=
  txReloadLog base s ++ (flagLog base (reg s 19+344) ++ restoreLog base (stack s))

def trace (base : Address) (s : State) (log : Quic.InitialDerive.ARM64.Trace) : Trace :=
  ⟨launchLog base s,log,rxLog base s,copyLog base s .rx,txLog base s,copyLog base s .tx,tailLog base s⟩

theorem rxBound (base : Address) (s : State) : (rxLog base s).length ≤ 16 := by
  simp only [rxLog,rxSelectLog,rxStageLog,rxAlignLog,rxSetup,
    List.length_append,List.length_cons,List.length_nil]
  decide

theorem txBound (base : Address) (s : State) : (txLog base s).length ≤ 15 := by
  simp only [txLog,txSelectLog,txStageLog,txAlignLog,txSetup,rxReloadLog,
    List.length_append,List.length_cons,List.length_nil]
  decide

open Quic.Copy.ARM64 (loopTrace coreTrace chunkWidth)

private theorem loopBound (base dst src : Address) (n : Nat) (eight : Bool) :
    (loopTrace base dst src n eight).length ≤ 6*n + (if eight then 5 else 3) := by
  rw [loopTrace]
  split
  next h =>
    have len : (coreTrace base dst src 0 (chunkWidth eight)).length ≤ 6 := by
      cases eight <;> simp [coreTrace,chunkWidth]
    have recBound := loopBound base (Quic.Copy.address dst (chunkWidth eight))
      (Quic.Copy.address src (chunkWidth eight)) (n-chunkWidth eight) eight
    simp only [List.length_append]
    have : 0 < chunkWidth eight := by cases eight <;> decide
    omega
  next =>
    cases eight
    · simp
    · simp only [if_true,List.length_append,List.length_cons,List.length_nil]
      have := loopBound base dst src n false
      simp only [Bool.false_eq_true,if_false] at this
      omega
termination_by 2*n + if eight then 1 else 0
decreasing_by
  · cases eight <;> simp [chunkWidth] at * <;> omega
  · cases eight <;> simp [chunkWidth] at * <;> omega

theorem copyBound (base : Address) (s : State) (d : Direction) : (copyLog base s d).length ≤ 294 := by
  have h := loopBound (copyPC base) (target base s d) (source base s d) 48 true
  simp only [copyLog,Quic.Copy.ARM64.expectedTrace,List.length_cons,if_true] at *
  omega

theorem sameTrace (pub : Public s t) (base : Address) (log : Quic.InitialDerive.ARM64.Trace) :
    trace base s log = trace base t log := by
  have roleEq : role (pointers base s) s.mem.read8 = role (pointers base t) t.mem.read8 := by
    have eq := pub.2.2.2.1
    unfold roleWord at eq
    rw [wordRead,wordRead] at eq
    exact eq
  simp only [trace,launchLog,rxLog,txLog,tailLog,rxReloadLog,txReloadLog,copyLog,
    rxSelectLog,txSelectLog,rxStageLog,txStageLog,
    source,roleEq]
  simp only [target,dest,record,pointers,spot,stack,bottom,pub.1,pub.2.1]

end Quic.InitialInstall.ARM64
