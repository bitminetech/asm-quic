import Proofs.QuicHkdfExtractARM64Start
namespace Quic.HkdfExtract.ARM64
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}


theorem zeroLength (base : Address) (s : State) (k : Nat) :
    (zeroLog base s k).length = 26 := by
  simp [zeroLog,Quic.Zero.ARM64.expectedTrace,Quic.Zero.ARM64.loopTrace,
    Quic.Zero.ARM64.chunkWidth,Quic.Zero.ARM64.coreTrace]

theorem copyLength (base : Address) (s : State) (a : Address) (k : Nat) :
    (copyLog base s a k).length = 30 := by
  simp [copyLog,Quic.Copy.ARM64.expectedTrace,Quic.Copy.ARM64.loopTrace,
    Quic.Copy.ARM64.chunkWidth,Quic.Copy.ARM64.coreTrace]

theorem startBound (base : Address) (s : State) : steps (startLog base s) ≤ 185 := by
  simp only [startLog,selectLog38,selectLog64]
  repeat' split
  all_goals simp [steps,Segment.steps,initLog,prefixLog,clearLog28,clearLog33,zeroLength,
    testLog38,testLog64,checkLog39,checkLog65,wordsLog48,wordsLog74,copyLength,launchLog,
    loopLog,slotLog,testWordLog,pieceWordLog,testByteLog]

end Quic.HkdfExtract.ARM64
