import Expected.QuicPeerIDOkARM64Entry
namespace Quic.PeerIDOk.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base delta a p : Address} {s t u : State}

open Crypto.ARM64.Imported (InstructionObservation)
open Native (inside)

def Confined (b : Address) (u : State) (body : List InstructionObservation) :=
  ∀ obs ∈ body,
    (∀ i < 4, inside (obs.pc + BitVec.ofNat 64 i) b 896) ∧
    (∀ a ∈ obs.accesses, ∀ i < a.bytes,
      let p := a.address + BitVec.ofNat 64 i
      if a.write then inside p (u.readReg64 .x1) 32 ∨ inside p (u.sp - 416) 416
      else (inside p (u.readReg64 .x0) 152 ∨ inside p b 896) ∨
        inside p (u.readReg64 .x1) 32 ∨ inside p (u.sp - 416) 416) ∧
    (u.sp.toNat - 416 ≤ obs.sp.toNat ∧ obs.sp.toNat ≤ u.sp.toNat ∧
      u.sp.toNat - 416 ≤ obs.nextSP.toNat ∧ obs.nextSP.toNat ≤ u.sp.toNat ∧
      obs.sp.toNat % 16 = 0 ∧ obs.nextSP.toNat % 16 = 0)


def HashRun (n : Nat) (b : Address) (u : State) (obs : List InstructionObservation) (v : State) :=
  Confined b u obs ∧ Native.Fetched b u obs v ∧
  Crypto.ARM64.Imported.runToReturn (Crypto.ARM64.Imported.program b)
    (Native.budget n) u = some v ∧ obs.length ≤ Native.budget n ∧ ShaReturn u v

end Quic.PeerIDOk.ARM64
