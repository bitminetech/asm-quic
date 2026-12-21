import Proofs.QuicPacketBuildVarint
import Proofs.QuicPacketBuild

namespace Quic.PacketBuild.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)

def sizedBytes (b : Buffers) (m : Bytes) := longBytes b m ++ VarField.retry.encoded b
def sizedPos (b : Buffers) := 15+b.destinationSize+(VarField.retry.encoded b).length
def tokenMove (b : Buffers) := retryMove b (sizedPos b)
def initialBytes (b : Buffers) (m : Bytes) := sizedBytes b m ++ (tokenMove b).data m

variable {p : Profile} {b : Buffers} {m : Bytes}

theorem sizedBytes_size (b : Buffers) (m : Bytes) : (sizedBytes b m).length = sizedPos b := by
  rw [sizedBytes,List.length_append,longBytes_size,sizedPos]

theorem initialBytes_size (b : Buffers) (m : Bytes) :
    (initialBytes b m).length = sizedPos b + retryCount b := by
  rw [initialBytes,List.length_append,sizedBytes_size,Transfer.length];rfl

theorem retryWidth (ok : retryCount b ≤ retryBudget b) :
    (VarField.retry.encoded b).length = if retryCount b < 64 then 1 else 2 := by
  have lim : retryCount b ≤ 1161 := by unfold retryBudget at ok;omega
  unfold VarField.encoded
  have eq := VarField.exactNumber ok
  have helper (x : UInt64) (h : x.toNat < 2^62) (same : x = UInt64.ofNat (retryCount b)) :
      (Vput.encode x h).length = if retryCount b < 64 then 1 else 2 := by
    subst x
    exact tokenSize lim
  exact helper _ _ eq

theorem Geometry.sizedFit (g : Geometry p b) :
    b.start+(15+b.destinationSize)+(VarField.retry.encoded b).length ≤ 1184 := by
  have := g.start
  have := g.cid
  have := VarField.retry.small b
  omega

theorem Geometry.tokenRoom (g : Geometry p b) (ok : retryCount b ≤ retryBudget b) :
    Room b (tokenMove b) := by
  apply g.retryRoom
  change b.start+sizedPos b+retryCount b ≤ 1184
  rw [sizedPos,retryWidth ok]
  have := g.cid
  have := g.start
  unfold retryBudget at ok
  split <;> omega

end Quic.PacketBuild.Registered
