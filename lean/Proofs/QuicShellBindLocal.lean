import Proofs.QuicShellBindPeer

namespace Quic.ShellUDP.Bind
open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_in inside_offset)
open Quic.Put24.Contract (Profile)
open Quic.ShellSockaddr (Family nativeLength)
open Quic.ShellAddress (expectedByte ipOffset ipSize)
open Quic.ShellBind (Input Replies localByte)

set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

variable {a : Profile} {p : Key} {idx : Option Nat}

theorem decodeRange (g : Geometry .bind a p) (f : Family) (idx : Option Nat) :
    p.localCode .bind a (resume a p (.decode f idx)) := by
  have fit : (transfer a (.decode f idx)).resume + 1 ≤ (p.body .bind a).size := by
    cases idx <;> cases a <;> simp only [transfer,ordinal,Key.body] <;> decide
  have found := offset_in g.code (inside_offset g.code fit (by decide)) (show 0 < 1 by decide)
  exact .inl (by simpa [plus,Key.body,resume] using found)

theorem shortSource (f : Family) : nativeLength f ≤ 32 := by cases f <;> decide

theorem outputSub (g : Geometry .bind a p) (fit : fitsSlot idx) {i n : Nat}
    (room : i+n ≤ 32) (pos : 0 < n) :
    inside (destination p idx) (plus (decodeBuffers a p idx).output i) n := by
  have out := (destRoom g fit).1
  have valid := destValid g idx
  have scope : (Region.mk (decodeBuffers a p idx).output 32).Valid := Nat.le_trans out.2 valid
  have hit := inside_offset scope room pos
  change (decodeBuffers a p idx).output.toNat ≤ (plus (decodeBuffers a p idx).output i).toNat ∧
      (plus (decodeBuffers a p idx).output i).toNat+n ≤ (decodeBuffers a p idx).output.toNat+32 at hit
  exact ⟨Nat.le_trans out.1 hit.1,Nat.le_trans hit.2 out.2⟩

theorem localAddress {w : Input} {env : Replies} {read : Address → BitVec 8}
    (source : ∀ j, 2 ≤ j → j < nativeLength w.address.family →
      read (plus (addr a p) j) = env.source j) (idx : Option Nat) (i : Nat) :
    expectedByte w.address.family (decodeBuffers a p idx) read i = localByte w env i := by
  have lo : 4 ≤ nativeLength w.address.family := by cases w.address.family <;> decide
  have sz : ipOffset w.address.family + ipSize w.address.family ≤ nativeLength w.address.family := by
    cases w.address.family <;> decide
  have ge : 2 ≤ ipOffset w.address.family := by cases w.address.family <;> decide
  have h2 := source 2 (by decide) (by omega)
  have h3 := source 3 (by decide) (by omega)
  unfold localByte expectedByte
  simp only [decodeBuffers,BitVec.zero_add]
  split
  · rfl
  split
  · simp [plus] at h2 h3
    simp [h2,h3]
  split
  · have small := shortSource w.address.family
    have val := source (ipOffset w.address.family + (i-16)) (by omega) (by omega)
    unfold plus at val
    rw [val];congr 1;simp;omega
  · rfl

end Quic.ShellUDP.Bind
