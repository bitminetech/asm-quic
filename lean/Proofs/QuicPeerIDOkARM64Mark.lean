import Proofs.QuicPeerIDOkARM64Back
namespace Quic.PeerIDOk.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base delta a p : Address} {s t u : State}


open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)
open Quic.MessageHash.ARM64 (writable)
variable {i j k n : Nat} {m l : Memory} {q : Bool} {v : State} {x : Address}

def marked (s : State) (m : Memory) :=
  (m.write8 (loc s 158) 18).write8 (loc s 159) 32

structure Marked (s : State) (m : Memory) : Prop where
  stable : Stable s m
  headers : m.read64 (buf s) = 152 ∧ m.read64 (buf s+8) = 24 ∧
    m.read64 (buf s+16) = BitVec.ofNat 64 (size s)
  data : collect m.read8 (buf s+24) (size s) = collect s.mem.read8 (host s) (size s)
  tag : m.read8 (loc s 158) = 18 ∧ m.read8 (loc s 159) = 32

theorem markedOk (e : Entry base delta s) (h : Long base s t) :
    Marked s (marked s t.mem) := by
  have bound := e.hostBound
  have same (j : Nat) (hj : j < 158) :
      (marked s t.mem).cells (loc s j) = t.mem.cells (loc s j) := by
    have l := locSep e (i:=j) (j:=158) (by omega) (by decide) (by omega)
    have r := locSep e (i:=j) (j:=159) (by omega) (by decide) (by omega)
    simp [marked,Memory.write8,l,r]
  have words (j : Nat) (hj : j+8 ≤ 24) :
      (marked s t.mem).read64 (loc s j) = t.mem.read64 (loc s j) := by
    apply read64_agrees
    intro k hk
    rw [locAdd]
    exact same _ (by omega)
  have hdr := h.header
  rw [Header,if_neg (by decide)] at hdr
  constructor
  · exact (h.stable.byte e (by decide) _).byte e (by decide) _
  · rw [← loc0 s,show loc s 0+8 = loc s 8 from locAdd s 0 8,
      show loc s 0+16 = loc s 16 from locAdd s 0 16,words 0 (by decide),words 8 (by decide),words 16 (by decide)]
    exact hdr
  · rw [← loc0 s,show loc s 0+24 = loc s 24 from locAdd s 0 24]
    refine Eq.trans ?_ h.bytes
    apply collect_same
    intro k hk
    rw [show offset (loc s 24) k = loc s (24+k) from locAdd s 24 k]
    simp only [Memory.read8,same _ (by omega : 24+k < 158)]
  · unfold marked
    rw [otherByte e (by decide) (by decide) (by decide),selfByte,selfByte]
    exact ⟨rfl,rfl⟩

end Quic.PeerIDOk.ARM64
