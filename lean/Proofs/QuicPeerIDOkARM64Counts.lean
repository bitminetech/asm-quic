import Proofs.QuicPeerIDOkARM64Resume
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

def idCount (s : State) := idSize (size s)

def computed (s : State) := result s.mem.read8 (tls s) (size s) (extent s)

theorem idBound (s : State) : idCount s ≤ 44 := by
  unfold idCount idSize
  split <;> omega

theorem agrees.store (h : agrees s m) (e : Entry base delta s) (lo : 320 ≤ j) (hi : j+8 ≤ 352) (v : Address) :
    agrees s (m.write64 (loc s j) v) := by
  refine Eq.trans ?_ h
  apply collect_same
  intro k hk
  have bound : idSize (size s) ≤ 44 := idBound s
  rw [show offset (idPtr s) k = loc s (158+k) from locAdd s 158 k]
  simp only [Memory.read8]
  rw [write64_outside]
  · intro y hy
    rw [locAdd]
    exact locSep e (by omega) (by omega) (by omega)

theorem agrees.resultEq (h : agrees s m) (e : Entry base delta s) (f : Stable s m) :
    (Quic.BytesIs.reference m.read8 (idPtr s) (expected s) (idCount s) (extent s)).2 = computed s := by
  refine checked_result _ _ _ _ _ _ h ?_
  apply collect_same
  intro i hi
  have := e.idBound
  rw [show offset (tls s+656) i = offset (tls s) (656 + i) from plus _ 656 i]
  simp only [Memory.read8,f.tlsCell e _ (by omega : 656 + i < 704)]

def argMem (s : State) (m : Memory) :=
  (m.write64 (loc s 320) (BitVec.ofNat 64 (idCount s))).write64 (loc s 328) (BitVec.ofNat 64 (extent s))

structure Counts (s : State) (m : Memory) : Prop where
  stable : Stable s m
  first : m.read64 (loc s 320) = BitVec.ofNat 64 (idCount s)
  second : m.read64 (loc s 328) = BitVec.ofNat 64 (extent s)
  key : agrees s m

theorem counts (e : Entry base delta s) (h : Prepared base s t) : Counts s (argMem s t.mem) := by
  unfold argMem
  refine ⟨(h.stable.word e (by unfold Writable;decide) _).word e (by unfold Writable;decide) _,?_,word_roundtrip _ _ _,
    (h.bytes.store e (by decide) (by decide) _).store e (by decide) (by decide) _⟩
  rw [otherWord e (by decide) (by decide) (by decide),word_roundtrip]

structure Args (base : Address) (s t : State) : Prop where
  pc : t.pc = comparePC base
  live : t.status = .Running
  sp : t.sp = buf s
  left : t.readReg64 .x0 = idPtr s
  count : t.readReg64 .x1 = loc s 320
  right : t.readReg64 .x2 = expected s
  extent : t.readReg64 .x3 = loc s 328
  out : t.readReg64 .x4 = loc s 336
  ret : t.readReg64 .lr = base+360
  values : Counts s t.mem

end Quic.PeerIDOk.ARM64
