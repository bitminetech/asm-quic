import Proofs.QuicExpandLabelARM64Context
import Proofs.QuicExpandLabelARM64Child

namespace Quic.ExpandLabel.ARM64
open Quic.HkdfExtract
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src dst : Address} {l : Memory}

variable {pc : Nat} {start : State}

theorem Payload.keep (h : Payload s m) (e : Entry os base s) (d : Changed s i n m l)
    (lo : 888 ≤ i) (hi : i < 1408) (apart : i+n ≤ 912 ∨ 992 ≤ i) :
    Payload s l := by
  have len : total s ≤ 74 := by
    have := e.labels
    have := e.contexts
    unfold total;omega
  have same : Same s m l 912 (total s) := d.same e hi (by decide) (by omega)
  refine ⟨h.secret.keep e (d.same e hi (by decide) (by omega)),?_⟩
  exact (same.bytes e (by decide) (Nat.le_refl _) (by omega)).trans h.info

theorem Payload.staged (h : Payload s m) (e : Entry os base s)
    (capacity : m.read64 (spot s 888) = 104) (off : m.read64 (spot s 896) = 24)
    (len : m.read64 (spot s 904) = BitVec.ofNat 64 (total s))
    (out : m.read64 (spot s 992) = reg s 5)
    (tmp : m.read64 (spot s 1000) = 208) (cap : m.read64 (spot s 1208) = 88) :
    Staged (bottom s) 832 m (parameters s) := by
  have hdr := h.secret.header
  refine ⟨e.buffers.valid,?_,?_,?_,tmp,cap⟩
  · apply pack (xs:=collect s.mem.read8 (reg s 0) 32) hdr.size hdr.off
    · rw [collect_size];exact hdr.len
    · rw [collect_size,show atByte (spot s 832) 24 = spot s 856 from plus (bottom s) 832 24]
      exact h.secret.data
  · apply pack (xs:=encode (parameters s)) capacity
    · rw [show spot s 888 + 8 = spot s 896 from plus (bottom s) 888 8];exact off
    · rw [show spot s 888 + 16 = spot s 904 from plus (bottom s) 888 16,size];exact len
    · rw [show atByte (spot s 888) 24 = spot s 912 from plus (bottom s) 888 24,size];exact h.info
  · change m.read64 (spot s 992) = BitVec.ofNat 64 (reg s 5).toNat
    rw [BitVec.ofNat_toNat,out,BitVec.setWidth_eq]

theorem infoCapacity (s : State) : reg (op94 (op93 (op92 (op91 s)))) 17 = 104#64 := by
  simp [op94,op93,op92,op91,reg,Quic.HeapFree.ARM64.reg,State.readReg64,RegFile.read,RegFile.write]

end Quic.ExpandLabel.ARM64
