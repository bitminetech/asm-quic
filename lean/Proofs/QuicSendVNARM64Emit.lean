import Proofs.QuicSendVNARM64Back
import Proofs.QuicSendVNFill
namespace Quic.SendVN.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}


def nonce (s : State) := nonceByte s.mem.read8 s.mem.read64 (pointers s)
abbrev Payload (s : State) (m : Memory) := Filled (data s) (pointers s) s.mem.read8 m.read8

theorem Ready.emit (h : Ready s m (changed s)) (e : Entry os base s) {out : Memory}
    {xs ys : List UInt8} (part : Payload s m i xs)
    (hi : i+j ≤ packetSize (data s).d (data s).s)
    (access : Retained s.mem out)
    (same : ∀ a, (∀ n < j, a ≠ offset (data s).slot (64+i) + BitVec.ofNat 64 n) →
      out.cells a = m.cells a)
    (bytes : collect out.read8 (offset (data s).slot (64+i)) j = ys) :
    Ready s out (changed s) ∧ Payload s out (i+j) (xs ++ ys) := by
  have len : 64 + packetSize (data s).d (data s).s ≤ (data s).size := h.slot.length
  have frame : Changed (stackFree s) (offset (data s).slot (64+i)) j m.read8 out.read8 := by
    intro a _ ha
    suffices out.cells a = m.cells a by simp only [Memory.read8,this]
    apply same
    intro n hn eq
    have eq' := congrArg BitVec.toNat eq
    change a.toNat = (offset (offset (data s).slot (64+i)) n).toNat at eq'
    rw [plus,h.slot.atNat (by omega)] at eq'
    unfold Outside at ha
    rw [h.slot.atNat (by omega)] at ha
    omega
  refine ⟨⟨?_,h.slot,h.reserved.update h.slot (by omega) (by unfold Layout.bodyEnd;omega) frame⟩,
    part.append h.slot hi frame bytes⟩
  refine ⟨access,?_⟩
  intro a ha
  refine (same a ?_).trans (h.stable.frame _ ha)
  intro n hn
  rw [show offset (data s).slot (64+i) + BitVec.ofNat 64 n =
    offset (data s).slot (64+i+n) from plus _ _ _]
  exact h.slot.apart (by omega) (h.outside e ha)

theorem Ready.emitByte (h : Ready s m (changed s)) (e : Entry os base s)
    {xs : List UInt8} (part : Payload s m i xs)
    (hi : i+1 ≤ packetSize (data s).d (data s).s) (v : BitVec 8) :
    let out := m.write8 (offset (data s).slot (64+i)) v
    Ready s out (changed s) ∧ Payload s out (i+1) (xs ++ [UInt8.ofBitVec v]) := by
  apply h.emit e part hi (store8 h.stable.keep)
  · intro a ha
    have ne : a ≠ offset (data s).slot (64+i) := by simpa using ha 0 (by decide)
    simp [Memory.write8,ne]
  · rw [first _ _ 0]
    simp [Memory.read8,Memory.write8,collect]

theorem four (m : Memory) (a : Address) (b : BitVec 8) :
    collect (m.write32 a ((b.setWidth 32) <<< 24)).read8 a 4 =
    [0,0,0,UInt8.ofBitVec b] := by
  have diff (i j : Nat) (hi : i < j) (hj : j < 4) : offset a i ≠ offset a j := by
    intro h
    unfold offset at h
    have eq : BitVec.ofNat 64 i = BitVec.ofNat 64 j := by bv_omega
    have := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i < 2^64 by omega),
      Nat.mod_eq_of_lt (show j < 2^64 by omega)] at this
    omega
  have d01 : a ≠ a+1 := by simpa [offset] using diff 0 1 (by decide) (by decide)
  have d02 : a ≠ a+2 := by simpa [offset] using diff 0 2 (by decide) (by decide)
  have d03 : a ≠ a+3 := by simpa [offset] using diff 0 3 (by decide) (by decide)
  simp [collect,List.range_succ,offset,Memory.read8,Memory.write32,Memory.write8,d01,d02,d03]
  all_goals first | bv_decide | apply UInt8.eq_of_toBitVec_eq; simp; bv_decide

theorem Ready.emitFour (h : Ready s m (changed s)) (e : Entry os base s)
    {xs : List UInt8} (part : Payload s m i xs)
    (hi : i+4 ≤ packetSize (data s).d (data s).s) (b : BitVec 8) :
    let out := m.write32 (offset (data s).slot (64+i)) ((b.setWidth 32) <<< 24)
    Ready s out (changed s) ∧ Payload s out (i+4) (xs ++ [0,0,0,UInt8.ofBitVec b]) := by
  apply h.emit e part hi (Quic.TPWrite.ARM64.Access.store32 h.stable.keep) _ (four _ _ _)
  intro a ha
  have h0 : a ≠ offset (data s).slot (64+i) := by simpa using ha 0 (by decide)
  have h1 := ha 1 (by decide)
  have h2 := ha 2 (by decide)
  have h3 := ha 3 (by decide)
  simp [Memory.write32,Memory.write8,h0,h1,h2,h3]

end Quic.SendVN.ARM64
