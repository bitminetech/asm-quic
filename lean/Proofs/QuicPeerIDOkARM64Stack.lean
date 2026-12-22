import Proofs.QuicPeerIDOkARM64Choose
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

def loc (s : State) (i : Nat) := offset (buf s) i

theorem locNat (e : Entry base delta s) (hi : i < 352) :
    (loc s i).toNat = s.sp.toNat-352+i := by
  have lo := e.room
  have eq := bufNat e
  rw [loc,offsetNat _ _ (by omega),eq]

theorem locAdd (s : State) (i j : Nat) :
    loc s i + BitVec.ofNat 64 j = loc s (i+j) := plus _ _ _

theorem locEq (s : State) (i : Nat) : loc s i = offset (s.sp-768) (416+i) := by
  simp only [loc,buf,offset,BitVec.ofNat_add,← BitVec.add_assoc]
  rw [show s.sp-768+BitVec.ofNat 64 416 = s.sp-352 by bv_omega]

def Writable (i k : Nat) := i+k ≤ 208 ∨ (304 ≤ i ∧ i+k ≤ 352)

theorem locBusy (e : Entry base delta s) (hi : Writable i k) (hj : j < k) :
    ¬ protectedAt s (loc s (i+j)) := by
  have lo := e.room
  unfold Writable at hi
  unfold protectedAt free
  rw [locNat e (by omega)]
  omega

theorem Stable.grant (h : Stable s m) (e : Entry base delta s) (hi : i+k ≤ 352) :
    m.canWrite (loc s i) k = true := by
  rw [writable h.keep,locEq]
  exact e.stackWrite _ _ (by omega)

theorem Stable.read (h : Stable s m) (e : Entry base delta s) (hi : i+k ≤ 352) :
    m.canRead (loc s i) k = true := by
  rw [locEq]
  exact h.keep.readable _ _ (e.stackRead _ _ (by omega))

theorem Stable.word (h : Stable s m) (e : Entry base delta s) (hi : Writable i 8) (x : Address) :
    Stable s (m.write64 (loc s i) x) := by
  refine ⟨store64 h.keep,?_⟩
  intro p sep
  refine Eq.trans (write64_outside m _ _ x ?_) (h.frame p sep)
  intro j hj eq
  rw [locAdd] at eq
  exact locBusy e hi hj (eq ▸ sep)

theorem Stable.byte (h : Stable s m) (e : Entry base delta s) (hi : i < 208) (x : BitVec 8) :
    Stable s (m.write8 (loc s i) x) := by
  refine ⟨store8 h.keep,?_⟩
  intro p sep
  have ne : p ≠ loc s i := by
    intro eq
    have bad := locBusy e (i:=i) (k:=1) (j:=0) (.inl hi) (by decide)
    exact bad (eq ▸ sep)
  simp [Memory.write8,ne,h.frame _ sep]

theorem locSep (e : Entry base delta s) (hi : i < 352) (hj : j < 352) (ne : i ≠ j) :
    loc s i ≠ loc s j := by
  intro eq
  have a := congrArg BitVec.toNat eq
  rw [locNat e hi,locNat e hj] at a
  omega

theorem otherWord (e : Entry base delta s) (hi : i+8 ≤ 352) (hj : j+8 ≤ 352)
    (ne : i+8 ≤ j ∨ j+8 ≤ i) (m : Memory) (v : Address) :
    (m.write64 (loc s j) v).read64 (loc s i) = m.read64 (loc s i) := by
  apply read64_agrees
  intro k hk
  apply write64_outside
  intro r hr
  rw [locAdd,locAdd]
  exact locSep e (by omega) (by omega) (by omega)

theorem selfByte (m : Memory) (a : Address) (v : BitVec 8) :
    (m.write8 a v).read8 a = v := by simp [Memory.read8,Memory.write8]

theorem otherByte (e : Entry base delta s) (hi : i < 352) (hj : j < 352)
    (ne : i ≠ j) (m : Memory) (v : BitVec 8) :
    (m.write8 (loc s j) v).read8 (loc s i) = m.read8 (loc s i) := by
  simp [Memory.read8,Memory.write8,locSep e hi hj ne]

end Quic.PeerIDOk.ARM64
