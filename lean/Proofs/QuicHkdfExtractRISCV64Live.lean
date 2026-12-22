import Proofs.QuicHkdfExtractRISCV64Hold
import Proofs.QuicSendVNSize
noncomputable section
namespace Quic.HkdfExtract.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.HkdfExtract.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}

def cursor (l : Address) (off : Nat) := offset l off
def mask (l : Address) (src : Address) (off : Nat) := (cursor l off ||| src) &&& 7#64

theorem subtract {a b : Nat} (fit : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a-b) := by
  have eq := congrArg (BitVec.ofNat 64) (Nat.sub_add_cancel fit)
  rw [BitVec.ofNat_add] at eq
  rw [← eq,BitVec.add_sub_cancel]

theorem offsetPlus (a : Address) (i j : Nat) : offset (offset a i) j = offset a (i+j) :=
  addOffset a i j

theorem stackWrite (fit : i+n ≤ 400) (width : n = 1 ∨ n = 8)
    (al : (offset (stack s) i).toNat % n = 0) : writeAt p s (offset (stack s) i) n :=
  ⟨width,i,fit,rfl,al⟩

structure ReadSpan (p : Placement) (s : RAMMachine) (src : Address) (off len : Nat) : Prop where
  start : 104 ≤ off
  length : off+len ≤ 224
  count : len ≤ 32
  permit : ∀ a n, rangeAt src len a n → readAt p s a n
  source : ∀ i < len, ¬ within (stack s) 400 (offset src i)

structure Keep (p : Placement) (src : Address) (s z t : RAMMachine) (off k : Nat) : Prop where
  held : Held p s t
  last : rd p t (slot s 49) = rd p z (slot s 49)
  changed : Delta (stack s) off 32 (view p z).byteAt (view p t).byteAt
  filled : ∀ j < k, (view p t).byteAt (cursor (stack s) (off+j)) = (view p s).byteAt (offset src j)

structure Live (p : Placement) (base src : Address) (s z t : RAMMachine) (pc off m k : Nat) : Prop where
  pos : At p base s t pc
  keep : Keep p src s z t off k

theorem Live.jump (h : Live p base src s z t pc off m k) (pos : At p base s (jumped t x y) pc2) :
    Live p base src s z (jumped t x y) pc2 off m k :=
  ⟨pos,h.keep.held.jump,h.keep.last,h.keep.changed,h.keep.filled⟩

theorem Live.skip (h : Live p base src s z t pc off m k) (pos : At p base s (skipped t x) pc2) :
    Live p base src s z (skipped t x) pc2 off m k :=
  ⟨pos,h.keep.held.skip,h.keep.last,h.keep.changed,h.keep.filled⟩

theorem Live.other (h : Live p base src s z t pc off m k) (pos : At p base s (set t next j v) pc2)
    (small : 10 ≤ j) (lt : j ≤ 17) :
    Live p base src s z (set t next j v) pc2 off m k := by
  have all : ∀ r : Fin 18, 10 ≤ r.val → tempReg r.val := by decide +kernel
  exact ⟨pos,h.keep.held.set (all ⟨j,by omega⟩ small),h.keep.last,h.keep.changed,h.keep.filled⟩

structure Moving (p : Placement) (base src : Address) (s z t : RAMMachine) (root pc off m len k : Nat) : Prop where
  live : Live p base src s z t pc off m k
  dest : HasWord t 10 (cursor (stack s) (off+k))
  src : HasWord t 11 (offset src k)
  num : HasWord t 12 (BitVec.ofNat 64 (len-k))
  ret : root = copyOff → HasWord t 1 (offset base m)

end Quic.HkdfExtract.RISCV64
