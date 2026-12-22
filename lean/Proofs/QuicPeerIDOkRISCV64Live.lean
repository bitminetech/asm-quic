import Proofs.QuicPeerIDOkRISCV64Choose
import Proofs.QuicPeerIDOkRISCV64ChildSites


noncomputable section
namespace Quic.PeerIDOk.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.PeerIDOk.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y : Address}

def cursor (s : RAMMachine) (i : Nat) := offset (stack s) i
def rd (p : Placement) (s : RAMMachine) (a : Address) := mappedBytes (view p s) a 8
def mask (s : RAMMachine) (off : Nat) := (cursor s off ||| host s) &&& 7#64

theorem plus (a : Address) (i j : Nat) : offset (offset a i) j = offset a (i+j) :=
  addOffset _ _ _

theorem hostAt (s : RAMMachine) (i : Nat) :
    offset (host s) i = offset (tls s) (320 + i) := plus _ 320 i

theorem subtract {a b : Nat} (fit : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a-b) := by
  have eq := congrArg (BitVec.ofNat 64) (Nat.sub_add_cancel fit)
  rw [BitVec.ofNat_add] at eq
  rw [← eq,BitVec.add_sub_cancel]

structure Keep (p : Placement) (s z t : RAMMachine) (off k : Nat) : Prop where
  slots : Slots p s t
  lower : 136 ≤ off
  prefixKept : ∀ i < off, (view p t).byteAt (cursor s i) = (view p z).byteAt (cursor s i)
  filled : ∀ j < k, (view p t).byteAt (cursor s (off+j)) = (view p t).byteAt (offset (host s) j)

theorem Keep.same (h : Keep p s z t off k) (mem : u.mem = t.mem) : Keep p s z u off k := by
  have eq : view p u = view p t := by unfold view;rw [mem]
  constructor
  · unfold Slots; rw [eq];exact h.slots
  · exact h.lower
  · rw [eq];exact h.prefixKept
  · rw [eq];exact h.filled

structure Live (p : Placement) (base : Address) (s z t : RAMMachine) (pc off m k : Nat) : Prop where
  pos : At p base s t pc
  sp : HasWord t 2 (stack s)
  bp : HasWord t 18 (tls s)
  rem : HasWord t 19 (BitVec.ofNat 64 (size p s))
  init : Native.Initialized t
  keep : Keep p s z t off k

theorem Live.setReg (h : Live p base s z t pc off m k) (pos : At p base s (set t next j v) pc2)
    (a : xreg 2 ≠ xreg j) (b : xreg 18 ≠ xreg j) (c : xreg 19 ≠ xreg j) :
    Live p base s z (set t next j v) pc2 off m k := by
  refine ⟨pos,h.sp.keep a,h.bp.keep b,h.rem.keep c,?_,h.keep.same rfl⟩
  repeat apply Native.initialized_put
  exact h.init

theorem Live.jump (h : Live p base s z t pc off m k) (pos : At p base s (jumped t x y) pc2) :
    Live p base s z (jumped t x y) pc2 off m k := by
  refine ⟨pos,h.sp.jump,h.bp.jump,h.rem.jump,?_,h.keep.same rfl⟩
  repeat apply Native.initialized_put
  exact h.init

theorem Live.skip (h : Live p base s z t pc off m k) (pos : At p base s (skipped t x) pc2) :
    Live p base s z (skipped t x) pc2 off m k := by
  refine ⟨pos,h.sp.skip,h.bp.skip,h.rem.skip,?_,h.keep.same rfl⟩
  repeat apply Native.initialized_put
  exact h.init

theorem Live.other (h : Live p base s z t pc off m k) (pos : At p base s (set t next j v) pc2)
    (small : 5 ≤ j) (lt : j ≤ 17) :
    Live p base s z (set t next j v) pc2 off m k := by
  have all : ∀ r : Fin 18, 5 ≤ r.val → xreg 2 ≠ xreg r.val ∧ xreg 18 ≠ xreg r.val ∧
      xreg 19 ≠ xreg r.val := by decide +kernel
  have ok := all ⟨j,by omega⟩ small
  exact h.setReg pos ok.1 ok.2.1 ok.2.2

theorem reg12 (h : HasWord t 12 v) : reg t .x12 = v := by
  change t.regs.get? .x12 = some v at h
  simp [reg,h]

structure Moving (p : Placement) (base : Address) (s z t : RAMMachine) (root pc off m len k : Nat) : Prop where
  live : Live p base s z t pc off m k
  dest : HasWord t 10 (cursor s (off+k))
  src : HasWord t 11 (offset (host s) k)
  num : HasWord t 12 (BitVec.ofNat 64 (len-k))
  ret : root = copyOff → HasWord t 1 (offset base m)

end Quic.PeerIDOk.RISCV64
