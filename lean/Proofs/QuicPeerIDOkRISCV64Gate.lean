import Proofs.QuicPeerIDOkRISCV64Header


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

theorem Fixed.live (h : Fixed p base s t pc) (lo : 136 ≤ off) (m : Nat) :
    Live p base s t t pc off m 0 :=
  ⟨h.pos,h.sp,h.bp,h.len,h.init,h.slots,lo,fun _ _ => rfl,by intro i hi;omega⟩

theorem Live.arg (h : Live p base s z t pc off m 0) (e : Entry p base s perm)
    (pos : At p base s (store p t next (slot s i) 8 v) pc2)
    (small : off ≤ 320) (lo : 40 ≤ i) (hi : i < 46) :
    Live p base s z (store p t next (slot s i) 8 v) pc2 off m 0 := by
  refine ⟨pos,h.sp.stored,h.bp.stored,h.rem.stored,initializedStore h.init,
    Slots.save e h.keep.slots (by omega) hi,h.keep.lower,?_,by intro j hj;omega⟩
  intro j hj
  refine Eq.trans ?_ (h.keep.prefixKept j hj)
  apply outside e (slotGrant s hi)
  intro l hl
  rw [slot,plus]
  exact offset_ne (by omega) (by omega) (by omega)

structure Gate (p : Placement) (base : Address) (s z t : RAMMachine) (pc off m : Nat) : Prop where
  live : Live p base s z t pc off m 0
  dest : HasWord t 10 (cursor s off)
  src : HasWord t 11 (host s)
  amount : rd p t (slot s 40) = BitVec.ofNat 64 (size p s)

def setupLog (base : Address) (s : RAMMachine) (pc : Nat) :=
  [quiet base pc,quiet base (pc+2),quiet base (pc+6),touch base (pc+8) true (cursor s 320) 8,
   quiet base (pc+10),touch base (pc+12) true (cursor s 328) 8,quiet base (pc+14),
   quiet base (pc+18),quiet base (pc+20)]

end Quic.PeerIDOk.RISCV64
