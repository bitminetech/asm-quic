import Proofs.QuicPeerIDOkRISCV64Extra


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

theorem Fixed.other (h : Fixed p base s t pc) (pos : At p base s (set t next j v) pc2)
    (small : 5 ≤ j) (lt : j ≤ 17) : Fixed p base s (set t next j v) pc2 := by
  have all : ∀ r : Fin 18, 5 ≤ r.val → xreg 2 ≠ xreg r.val ∧ xreg 18 ≠ xreg r.val ∧
      xreg 19 ≠ xreg r.val := by decide +kernel
  have ok := all ⟨j,by omega⟩ small
  exact h.temp pos ok.1 ok.2.1 ok.2.2

theorem Fixed.jump (h : Fixed p base s t pc) (pos : At p base s (jumped t x y) pc2) :
    Fixed p base s (jumped t x y) pc2 := by
  refine ⟨pos,h.sp.jump,h.bp.jump,h.len.jump,?_,h.slots⟩
  repeat apply Native.initialized_put
  exact h.init

theorem Fixed.skip (h : Fixed p base s t pc) (pos : At p base s (skipped t x) pc2) :
    Fixed p base s (skipped t x) pc2 := by
  refine ⟨pos,h.sp.skip,h.bp.skip,h.len.skip,?_,h.slots⟩
  repeat apply Native.initialized_put
  exact h.init

structure Reading (p : Placement) (base : Address) (s z t : RAMMachine) (pc : Nat) : Prop where
  fixed : Fixed p base s t pc
  mem : view p t = view p z
  ret : HasWord t 1 (offset base 270)

theorem Reading.other (h : Reading p base s z t pc) (pos : At p base s (set t next j v) pc2)
    (small : 5 ≤ j) (lt : j ≤ 17) : Reading p base s z (set t next j v) pc2 := by
  have all : ∀ r : Fin 18, 5 ≤ r.val → xreg 1 ≠ xreg r.val := by decide +kernel
  exact ⟨h.fixed.other pos small lt,h.mem,h.ret.keep (all ⟨j,by omega⟩ small)⟩

theorem Reading.jump (h : Reading p base s z t pc) (pos : At p base s (jumped t x y) pc2) :
    Reading p base s z (jumped t x y) pc2 :=
  ⟨h.fixed.jump pos,h.mem,h.ret.jump⟩

theorem Reading.skip (h : Reading p base s z t pc) (pos : At p base s (skipped t x) pc2) :
    Reading p base s z (skipped t x) pc2 :=
  ⟨h.fixed.skip pos,h.mem,h.ret.skip⟩

def idPtr (s : RAMMachine) := cursor s 270
def same (p : Placement) (s z : RAMMachine) (k : Nat) :=
  Quic.Equal.matched (view p z).byteAt (idPtr s) (expected s) k

theorem sameSucc (p : Placement) (s z : RAMMachine) (k : Nat) :
    same p s z (k+1) ↔ same p s z k ∧
      (view p z).byteAt (offset (idPtr s) k) = (view p z).byteAt (offset (expected s) k) := by
  constructor
  · exact fun h => ⟨fun i hi => h i (by omega),h k (by omega)⟩
  · rintro ⟨h,last⟩ i hi
    by_cases eq : i = k
    · subst i;exact last
    exact h i (by omega)

structure Scanning (p : Placement) (base : Address) (s z t : RAMMachine) (pc k len : Nat) : Prop where
  read : Reading p base s z t pc
  left : HasWord t 10 (offset (idPtr s) k)
  right : HasWord t 11 (offset (expected s) k)
  remain : HasWord t 12 (BitVec.ofNat 64 (len-k))
  out : HasWord t 13 (slot s 44)
  acc : ∃ v, HasWord t 14 v ∧ (v = 0 ↔ same p s z k)

theorem Scanning.skip (h : Scanning p base s z t pc k len) (pos : At p base s (skipped t x) pc2) :
    Scanning p base s z (skipped t x) pc2 k len := by
  obtain ⟨v,hv,equiv⟩ := h.acc
  exact ⟨h.read.skip pos,h.left.skip,h.right.skip,h.remain.skip,h.out.skip,v,hv.skip,equiv⟩

theorem Scanning.jump (h : Scanning p base s z t pc k len) (pos : At p base s (jumped t x y) pc2) :
    Scanning p base s z (jumped t x y) pc2 k len := by
  obtain ⟨v,hv,equiv⟩ := h.acc
  exact ⟨h.read.jump pos,h.left.jump,h.right.jump,h.remain.jump,h.out.jump,v,hv.jump,equiv⟩

theorem nonzeroStep (x : Address) (a b : BitVec 8) :
    (x ||| (a.zeroExtend 64 ^^^ b.zeroExtend 64)) = 0 ↔ x = 0 ∧ a = b := by
  change (x ||| (a.zeroExtend 64 ^^^ b.zeroExtend 64)) = 0#64 ↔ x = 0#64 ∧ a = b
  rw [BitVec.or_eq_zero_iff,BitVec.xor_eq_zero_iff]
  exact and_congr_right fun _ => ⟨fun eq => by simpa using congrArg (BitVec.setWidth 8) eq,
    fun eq => by rw [eq]⟩

end Quic.PeerIDOk.RISCV64
