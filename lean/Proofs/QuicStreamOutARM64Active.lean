import Proofs.QuicStreamOutGuard
import Proofs.QuicStreamOutARM64GuardSites

namespace Quic.StreamOut.ARM64
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s t : Arm64.State}
variable {i j n : Nat}

structure Active (a : Invocation os) (t : Arm64.State) (i n : Nat) : Prop where
  frame : Framed a t
  pc : t.pc = a.b.entry + BitVec.ofNat 64 i
  sp : t.sp = a.b.fp os.profile
  arena : reg t 27 = a.b.arena
  packet : reg t 23 = a.b.packet
  stream : reg t 20 = a.b.stream
  connection : reg t 19 = a.b.connection
  cursor : reg t 21 = a.b.atByte n
  limit : reg t 22 = a.b.limit
  slot : reg t 25 = a.b.q.slot.toBitVec.setWidth 64
  report : reg t 28 = a.b.report
  space : reg t 26 = a.b.request+16
  live : t.status = .Running
  vectors : t.vregs = a.initial.vregs
  platform : reg t 18 = reg a.initial 18

theorem Primed.active (h : Primed a s) : Active a s 112 0 := by
  refine ⟨h.frame,h.pc,h.sp,h.arena,h.packet,h.stream,h.connection,?_,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩
  simpa [Buffers.atByte] using h.cursor

def guardEntry : Control → Nat
  | .reset => 112
  | .stop => 376
  | .credit => 592

def guardExit (c : Control) : Action → Nat
  | .skip => match c with
    | .reset => 376
    | .stop => 592
    | .credit => 816
  | .clear => 804
  | .gate => match c with
    | .reset => 136
    | .stop => 400
    | .credit => 624

def guardWord (b : Buffers) (s : Arm64.State) :=
  s.mem.read64 (b.stream+48)

theorem Primed.flags (e : Loaded l a) (h : Primed a s) :
    guardWord a.b s = a.b.flags.toBitVec := by
  have fit : (a.b.stream+48).toNat+8 ≤ 2^64 :=
    Quic.StreamFree.Registered.subvalid e.geometry.state e.geometry.flagRange.1
  unfold guardWord
  rw [Quic.TPWrite.ARM64.read_word _ _ fit]
  exact h.bank.flags e.geometry e.fields (Quic.TPWrite.ARM64.read_word _ _ fit)

open Arm64
theorem unsignedCarry (a b : Address) :
    ConditionHolds .CS (AddWithCarry64 a (~~~b) true).2 = decide (b.toNat ≤ a.toNat) := by
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have ha := a.isLt
  have hb := b.isLt
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem unsignedBelow (x y : Address) :
    ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat < y.toNat) := by
  change (!ConditionHolds .CS (AddWithCarry64 x (~~~y) true).2) = _
  rw [unsignedCarry]
  by_cases lt : x.toNat < y.toNat
  · simp [lt,show ¬ y.toNat ≤ x.toNat by omega]
  · simp [lt,show y.toNat ≤ x.toNat by omega]

end Quic.StreamOut.ARM64
