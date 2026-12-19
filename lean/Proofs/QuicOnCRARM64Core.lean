import Proofs.QuicOnCRRoute
import Proofs.QuicOnCRWalk
import Expected.QuicOnCRARM64ABI
import Proofs.QuicDerTimeARM64Compare
import Proofs.QuicOnCRARM64Step
namespace Quic.OnCR.ARM64

open Arm64
open Quic.Baseline Quic.OnCR.Registered
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}



open Quic.HeapAlloc.Registered (offset_nat inside_offset)
open Quic.StreamFree.Registered (submem)
open Quic.DerTime.ARM64 (different unsignedHi unsignedGE)

def original (a : Invocation os) := bytes a.initial.mem
def wire (a : Invocation os) := view (original a) a.b.packet
def ptr (b : Buffers) (i : Nat) := b.packet + BitVec.ofNat 64 i
def off : Point → Nat
  | .start => 8
  | .context => 16
  | .badContext _ => 32
  | .size _ _ => 36
  | .length _ _ _ => 56
  | .exactLen _ _ _ => 88
  | .trailing _ _ => 96
  | .ready _ _ _ => 100
  | .loop _ _ _ _ => 108
  | .test _ _ _ _ => 116
  | .field _ _ _ _ => 128
  | .skip _ _ _ _ _ _ => 184
  | .beginScan _ _ _ _ _ _ => 192
  | .scan _ _ _ _ _ _ _ => 196
  | .prior _ _ _ _ _ _ _ => 204
  | .past _ _ _ _ _ _ _ => 232
  | .place _ _ _ _ _ _ => 268
  | .typeOf _ _ _ _ _ _ => 276
  | .limit _ _ _ _ _ => 284
  | .mask _ _ _ _ _ => 292
  | .keep _ _ _ _ => 320
  | .sig _ _ _ _ => 324
  | .sigLen _ _ _ _ => 340
  | .sigCheck _ _ _ _ _ => 372
  | .miss _ _ _ _ => 388
  | .scheme _ _ _ _ => 392
  | .more _ _ _ _ => 420
  | .last _ _ _ => 432
  | .found _ _ _ => 436
  | .duplicate _ _ _ => 444
  | .next _ _ _ _ => 448
  | .complete _ => 456
  | .reject => 464
  | .publish _ => 468

def Values (a : Invocation os) (s : State) : Point → Prop
  | .start =>
    reg s 3 = BitVec.ofNat 64 a.b.stop ∧
    reg s 1 = BitVec.ofNat 64 a.b.first
  | .context =>
    reg s 3 = BitVec.ofNat 64 a.b.stop ∧
    reg s 1 = BitVec.ofNat 64 a.b.first
  | .badContext c =>
    reg s 7 = BitVec.ofNat 64 c ∧
    reg s 3 = BitVec.ofNat 64 a.b.stop ∧
    reg s 1 = BitVec.ofNat 64 a.b.first
  | .size c v =>
    reg s 7 = BitVec.ofNat 64 c ∧
    reg s 8 = BitVec.ofNat 64 v ∧
    reg s 3 = BitVec.ofNat 64 a.b.stop ∧
    reg s 1 = BitVec.ofNat 64 a.b.first
  | .length i base v =>
    reg s 1 = BitVec.ofNat 64 i ∧
    reg s 4 = BitVec.ofNat 64 base ∧
    reg s 8 = BitVec.ofNat 64 v ∧
    reg s 3 = BitVec.ofNat 64 a.b.stop
  | .exactLen base z v =>
    reg s 4 = BitVec.ofNat 64 base ∧
    reg s 6 = BitVec.ofNat 64 z ∧
    reg s 8 = BitVec.ofNat 64 v ∧
    reg s 3 = BitVec.ofNat 64 a.b.stop
  | .trailing base z =>
    reg s 4 = BitVec.ofNat 64 base ∧
    reg s 6 = BitVec.ofNat 64 z
  | .ready base z v =>
    reg s 4 = BitVec.ofNat 64 base ∧
    reg s 6 = BitVec.ofNat 64 z ∧
    reg s 8 = BitVec.ofNat 64 v
  | .loop i z base v =>
    reg s 1 = BitVec.ofNat 64 i ∧
    reg s 3 = BitVec.ofNat 64 z ∧
    reg s 4 = BitVec.ofNat 64 base ∧
    reg s 8 = BitVec.ofNat 64 v
  | .test i z base v =>
    reg s 1 = BitVec.ofNat 64 i ∧
    reg s 3 = BitVec.ofNat 64 z ∧
    reg s 4 = BitVec.ofNat 64 base ∧
    reg s 8 = BitVec.ofNat 64 v
  | .field i z base v =>
    reg s 1 = BitVec.ofNat 64 i ∧
    reg s 3 = BitVec.ofNat 64 z ∧
    reg s 4 = BitVec.ofNat 64 base ∧
    reg s 8 = BitVec.ofNat 64 v ∧
    reg s 6 = BitVec.ofNat 64 (i+4)
  | .skip i z base v k n =>
    reg s 1 = BitVec.ofNat 64 i ∧
    reg s 3 = BitVec.ofNat 64 z ∧
    reg s 4 = BitVec.ofNat 64 base ∧
    reg s 8 = BitVec.ofNat 64 v ∧
    reg s 5 = BitVec.ofNat 64 k ∧
    reg s 6 = BitVec.ofNat 64 n
  | .beginScan i z base v k n =>
    reg s 1 = BitVec.ofNat 64 i ∧
    reg s 3 = BitVec.ofNat 64 z ∧
    reg s 4 = BitVec.ofNat 64 base ∧
    reg s 8 = BitVec.ofNat 64 v ∧
    reg s 5 = BitVec.ofNat 64 k ∧
    reg s 6 = BitVec.ofNat 64 n
  | .scan i z base v k n p =>
    reg s 1 = BitVec.ofNat 64 i ∧
    reg s 3 = BitVec.ofNat 64 z ∧
    reg s 4 = BitVec.ofNat 64 base ∧
    reg s 8 = BitVec.ofNat 64 v ∧
    reg s 5 = BitVec.ofNat 64 k ∧
    reg s 6 = BitVec.ofNat 64 n ∧
    reg s 10 = BitVec.ofNat 64 p
  | .prior i z base v k n p =>
    reg s 1 = BitVec.ofNat 64 i ∧
    reg s 3 = BitVec.ofNat 64 z ∧
    reg s 4 = BitVec.ofNat 64 base ∧
    reg s 8 = BitVec.ofNat 64 v ∧
    reg s 5 = BitVec.ofNat 64 k ∧
    reg s 6 = BitVec.ofNat 64 n ∧
    reg s 10 = BitVec.ofNat 64 p
  | .past i z base v k n p =>
    reg s 1 = BitVec.ofNat 64 i ∧
    reg s 3 = BitVec.ofNat 64 z ∧
    reg s 4 = BitVec.ofNat 64 base ∧
    reg s 8 = BitVec.ofNat 64 v ∧
    reg s 5 = BitVec.ofNat 64 k ∧
    reg s 6 = BitVec.ofNat 64 n ∧
    reg s 10 = BitVec.ofNat 64 p
  | .place i z base v k n =>
    reg s 1 = BitVec.ofNat 64 i ∧
    reg s 3 = BitVec.ofNat 64 z ∧
    reg s 4 = BitVec.ofNat 64 base ∧
    reg s 8 = BitVec.ofNat 64 v ∧
    reg s 5 = BitVec.ofNat 64 k ∧
    reg s 6 = BitVec.ofNat 64 n
  | .typeOf i z base v k n =>
    reg s 1 = BitVec.ofNat 64 i ∧
    reg s 3 = BitVec.ofNat 64 z ∧
    reg s 4 = BitVec.ofNat 64 base ∧
    reg s 8 = BitVec.ofNat 64 v ∧
    reg s 5 = BitVec.ofNat 64 k ∧
    reg s 6 = BitVec.ofNat 64 n
  | .limit z base v k n =>
    reg s 3 = BitVec.ofNat 64 z ∧
    reg s 4 = BitVec.ofNat 64 base ∧
    reg s 8 = BitVec.ofNat 64 v ∧
    reg s 5 = BitVec.ofNat 64 k ∧
    reg s 6 = BitVec.ofNat 64 n
  | .mask z base v k n =>
    reg s 3 = BitVec.ofNat 64 z ∧
    reg s 4 = BitVec.ofNat 64 base ∧
    reg s 8 = BitVec.ofNat 64 v ∧
    reg s 5 = BitVec.ofNat 64 k ∧
    reg s 6 = BitVec.ofNat 64 n
  | .keep z base v n =>
    reg s 3 = BitVec.ofNat 64 z ∧
    reg s 4 = BitVec.ofNat 64 base ∧
    reg s 8 = BitVec.ofNat 64 v ∧
    reg s 6 = BitVec.ofNat 64 n
  | .sig i z base n =>
    reg s 1 = BitVec.ofNat 64 i ∧
    reg s 3 = BitVec.ofNat 64 z ∧
    reg s 4 = BitVec.ofNat 64 base ∧
    reg s 6 = BitVec.ofNat 64 n
  | .sigLen i z base n =>
    reg s 1 = BitVec.ofNat 64 i ∧
    reg s 3 = BitVec.ofNat 64 z ∧
    reg s 4 = BitVec.ofNat 64 base ∧
    reg s 6 = BitVec.ofNat 64 n ∧
    reg s 8 = BitVec.ofNat 64 malformed
  | .sigCheck i z base n h =>
    reg s 1 = BitVec.ofNat 64 i ∧
    reg s 3 = BitVec.ofNat 64 z ∧
    reg s 4 = BitVec.ofNat 64 base ∧
    reg s 6 = BitVec.ofNat 64 n ∧
    reg s 7 = BitVec.ofNat 64 h ∧
    reg s 8 = BitVec.ofNat 64 malformed
  | .miss z base n p =>
    reg s 3 = BitVec.ofNat 64 z ∧
    reg s 4 = BitVec.ofNat 64 base ∧
    reg s 6 = BitVec.ofNat 64 n ∧
    reg s 10 = BitVec.ofNat 64 p
  | .scheme z base n p =>
    reg s 3 = BitVec.ofNat 64 z ∧
    reg s 4 = BitVec.ofNat 64 base ∧
    reg s 6 = BitVec.ofNat 64 n ∧
    reg s 10 = BitVec.ofNat 64 p ∧
    reg s 8 = BitVec.ofNat 64 mismatch
  | .more z base n p =>
    reg s 3 = BitVec.ofNat 64 z ∧
    reg s 4 = BitVec.ofNat 64 base ∧
    reg s 6 = BitVec.ofNat 64 n ∧
    reg s 10 = BitVec.ofNat 64 p ∧
    reg s 8 = BitVec.ofNat 64 mismatch
  | .last z base n =>
    reg s 3 = BitVec.ofNat 64 z ∧
    reg s 4 = BitVec.ofNat 64 base ∧
    reg s 6 = BitVec.ofNat 64 n ∧
    reg s 8 = BitVec.ofNat 64 mismatch
  | .found z base n =>
    reg s 3 = BitVec.ofNat 64 z ∧
    reg s 4 = BitVec.ofNat 64 base ∧
    reg s 6 = BitVec.ofNat 64 n
  | .duplicate z base n =>
    reg s 3 = BitVec.ofNat 64 z ∧
    reg s 4 = BitVec.ofNat 64 base ∧
    reg s 6 = BitVec.ofNat 64 n
  | .next z base v n =>
    reg s 3 = BitVec.ofNat 64 z ∧
    reg s 4 = BitVec.ofNat 64 base ∧
    reg s 8 = BitVec.ofNat 64 v ∧
    reg s 6 = BitVec.ofNat 64 n
  | .complete v =>
    reg s 8 = BitVec.ofNat 64 v
  | .reject =>
    True
  | .publish v =>
    reg s 8 = BitVec.ofNat 64 v

structure Fixed (a : Invocation os) (s : State) : Prop where
  src : reg s 0 = a.b.packet
  dst : reg s 2 = a.b.output
  mem : s.mem = a.initial.mem
  sp : s.sp = a.initial.sp
  vec : s.vregs = a.initial.vregs
  thread : s.tpidrEl0 = a.initial.tpidrEl0
  fpsr : s.fpsr = a.initial.fpsr
  x18 : reg s 18 = reg a.initial 18
  x19 : reg s 19 = reg a.initial 19
  x20 : reg s 20 = reg a.initial 20
  x21 : reg s 21 = reg a.initial 21
  x22 : reg s 22 = reg a.initial 22
  x23 : reg s 23 = reg a.initial 23
  x24 : reg s 24 = reg a.initial 24
  x25 : reg s 25 = reg a.initial 25
  x26 : reg s 26 = reg a.initial 26
  x27 : reg s 27 = reg a.initial 27
  x28 : reg s 28 = reg a.initial 28
  x29 : reg s 29 = reg a.initial 29
  x30 : reg s 30 = reg a.initial 30

structure Here (a : Invocation os) (q : Point) (s : State) : Prop where
  pc : At a s (off q)
  fixed : Fixed a s
  regs : Values a s q

theorem payload (e : Loaded load a) {j : Nat} (h : j < a.b.stop) :
    inside a.b.source (ptr a.b j) 1 :=
  inside_offset (d := j) (w := 1) e.geometry.source (by change j+1 ≤ a.b.stop; omega) (by decide)

theorem allow (e : Loaded load a) (f : Framed a s) {j : Nat} (h : j < a.b.stop) :
    s.mem.canRead (ptr a.b j) 1 = true :=
  MemoryFrame.readable f _ _ (e.payload _ _ (payload e h))

theorem getByte (e : Loaded load a) (f : Framed a s) {j : Nat} (h : j < a.b.stop) :
    s.mem.read8 (ptr a.b j) =
      (wire a j).toBitVec := by
  let addr := ptr a.b j
  have hit : a.b.source.Contains addr :=
    submem (payload e h) (x := addr) (by change addr.toNat ≤ addr.toNat ∧ addr.toNat < addr.toNat + 1; omega)
  have eq : addr.toNat = a.b.packet.toNat + j :=
    offset_nat (d := j) (w := 1) e.geometry.source (by change j+1 ≤ a.b.stop; omega) (by decide)
  have val : bytes s.mem addr.toNat = original a addr.toNat := by
    exact f.outside addr (e.geometry.packetProtected hit)
  change _ = (original a (a.b.packet.toNat + j)).toBitVec
  rw [← eq, ← val]
  simp [bytes,Quic.HeapFree.ARM64.bytes,addr.isLt]
  try rfl

end Quic.OnCR.ARM64
