import Proofs.QuicOnCRRoute
import Proofs.QuicOnCRWalk
import Expected.QuicOnCRRISCV64ABI
import Proofs.QuicOnCRRISCV64Byte
noncomputable section
namespace Quic.OnCR.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnCR.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open Quic.HeapAlloc.Registered (offset_nat inside_offset)
open Quic.StreamFree.Registered (submem)

def original (a : Invocation) := bytes a a.initial
def wire (a : Invocation) := view (original a) a.b.packet
def ptr (b : Buffers) (i : Nat) := b.packet + BitVec.ofNat 64 i
def off : Point → Nat
  | .start => 4
  | .context => 8
  | .badContext _ => 24
  | .size _ _ => 28
  | .length _ _ _ => 40
  | .exactLen _ _ _ => 62
  | .trailing _ _ => 66
  | .ready _ _ _ => 68
  | .loop _ _ _ _ => 72
  | .test _ _ _ _ => 76
  | .field _ _ _ _ => 84
  | .skip _ _ _ _ _ _ => 122
  | .beginScan _ _ _ _ _ _ => 130
  | .scan _ _ _ _ _ _ _ => 132
  | .prior _ _ _ _ _ _ _ => 136
  | .past _ _ _ _ _ _ _ => 156
  | .place _ _ _ _ _ _ => 178
  | .typeOf _ _ _ _ _ _ => 184
  | .limit _ _ _ _ _ => 190
  | .mask _ _ _ _ _ => 198
  | .keep _ _ _ _ => 226
  | .sig _ _ _ _ => 228
  | .sigLen _ _ _ _ => 240
  | .sigCheck _ _ _ _ _ => 264
  | .miss _ _ _ _ => 274
  | .scheme _ _ _ _ => 278
  | .more _ _ _ _ => 302
  | .last _ _ _ => 308
  | .found _ _ _ => 310
  | .duplicate _ _ _ => 314
  | .next _ _ _ _ => 318
  | .complete _ => 322
  | .reject => 328
  | .publish _ => 332

def Values (a : Invocation) (s : RAMMachine) : Point → Prop
  | .start =>
    HasWord s 13 (BitVec.ofNat 64 a.b.stop) ∧
    HasWord s 11 (BitVec.ofNat 64 a.b.first)
  | .context =>
    HasWord s 13 (BitVec.ofNat 64 a.b.stop) ∧
    HasWord s 11 (BitVec.ofNat 64 a.b.first)
  | .badContext c =>
    HasWord s 17 (BitVec.ofNat 64 c) ∧
    HasWord s 13 (BitVec.ofNat 64 a.b.stop) ∧
    HasWord s 11 (BitVec.ofNat 64 a.b.first)
  | .size c v =>
    HasWord s 17 (BitVec.ofNat 64 c) ∧
    HasWord s 5 (BitVec.ofNat 64 v) ∧
    HasWord s 13 (BitVec.ofNat 64 a.b.stop) ∧
    HasWord s 11 (BitVec.ofNat 64 a.b.first)
  | .length i base v =>
    HasWord s 11 (BitVec.ofNat 64 i) ∧
    HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 5 (BitVec.ofNat 64 v) ∧
    HasWord s 13 (BitVec.ofNat 64 a.b.stop)
  | .exactLen base z v =>
    HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 16 (BitVec.ofNat 64 z) ∧
    HasWord s 5 (BitVec.ofNat 64 v) ∧
    HasWord s 13 (BitVec.ofNat 64 a.b.stop)
  | .trailing base z =>
    HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 16 (BitVec.ofNat 64 z)
  | .ready base z v =>
    HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 16 (BitVec.ofNat 64 z) ∧
    HasWord s 5 (BitVec.ofNat 64 v)
  | .loop i z base v =>
    HasWord s 11 (BitVec.ofNat 64 i) ∧
    HasWord s 13 (BitVec.ofNat 64 z) ∧
    HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 5 (BitVec.ofNat 64 v)
  | .test i z base v =>
    HasWord s 11 (BitVec.ofNat 64 i) ∧
    HasWord s 13 (BitVec.ofNat 64 z) ∧
    HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 5 (BitVec.ofNat 64 v)
  | .field i z base v =>
    HasWord s 11 (BitVec.ofNat 64 i) ∧
    HasWord s 13 (BitVec.ofNat 64 z) ∧
    HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 5 (BitVec.ofNat 64 v) ∧
    HasWord s 16 (BitVec.ofNat 64 (i+4))
  | .skip i z base v k n =>
    HasWord s 11 (BitVec.ofNat 64 i) ∧
    HasWord s 13 (BitVec.ofNat 64 z) ∧
    HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 5 (BitVec.ofNat 64 v) ∧
    HasWord s 15 (BitVec.ofNat 64 k) ∧
    HasWord s 16 (BitVec.ofNat 64 n)
  | .beginScan i z base v k n =>
    HasWord s 11 (BitVec.ofNat 64 i) ∧
    HasWord s 13 (BitVec.ofNat 64 z) ∧
    HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 5 (BitVec.ofNat 64 v) ∧
    HasWord s 15 (BitVec.ofNat 64 k) ∧
    HasWord s 16 (BitVec.ofNat 64 n)
  | .scan i z base v k n p =>
    HasWord s 11 (BitVec.ofNat 64 i) ∧
    HasWord s 13 (BitVec.ofNat 64 z) ∧
    HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 5 (BitVec.ofNat 64 v) ∧
    HasWord s 15 (BitVec.ofNat 64 k) ∧
    HasWord s 16 (BitVec.ofNat 64 n) ∧
    HasWord s 7 (BitVec.ofNat 64 p)
  | .prior i z base v k n p =>
    HasWord s 11 (BitVec.ofNat 64 i) ∧
    HasWord s 13 (BitVec.ofNat 64 z) ∧
    HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 5 (BitVec.ofNat 64 v) ∧
    HasWord s 15 (BitVec.ofNat 64 k) ∧
    HasWord s 16 (BitVec.ofNat 64 n) ∧
    HasWord s 7 (BitVec.ofNat 64 p)
  | .past i z base v k n p =>
    HasWord s 11 (BitVec.ofNat 64 i) ∧
    HasWord s 13 (BitVec.ofNat 64 z) ∧
    HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 5 (BitVec.ofNat 64 v) ∧
    HasWord s 15 (BitVec.ofNat 64 k) ∧
    HasWord s 16 (BitVec.ofNat 64 n) ∧
    HasWord s 7 (BitVec.ofNat 64 p)
  | .place i z base v k n =>
    HasWord s 11 (BitVec.ofNat 64 i) ∧
    HasWord s 13 (BitVec.ofNat 64 z) ∧
    HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 5 (BitVec.ofNat 64 v) ∧
    HasWord s 15 (BitVec.ofNat 64 k) ∧
    HasWord s 16 (BitVec.ofNat 64 n)
  | .typeOf i z base v k n =>
    HasWord s 11 (BitVec.ofNat 64 i) ∧
    HasWord s 13 (BitVec.ofNat 64 z) ∧
    HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 5 (BitVec.ofNat 64 v) ∧
    HasWord s 15 (BitVec.ofNat 64 k) ∧
    HasWord s 16 (BitVec.ofNat 64 n)
  | .limit z base v k n =>
    HasWord s 13 (BitVec.ofNat 64 z) ∧
    HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 5 (BitVec.ofNat 64 v) ∧
    HasWord s 15 (BitVec.ofNat 64 k) ∧
    HasWord s 16 (BitVec.ofNat 64 n)
  | .mask z base v k n =>
    HasWord s 13 (BitVec.ofNat 64 z) ∧
    HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 5 (BitVec.ofNat 64 v) ∧
    HasWord s 15 (BitVec.ofNat 64 k) ∧
    HasWord s 16 (BitVec.ofNat 64 n)
  | .keep z base v n =>
    HasWord s 13 (BitVec.ofNat 64 z) ∧
    HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 5 (BitVec.ofNat 64 v) ∧
    HasWord s 16 (BitVec.ofNat 64 n)
  | .sig i z base n =>
    HasWord s 11 (BitVec.ofNat 64 i) ∧
    HasWord s 13 (BitVec.ofNat 64 z) ∧
    HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 16 (BitVec.ofNat 64 n)
  | .sigLen i z base n =>
    HasWord s 11 (BitVec.ofNat 64 i) ∧
    HasWord s 13 (BitVec.ofNat 64 z) ∧
    HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 16 (BitVec.ofNat 64 n) ∧
    HasWord s 5 (BitVec.ofNat 64 malformed)
  | .sigCheck i z base n h =>
    HasWord s 11 (BitVec.ofNat 64 i) ∧
    HasWord s 13 (BitVec.ofNat 64 z) ∧
    HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 16 (BitVec.ofNat 64 n) ∧
    HasWord s 17 (BitVec.ofNat 64 h) ∧
    HasWord s 5 (BitVec.ofNat 64 malformed)
  | .miss z base n p =>
    HasWord s 13 (BitVec.ofNat 64 z) ∧
    HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 16 (BitVec.ofNat 64 n) ∧
    HasWord s 7 (BitVec.ofNat 64 p)
  | .scheme z base n p =>
    HasWord s 13 (BitVec.ofNat 64 z) ∧
    HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 16 (BitVec.ofNat 64 n) ∧
    HasWord s 7 (BitVec.ofNat 64 p) ∧
    HasWord s 5 (BitVec.ofNat 64 mismatch)
  | .more z base n p =>
    HasWord s 13 (BitVec.ofNat 64 z) ∧
    HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 16 (BitVec.ofNat 64 n) ∧
    HasWord s 7 (BitVec.ofNat 64 p) ∧
    HasWord s 5 (BitVec.ofNat 64 mismatch)
  | .last z base n =>
    HasWord s 13 (BitVec.ofNat 64 z) ∧
    HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 16 (BitVec.ofNat 64 n) ∧
    HasWord s 5 (BitVec.ofNat 64 mismatch)
  | .found z base n =>
    HasWord s 13 (BitVec.ofNat 64 z) ∧
    HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 16 (BitVec.ofNat 64 n)
  | .duplicate z base n =>
    HasWord s 13 (BitVec.ofNat 64 z) ∧
    HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 16 (BitVec.ofNat 64 n)
  | .next z base v n =>
    HasWord s 13 (BitVec.ofNat 64 z) ∧
    HasWord s 14 (BitVec.ofNat 64 base) ∧
    HasWord s 5 (BitVec.ofNat 64 v) ∧
    HasWord s 16 (BitVec.ofNat 64 n)
  | .complete v =>
    HasWord s 5 (BitVec.ofNat 64 v)
  | .reject =>
    True
  | .publish v =>
    HasWord s 5 (BitVec.ofNat 64 v)

structure Fixed (a : Invocation) (s : RAMMachine) : Prop where
  src : HasWord s 10 (a.b.packet)
  dst : HasWord s 12 (a.b.output)
  mem : s.mem = a.initial.mem

structure Here (a : Invocation) (load : Load .linuxRV) (q : Point) (s : RAMMachine) : Prop where
  pc : At (a := a) load s (off q)
  fixed : Fixed a s
  regs : Values a s q

theorem payload (e : Loaded load a) {j : Nat} (h : j < a.b.stop) :
    inside a.b.source (ptr a.b j) 1 :=
  inside_offset (d := j) (w := 1) e.geometry.source (by change j+1 ≤ a.b.stop; omega) (by decide)

theorem getByte (e : Loaded load a) (f : CallFrame a s) {j : Nat} (h : j < a.b.stop) :
    mappedBytes (mapping a s) (ptr a.b j) 1 =
      (wire a j).toBitVec := by
  let addr := ptr a.b j
  have hit : a.b.source.Contains addr :=
    submem (payload e h) (x := addr) (by change addr.toNat ≤ addr.toNat ∧ addr.toNat < addr.toNat + 1; omega)
  have eq : addr.toNat = a.b.packet.toNat + j :=
    offset_nat (d := j) (w := 1) e.geometry.source (by change j+1 ≤ a.b.stop; omega) (by decide)
  have val : bytes a s addr.toNat = original a addr.toNat := by
    have kept := f.ram _ (e.protectedData _ hit)
    simp [bytes,original,mappedBytesView,addr.isLt,mappedRead,kept]
  change _ = (original a (a.b.packet.toNat + j)).toBitVec
  rw [← eq, ← val]
  change mappedRead a.physical s addr = _
  simp [bytes,mappedBytesView,addr.isLt]

end Quic.OnCR.RISCV64
