import Proofs.QuicOnCRRoute
import Proofs.QuicOnCRWalk
import Expected.QuicOnCRX86ABI
import Proofs.QuicDerTimeX86Compare
import Proofs.QuicOnCRX86Step
namespace Quic.OnCR.X86_64

open X86
open Quic.Baseline Quic.OnCR.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}



open Quic.HeapAlloc.Registered (offset_nat inside_offset)
open Quic.StreamFree.Registered (submem)
open Quic.DerTime.X86_64 (different unsignedHi unsignedGE)

def original (a : Invocation os) := bytes a.initial.mem
def wire (a : Invocation os) := view (original a) a.b.packet
def ptr (b : Buffers) (i : Nat) := b.packet + BitVec.ofNat 64 i
def off : Point → Nat
  | .start => 9
  | .context => 18
  | .badContext _ => 36
  | .size _ _ => 43
  | .length _ _ _ => 66
  | .exactLen _ _ _ => 96
  | .trailing _ _ => 101
  | .ready _ _ _ => 108
  | .loop _ _ _ _ => 114
  | .test _ _ _ _ => 123
  | .field _ _ _ _ => 139
  | .skip _ _ _ _ _ _ => 188
  | .beginScan _ _ _ _ _ _ => 200
  | .scan _ _ _ _ _ _ _ => 203
  | .prior _ _ _ _ _ _ _ => 208
  | .past _ _ _ _ _ _ _ => 235
  | .place _ _ _ _ _ _ => 263
  | .typeOf _ _ _ _ _ _ => 273
  | .limit _ _ _ _ _ => 279
  | .mask _ _ _ _ _ => 289
  | .keep _ _ _ _ => 311
  | .sig _ _ _ _ => 313
  | .sigLen _ _ _ _ => 332
  | .sigCheck _ _ _ _ _ => 360
  | .miss _ _ _ _ => 375
  | .scheme _ _ _ _ => 382
  | .more _ _ _ _ => 409
  | .last _ _ _ => 418
  | .found _ _ _ => 420
  | .duplicate _ _ _ => 429
  | .next _ _ _ _ => 436
  | .complete _ => 444
  | .reject => 450
  | .publish _ => 457

def Values (a : Invocation os) (s : Cpu) : Point → Prop
  | .start =>
    s.regs.r9 = BitVec.ofNat 64 a.b.stop ∧
    s.regs.rsi = BitVec.ofNat 64 a.b.first
  | .context =>
    s.regs.r9 = BitVec.ofNat 64 a.b.stop ∧
    s.regs.rsi = BitVec.ofNat 64 a.b.first
  | .badContext c =>
    s.regs.r11 = BitVec.ofNat 64 c ∧
    s.regs.r9 = BitVec.ofNat 64 a.b.stop ∧
    s.regs.rsi = BitVec.ofNat 64 a.b.first
  | .size c v =>
    s.regs.r11 = BitVec.ofNat 64 c ∧
    s.regs.rax = BitVec.ofNat 64 v ∧
    s.regs.r9 = BitVec.ofNat 64 a.b.stop ∧
    s.regs.rsi = BitVec.ofNat 64 a.b.first
  | .length i base v =>
    s.regs.rsi = BitVec.ofNat 64 i ∧
    s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.rax = BitVec.ofNat 64 v ∧
    s.regs.r9 = BitVec.ofNat 64 a.b.stop
  | .exactLen base z v =>
    s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.r10 = BitVec.ofNat 64 z ∧
    s.regs.rax = BitVec.ofNat 64 v ∧
    s.regs.r9 = BitVec.ofNat 64 a.b.stop
  | .trailing base z =>
    s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.r10 = BitVec.ofNat 64 z
  | .ready base z v =>
    s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.r10 = BitVec.ofNat 64 z ∧
    s.regs.rax = BitVec.ofNat 64 v
  | .loop i z base v =>
    s.regs.rsi = BitVec.ofNat 64 i ∧
    s.regs.r9 = BitVec.ofNat 64 z ∧
    s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.rax = BitVec.ofNat 64 v
  | .test i z base v =>
    s.regs.rsi = BitVec.ofNat 64 i ∧
    s.regs.r9 = BitVec.ofNat 64 z ∧
    s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.rax = BitVec.ofNat 64 v
  | .field i z base v =>
    s.regs.rsi = BitVec.ofNat 64 i ∧
    s.regs.r9 = BitVec.ofNat 64 z ∧
    s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.rax = BitVec.ofNat 64 v ∧
    s.regs.r10 = BitVec.ofNat 64 (i+4)
  | .skip i z base v k n =>
    s.regs.rsi = BitVec.ofNat 64 i ∧
    s.regs.r9 = BitVec.ofNat 64 z ∧
    s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.rax = BitVec.ofNat 64 v ∧
    s.regs.rcx = BitVec.ofNat 64 k ∧
    s.regs.r10 = BitVec.ofNat 64 n
  | .beginScan i z base v k n =>
    s.regs.rsi = BitVec.ofNat 64 i ∧
    s.regs.r9 = BitVec.ofNat 64 z ∧
    s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.rax = BitVec.ofNat 64 v ∧
    s.regs.rcx = BitVec.ofNat 64 k ∧
    s.regs.r10 = BitVec.ofNat 64 n
  | .scan i z base v k n p =>
    s.regs.rsi = BitVec.ofNat 64 i ∧
    s.regs.r9 = BitVec.ofNat 64 z ∧
    s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.rax = BitVec.ofNat 64 v ∧
    s.regs.rcx = BitVec.ofNat 64 k ∧
    s.regs.r10 = BitVec.ofNat 64 n ∧
    s.regs.rbp = BitVec.ofNat 64 p
  | .prior i z base v k n p =>
    s.regs.rsi = BitVec.ofNat 64 i ∧
    s.regs.r9 = BitVec.ofNat 64 z ∧
    s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.rax = BitVec.ofNat 64 v ∧
    s.regs.rcx = BitVec.ofNat 64 k ∧
    s.regs.r10 = BitVec.ofNat 64 n ∧
    s.regs.rbp = BitVec.ofNat 64 p
  | .past i z base v k n p =>
    s.regs.rsi = BitVec.ofNat 64 i ∧
    s.regs.r9 = BitVec.ofNat 64 z ∧
    s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.rax = BitVec.ofNat 64 v ∧
    s.regs.rcx = BitVec.ofNat 64 k ∧
    s.regs.r10 = BitVec.ofNat 64 n ∧
    s.regs.rbp = BitVec.ofNat 64 p
  | .place i z base v k n =>
    s.regs.rsi = BitVec.ofNat 64 i ∧
    s.regs.r9 = BitVec.ofNat 64 z ∧
    s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.rax = BitVec.ofNat 64 v ∧
    s.regs.rcx = BitVec.ofNat 64 k ∧
    s.regs.r10 = BitVec.ofNat 64 n
  | .typeOf i z base v k n =>
    s.regs.rsi = BitVec.ofNat 64 i ∧
    s.regs.r9 = BitVec.ofNat 64 z ∧
    s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.rax = BitVec.ofNat 64 v ∧
    s.regs.rcx = BitVec.ofNat 64 k ∧
    s.regs.r10 = BitVec.ofNat 64 n
  | .limit z base v k n =>
    s.regs.r9 = BitVec.ofNat 64 z ∧
    s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.rax = BitVec.ofNat 64 v ∧
    s.regs.rcx = BitVec.ofNat 64 k ∧
    s.regs.r10 = BitVec.ofNat 64 n
  | .mask z base v k n =>
    s.regs.r9 = BitVec.ofNat 64 z ∧
    s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.rax = BitVec.ofNat 64 v ∧
    s.regs.rcx = BitVec.ofNat 64 k ∧
    s.regs.r10 = BitVec.ofNat 64 n
  | .keep z base v n =>
    s.regs.r9 = BitVec.ofNat 64 z ∧
    s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.rax = BitVec.ofNat 64 v ∧
    s.regs.r10 = BitVec.ofNat 64 n
  | .sig i z base n =>
    s.regs.rsi = BitVec.ofNat 64 i ∧
    s.regs.r9 = BitVec.ofNat 64 z ∧
    s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.r10 = BitVec.ofNat 64 n
  | .sigLen i z base n =>
    s.regs.rsi = BitVec.ofNat 64 i ∧
    s.regs.r9 = BitVec.ofNat 64 z ∧
    s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.r10 = BitVec.ofNat 64 n ∧
    s.regs.rax = BitVec.ofNat 64 malformed
  | .sigCheck i z base n h =>
    s.regs.rsi = BitVec.ofNat 64 i ∧
    s.regs.r9 = BitVec.ofNat 64 z ∧
    s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.r10 = BitVec.ofNat 64 n ∧
    s.regs.r11 = BitVec.ofNat 64 h ∧
    s.regs.rax = BitVec.ofNat 64 malformed
  | .miss z base n p =>
    s.regs.r9 = BitVec.ofNat 64 z ∧
    s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.r10 = BitVec.ofNat 64 n ∧
    s.regs.rbp = BitVec.ofNat 64 p
  | .scheme z base n p =>
    s.regs.r9 = BitVec.ofNat 64 z ∧
    s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.r10 = BitVec.ofNat 64 n ∧
    s.regs.rbp = BitVec.ofNat 64 p ∧
    s.regs.rax = BitVec.ofNat 64 mismatch
  | .more z base n p =>
    s.regs.r9 = BitVec.ofNat 64 z ∧
    s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.r10 = BitVec.ofNat 64 n ∧
    s.regs.rbp = BitVec.ofNat 64 p ∧
    s.regs.rax = BitVec.ofNat 64 mismatch
  | .last z base n =>
    s.regs.r9 = BitVec.ofNat 64 z ∧
    s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.r10 = BitVec.ofNat 64 n ∧
    s.regs.rax = BitVec.ofNat 64 mismatch
  | .found z base n =>
    s.regs.r9 = BitVec.ofNat 64 z ∧
    s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.r10 = BitVec.ofNat 64 n
  | .duplicate z base n =>
    s.regs.r9 = BitVec.ofNat 64 z ∧
    s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.r10 = BitVec.ofNat 64 n
  | .next z base v n =>
    s.regs.r9 = BitVec.ofNat 64 z ∧
    s.regs.r8 = BitVec.ofNat 64 base ∧
    s.regs.rax = BitVec.ofNat 64 v ∧
    s.regs.r10 = BitVec.ofNat 64 n
  | .complete v =>
    s.regs.rax = BitVec.ofNat 64 v
  | .reject =>
    True
  | .publish v =>
    s.regs.rax = BitVec.ofNat 64 v

structure Fixed (a : Invocation os) (s : Cpu) : Prop where
  src : s.regs.rdi = a.b.packet
  dst : s.regs.rdx = a.b.output
  mem : s.mem = (op55 (op53 a.initial)).mem
  sp : s.regs.rsp = a.b.sp - 16
  other : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial
  r12 : s.regs.r12 = a.initial.regs.r12
  r13 : s.regs.r13 = a.initial.regs.r13
  r14 : s.regs.r14 = a.initial.regs.r14
  r15 : s.regs.r15 = a.initial.regs.r15

structure Here (a : Invocation os) (q : Point) (s : Cpu) : Prop where
  pc : At a s (off q)
  fixed : Fixed a s
  regs : Values a s q

theorem payload (e : Loaded load a) {j : Nat} (h : j < a.b.stop) :
    inside a.b.source (ptr a.b j) 1 :=
  inside_offset (d := j) (w := 1) e.geometry.source (by change j+1 ≤ a.b.stop; omega) (by decide)

theorem canonicalAt (e : Loaded load a) {i : Nat} (h : i < 470) :
    canonical (a.b.entry + BitVec.ofNat 64 i) = true :=
  (e.executable _ (e.geometry.site (d := i) (by rw [size]; exact h))).2

private theorem byteMask (byte : BitVec 8) : byte.zeroExtend 64 &&& 0xff#64 = byte.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
  change byte.toNat &&& (2 ^ 8 - 1) = byte.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt byte.isLt]

theorem read_single (m : Mem) (v : Address) :
    Value.trunc .b (m.readSize .b v) = (m.read v).zeroExtend 64 := by
  simp [Value.trunc,Mem.readSize,Mem.readN,Size.mask,Size.bytes,byteMask]

theorem getByte (e : Loaded load a) (f : Framed a s) {j : Nat} (h : j < a.b.stop) :
    Value.trunc .b (s.mem.readSize .b (ptr a.b j)) =
      (wire a j).toBitVec.zeroExtend 64 := by
  let addr := ptr a.b j
  have hit : a.b.source.Contains addr :=
    submem (payload e h) (x := addr) (by change addr.toNat ≤ addr.toNat ∧ addr.toNat < addr.toNat + 1; omega)
  have eq : addr.toNat = a.b.packet.toNat + j :=
    offset_nat (d := j) (w := 1) e.geometry.source (by change j+1 ≤ a.b.stop; omega) (by decide)
  have val : bytes s.mem addr.toNat = original a addr.toNat := by
    exact f.outside addr (e.geometry.packetProtected hit)
  change _ = (original a (a.b.packet.toNat + j)).toBitVec.zeroExtend 64
  rw [← eq, ← val]
  rw [read_single]
  simp [bytes,Quic.HeapFree.X86_64.bytes,addr.isLt,addr]

end Quic.OnCR.X86_64
