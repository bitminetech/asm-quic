import Expected.QuicShellTimeRISCV64Engine
import Expected.QuicShellWaitNative

noncomputable section
namespace Quic.ShellTime.RISCV64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.RISCV64.WordRAM
open Quic.ShellInit.RISCV64 (ReadGrant Holds savedRegs)
open Quic.ShellSockaddr.RISCV64 (read)

namespace WaitProof

def bytes := (image .wait .linuxRV).code
def offsets := (image .wait .linuxRV).offsets
def halfword (off : Nat) : BitVec 16 := bytes[off+1]!.toBitVec ++ bytes[off]!.toBitVec

structure Layout where
  mapping : LinuxMapping
  physical : Address → Address
  stack : Address
  protectedRAM : Nat → Prop

def Layout.cell (c : Layout) (p : Key) (off : Nat) : Region := ⟨c.physical (plus p.arg off),8⟩
def Layout.frame (c : Layout) : Region := ⟨c.stack,176⟩
def Layout.changed (c : Layout) (_p : Key) (x : Address) := c.frame.Contains x

def word (s : RAMMachine) (v : Address) : Word :=
  read s (v+7) ++ read s (v+6) ++ read s (v+5) ++ read s (v+4) ++
  read s (v+3) ++ read s (v+2) ++ read s (v+1) ++ read s v

def mutableRegs : List Register := [.PC,.nextPC,.x2,.x5,.x6,.x7,.x9,.x10,.x11,.x12,.x13,.x14,.x17,.x18,.x19,.x20,.x28,.x29,.x30,.x31]

structure Stable (c : Layout) (s t : RAMMachine) : Prop where
  controls : ∀ r ∉ mutableRegs, t.regs.get? r = s.regs.get? r
  protectedBytes : ∀ i, c.protectedRAM i → t.mem[i]? = s.mem[i]?
  resident : RetainsRAM s t

def highHalf (c : Layout) (p : Key) (off : Nat) :=
  if off+4 ≤ bytes.length then halfword (off+2)
  else mappedBytes c.mapping (plus p.entry (off+2)) 2

def AlignedWord (off : Nat) := off+8 ≤ 176 ∧ off%8 = 0

structure Loaded (c : Layout) (l : Load .linuxRV) (p : Key) (s : RAMMachine) : Prop where
  geometry : Geometry .wait .linuxRV p
  linked : Linked .wait l p c.mapping.byteAt
  pc : s.regs.get? .PC = some p.entry
  arg : s.regs.get? .x10 = some p.arg
  deadline : s.regs.get? .x11 = some p.deadline
  sp : s.regs.get? .x2 = some p.sp
  ret : s.regs.get? .x1 = some p.ret
  defined : ∀ r ∈ savedRegs, ∃ v, s.regs.get? r = some v
  retAligned : Sail.BitVec.access p.ret 0 = 0#1
  misa : s.regs.get? .misa = some 0x800000000014112d#64
  supervisor : s.regs.get? .senvcfg = some 0#64
  machine : s.regs.get? .menvcfg = some 0#64
  privilege : s.regs.get? .cur_privilege = some .User
  alignedCode : ∀ off ∈ offsets, Sail.BitVec.access (plus p.entry off) 0 = 0#1
  program : ∀ t, Stable c s t → ∀ off ∈ offsets,
    InitialFetchGranules c.mapping t (plus p.entry off) (halfword off) (highHalf c p off)
  stackValid : c.frame.Valid
  cells : ∀ off, AlignedWord off → (c.cell p off).Valid ∧ (c.cell p off).Disjoint c.frame
  linear : ∀ off, AlignedWord off → ∀ i < 8,
    c.physical (plus (plus p.arg off) i) = plus (c.physical (plus p.arg off)) i
  injective : ∀ v w, (p.buffer .wait).Contains v → (p.buffer .wait).Contains w →
    c.physical v = c.physical w → v = w
  disjoint : ∀ v, (p.buffer .wait).Contains v → ¬ c.frame.Contains (c.physical v)
  backing : ∀ v, (p.buffer .wait).Contains v → (s.mem[(c.physical v).toNat]?).isSome
  stackSafe : ∀ x, c.frame.Contains x → ¬ c.protectedRAM x.toNat
  deadlineCell : (Region.mk (c.physical p.deadline) 8).Valid ∧
    (Region.mk (c.physical p.deadline) 8).Disjoint c.frame
  deadlineRead : ∀ t, Stable c s t → ReadGrant t p.deadline (word t (c.physical p.deadline))
  contextRead : ∀ t, Stable c s t → ∀ off, AlignedWord off →
    ReadGrant t (plus p.arg off) (word t (c.physical (plus p.arg off)))
  rowWrite : ∀ t, Stable c s t → ∀ i, 112 ≤ i → i+4 ≤ 144 → i%4 = 0 →
    Quic.ShellSockaddr.RISCV64.WriteGrant t (plus (p.frame .wait .linuxRV) i) (plus c.stack i) 4
  save : ∀ t, Stable c s t → ∀ i, i+8 ≤ 176 → i%8 = 0 →
    OrdinaryWordWrite t (plus (p.frame .wait .linuxRV) i) (plus c.stack i)
  restore : ∀ t, Stable c s t → ∀ i, i+8 ≤ 176 → i%8 = 0 →
    ∀ v, Holds t (plus c.stack i) v → ReadGrant t (plus (p.frame .wait .linuxRV) i) v

def ABI (s t : RAMMachine) :=
  t.regs.get? .PC = s.regs.get? .x1 ∧
  ∀ r ∉ [Register.PC,.nextPC,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x17,.x28,.x29,.x30,.x31],
    t.regs.get? r = s.regs.get? r

def args (s : RAMMachine) : Wait.Args :=
  ⟨(s.regs.get? .x17).getD 0,(s.regs.get? .x10).getD 0,(s.regs.get? .x11).getD 0,
    (s.regs.get? .x12).getD 0,(s.regs.get? .x13).getD 0,(s.regs.get? .x14).getD 0⟩

def dword (s : RAMMachine) (v : Address) : BitVec 32 :=
  read s (v+3) ++ read s (v+2) ++ read s (v+1) ++ read s v

def Layout.locate (c : Layout) (p : Key) (v : Address) :=
  c.stack + (v - p.frame .wait .linuxRV)

def Ready (c : Layout) (p : Key) (s : RAMMachine) (port : Port) (q : Query) :=
  s.regs.get? .cur_privilege = some .User ∧
  s.regs.get? .PC = some (plus p.entry (Wait.resume .linuxRV q - 4)) ∧
  s.regs.get? .x2 = some (p.frame .wait .linuxRV) ∧
  (s.regs.get? .x17).isSome ∧ (s.regs.get? .x10).isSome ∧ (s.regs.get? .x11).isSome ∧
  (q ≠ .monotonic → (s.regs.get? .x12).isSome ∧ (s.regs.get? .x13).isSome ∧
    (s.regs.get? .x14).isSome) ∧
  Wait.Arguments .linuxRV p port (args s) (fun v => word s (c.locate p v))
    (fun v => dword s (c.locate p v)) q

def writes (c : Layout) (_p : Key) (s : RAMMachine) (x : Address) :=
  if (args s).number = 113 then (Region.mk (plus c.stack 160) 16).Contains x
  else (Region.mk (plus c.stack 112) (8*(args s).a1.toNat)).Contains x ∨
    (Region.mk (plus c.stack 144) 16).Contains x

def TimespecBytes (c : Layout) (t : RAMMachine) : Answer → Prop
  | .time sample => Holds t (plus c.stack 160) sample.seconds ∧
      Holds t (plus c.stack 168) (BitVec.ofNat 64 sample.nanos.val)
  | _ => True

structure Reply (c : Layout) (p : Key) (s : RAMMachine) (ans : Answer) (t : RAMMachine) : Prop where
  cpu : ∃ v pc, s.regs.get? .PC = some pc ∧ Wait.returned .linux v ans ∧
    t = { (put (put (put s .x10 v) .nextPC (pc+4)) .PC (pc+4)) with mem := t.mem }
  written : Wait.Written (args s)
    (fun v => word t (c.locate p v)) ans
  timespec : TimespecBytes c t ans
  outside : ∀ x, ¬ writes c p s x → t.mem[x.toNat]? = s.mem[x.toNat]?
  high : ∀ i, 2^64 ≤ i → t.mem[i]? = s.mem[i]?
  resident : RetainsRAM s t

def engine (c : Layout) (p : Key) : Engine RAMMachine where
  pc := fun s => s.regs.get? .PC
  step := advance .wait p
  ready := Ready c p
  reply := fun s _ ans t => Reply c p s ans t

def model (c : Layout) : Model .wait .linuxRV where
  CPU := RAMMachine
  engine := engine c
  loaded := Loaded c
  abi := ABI
  status := fun t => t.regs.get? .x10
  wordAt := fun t v => some (word t (c.physical v))
  byteAt := fun t v => t.mem[(c.physical v).toNat]?
  frame := fun p s t => RetainsRAM s t ∧ ∀ x, ¬ c.changed p x →
    t.mem[x.toNat]? = s.mem[x.toNat]?
  plan := Wait.plan .linuxRV

def LinuxExpected := ∀ c, Equal (model c).requirements

end WaitProof
end Quic.ShellTime.RISCV64
