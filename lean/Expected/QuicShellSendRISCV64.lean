import Expected.QuicShellUDPRISCV64Engine
import Expected.QuicShellSendNative
import Expected.QuicShellSockaddrRISCV64Baseline

noncomputable section
namespace Quic.ShellUDP.RISCV64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.RISCV64.WordRAM
open Quic.ShellInit.RISCV64 (ReadGrant Holds savedRegs)
open Quic.ShellSockaddr.RISCV64 (read)

namespace SendProof

def bytes := (image .send .linuxRV).code
def offsets := (image .send .linuxRV).offsets
def halfword (off : Nat) : BitVec 16 := bytes[off+1]!.toBitVec ++ bytes[off]!.toBitVec

structure Layout where
  mapping : LinuxMapping
  physical : Address → Address
  stack : Address
  protectedRAM : Nat → Prop
  scope : Address → Nat → MemoryAccessType mem_payload → Prop
  platformRAM : StableOrdinaryRAM mapping protectedRAM scope

def Layout.cell (c : Layout) (p : Key) (off : Nat) : Region := ⟨c.physical (plus p.arg off),8⟩
def Layout.frame (c : Layout) : Region := ⟨c.stack,160⟩
def Layout.changed (c : Layout) (_p : Key) (x : Address) := c.frame.Contains x

def word (s : RAMMachine) (v : Address) : Word :=
  read s (v+7) ++ read s (v+6) ++ read s (v+5) ++ read s (v+4) ++
  read s (v+3) ++ read s (v+2) ++ read s (v+1) ++ read s v

def mutableRegs : List Register := [.PC,.nextPC,.x1,.x2,.x5,.x6,.x7,.x9,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x18,.x19,.x20,.x21,.x22,.x28,.x29,.x30,.x31]

structure Stable (c : Layout) (s t : RAMMachine) : Prop where
  controls : ∀ r ∉ mutableRegs, t.regs.get? r = s.regs.get? r
  protectedBytes : ∀ i, c.protectedRAM i → t.mem[i]? = s.mem[i]?
  resident : RetainsRAM s t

def highHalf (c : Layout) (p : Key) (off : Nat) :=
  if off+4 ≤ bytes.length then halfword (off+2)
  else mappedBytes c.mapping (plus p.entry (off+2)) 2

def AlignedWord (off : Nat) := off+8 ≤ 176 ∧ off%8 = 0

structure Loaded (c : Layout) (l : Load .linuxRV) (p : Key) (s : RAMMachine) : Prop where
  geometry : Geometry .send .linuxRV p
  linked : Linked .send l p c.mapping.byteAt
  pc : s.regs.get? .PC = some p.entry
  arg : s.regs.get? .x10 = some p.arg
  list : s.regs.get? .x11 = some p.list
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
  injective : ∀ v w, (p.buffer .send).Contains v → (p.buffer .send).Contains w →
    c.physical v = c.physical w → v = w
  disjoint : ∀ v, (p.buffer .send).Contains v → ¬ c.frame.Contains (c.physical v)
  backing : ∀ v, (p.buffer .send).Contains v → (s.mem[(c.physical v).toNat]?).isSome
  stackSafe : ∀ x, c.frame.Contains x → ¬ c.protectedRAM x.toNat
  contextBacking : ∀ v, (p.buffer .send).Contains v →
    c.protectedRAM (c.physical v).toNat ∧ s.mem[(c.physical v).toNat]? = some (c.mapping.byteAt v)
  stackMap : ∀ i < 160, c.physical (plus (p.frame .send .linuxRV) i) = plus c.stack i
  partBacking : ∀ v, p.part.Contains v →
    c.protectedRAM (c.physical v).toNat ∧
    s.mem[(c.physical v).toNat]? = some (c.mapping.byteAt v)
  partRead : ∀ t, Stable c s t → ∀ off, off+8 ≤ p.extent → off%8 = 0 →
    ReadGrant t (plus p.list off) (mappedBytes c.mapping (plus p.list off) 8)
  child : Send.Child .linuxRV p ShellSockaddr.RISCV64.bytes.length
  childAlign : ((image .send .linuxRV).adapter + p.slide).toNat % 4 = 0
  childFetch : ∀ t, Stable c s t → ∀ off ∈ ShellSockaddr.RISCV64.offsets,
    let v := plus ((image .send .linuxRV).adapter + p.slide) off
    Sail.BitVec.access v 0 = 0#1 ∧ c.scope v 4 (.InstructionFetch ()) ∧
    c.scope v 2 (.InstructionFetch ()) ∧ c.scope (v+2) 2 (.InstructionFetch ()) ∧
    InitialFetchGranules c.mapping t v (ShellSockaddr.RISCV64.halfword off)
      (ShellSockaddr.RISCV64.highHalf c.mapping ((image .send .linuxRV).adapter + p.slide) off)
  childRead : ∀ t, Stable c s t → ∀ v width, HeapFree.Registered.inside p.part v width →
    (width = 4 ∨ width = 8) → v.toNat % width = 0 →
    c.scope v width (.Load .Data) ∧ OrdinaryRead c.mapping t v width (.Load .Data) ∧
    (transform_effective_address (.Virtaddr v) (.Load .Data)).run t = .ok (.Virtaddr v) t
  childWrite : ∀ t, Stable c s t → ∀ u, ProtectedFrame c.protectedRAM t u →
    ∀ i n, 112 ≤ i → i+n ≤ 152 → n ∈ [2,4,8] → i%n = 0 →
    ShellSockaddr.RISCV64.WriteGrant u (plus (p.frame .send .linuxRV) i) (plus c.stack i) n
  mode : ∀ t, Stable c s t → ∃ m, (translationMode .User).run t = .ok m t
  mstatus : ∃ m, s.regs.get? .mstatus = some m ∧ _get_Mstatus_MPRV m = 0#1
  contextRead : ∀ t, Stable c s t → ∀ off, AlignedWord off →
    ReadGrant t (plus p.arg off) (mappedBytes c.mapping (plus p.arg off) 8)
  save : ∀ t, Stable c s t → ∀ i, i+8 ≤ 160 → i%8 = 0 →
    OrdinaryWordWrite t (plus (p.frame .send .linuxRV) i) (plus c.stack i)
  restore : ∀ t, Stable c s t → ∀ i, i+8 ≤ 160 → i%8 = 0 →
    ∀ v, Holds t (plus c.stack i) v → ReadGrant t (plus (p.frame .send .linuxRV) i) v

def ABI (s t : RAMMachine) :=
  t.regs.get? .PC = s.regs.get? .x1 ∧
  ∀ r ∉ [Register.PC,.nextPC,.x1,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x28,.x29,.x30,.x31],
    t.regs.get? r = s.regs.get? r

def args (s : RAMMachine) : Send.Args :=
  ⟨(s.regs.get? .x17).getD 0,(s.regs.get? .x10).getD 0,(s.regs.get? .x11).getD 0,
    (s.regs.get? .x12).getD 0,(s.regs.get? .x13).getD 0,(s.regs.get? .x14).getD 0,(s.regs.get? .x15).getD 0⟩


def child (c : Layout) (p : Key) (s : RAMMachine) (off : Nat) : ShellSockaddr.RISCV64.Context where
  entry := s
  base := (image .send .linuxRV).adapter + p.slide
  buffers := Send.buffers .linuxRV p off
  stack := p.frame .send .linuxRV
  target := plus p.entry (Send.adapterRet .linuxRV)
  mapping := c.mapping
  footprint := c.protectedRAM
  scope := c.scope
  platform := c.platformRAM
  physicalOutput := plus c.stack 112
  physicalLength := plus c.stack 144

def Admitted (c : Layout) (p : Key) (s : RAMMachine) : Query → Prop
  | .encode off family => ∃ l, Send.Binding l p ∧
      ShellSockaddr.RISCV64.Admitted l ⟨child c p s off,family⟩
  | _ => False

def ChildRun (c : Layout) (p : Key) (s : RAMMachine) (q : Query) (t : RAMMachine) :=
  match q with
  | .encode off family => ∃ l es, Send.Binding l p ∧
      ShellSockaddr.RISCV64.registered.Complete l ⟨child c p s off,family⟩ es t
  | _ => False

def Ready (c : Layout) (p : Key) (s : RAMMachine) (port : Port) (q : Query) :=
  if port = .adapter then Admitted c p s q
  else
    s.regs.get? .cur_privilege = some .User ∧
    s.regs.get? .PC = some (plus p.entry (Send.resume .linuxRV - 4)) ∧
    s.regs.get? .x2 = some (p.frame .send .linuxRV) ∧
    (s.regs.get? .x17).isSome ∧ (s.regs.get? .x10).isSome ∧ (s.regs.get? .x11).isSome ∧
    (s.regs.get? .x12).isSome ∧ (s.regs.get? .x13).isSome ∧
    (s.regs.get? .x14).isSome ∧ (s.regs.get? .x15).isSome ∧
    Send.Arguments .linuxRV p port (args s) (fun v => read s (c.physical v)) q

def Reply (s t : RAMMachine) :=
  ∃ v pc, s.regs.get? .PC = some pc ∧
    t = put (put (put s .x10 v) .nextPC (pc+4)) .PC (pc+4)

def engine (c : Layout) (p : Key) : Engine RAMMachine where
  pc := fun s => s.regs.get? .PC
  step := advance .send p
  ready := Ready c p
  reply := fun s port q t => if port = .adapter then ChildRun c p s q t else Reply s t

def model (c : Layout) : Send.Model .linuxRV where
  CPU := RAMMachine
  engine := engine c
  loaded := Loaded c
  abi := ABI
  status := fun t => t.regs.get? .x10
  reader := fun t => ⟨fun v => some (mappedBytes c.mapping v 8),fun v => read t (c.physical v)⟩
  frame := fun p s t => RetainsRAM s t ∧ ∀ x, ¬ c.changed p x →
    t.mem[x.toNat]? = s.mem[x.toNat]?
  plan := Send.plan .linuxRV

def LinuxExpected := ∀ c, Equal (model c).requirements

end SendProof
end Quic.ShellUDP.RISCV64
