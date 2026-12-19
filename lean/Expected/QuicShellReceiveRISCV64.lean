import Expected.QuicShellReceiveRISCV64Engine
import Expected.QuicShellReceiveNative
import Expected.QuicShellAddressRISCV64Baseline

noncomputable section
namespace Quic.ShellUDP.Receive.RISCV64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.RISCV64.WordRAM
open Quic.ShellInit.RISCV64 (ReadGrant Holds savedRegs)
open Quic.ShellSockaddr.RISCV64 (read)

namespace ReceiveProof

def bytes := (image .receive .linuxRV).code
def offsets := (image .receive .linuxRV).offsets
def halfword (off : Nat) : BitVec 16 := bytes[off+1]!.toBitVec ++ bytes[off]!.toBitVec

structure Layout where
  mapping : LinuxMapping
  physical : Address → Address
  stack : Address
  protectedRAM : Nat → Prop
  scope : Address → Nat → MemoryAccessType mem_payload → Prop


def Layout.cell (c : Layout) (p : Key) (off : Nat) : Region := ⟨c.physical (plus p.arg off),8⟩
def Layout.frame (c : Layout) : Region := ⟨c.stack,160⟩
def Layout.events (c : Layout) (p : Key) : Region := ⟨c.physical p.list,p.extent⟩
def Layout.changed (c : Layout) (p : Key) (x : Address) :=
  c.frame.Contains x ∨ (c.events p).Contains x

def Layout.snapshot (c : Layout) (s : RAMMachine) : LinuxMapping :=
  { c.mapping with byteAt := fun v => read s (c.physical v) }

def Layout.childProtected (c : Layout) (i : Nat) :=
  c.protectedRAM i ∨ ∃ x, c.frame.Contains x ∧ i = x.toNat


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

structure NativeAccess (c : Layout) (p : Key) : Prop where
  eventsValid : (c.events p).Valid
  apart : (c.events p).Disjoint c.frame
  writable : ∀ v, (c.events p).Contains v → ¬ c.protectedRAM v.toNat
  linear : ∀ i < p.extent, c.physical (plus p.list i) = plus (c.physical p.list) i
  stackMap : ∀ i < 160, c.physical (plus (p.frame .receive .linuxRV) i) = plus c.stack i

structure Loaded (c : Layout) (l : Load .linuxRV) (p : Key) (s : RAMMachine) : Prop where
  geometry : Geometry .receive .linuxRV p
  linked : Linked .receive l p c.mapping.byteAt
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
  injective : ∀ v w, (p.buffer .receive).Contains v → (p.buffer .receive).Contains w →
    c.physical v = c.physical w → v = w
  disjoint : ∀ v, (p.buffer .receive).Contains v → ¬ c.frame.Contains (c.physical v)
  backing : ∀ v, (p.buffer .receive).Contains v → (s.mem[(c.physical v).toNat]?).isSome
  stackSafe : ∀ x, c.frame.Contains x → ¬ c.protectedRAM x.toNat
  contextBacking : ∀ v, (p.buffer .receive).Contains v →
    c.protectedRAM (c.physical v).toNat ∧ s.mem[(c.physical v).toNat]? = some (c.mapping.byteAt v)
  native : NativeAccess c p
  partBacking : ∀ x, (c.events p).Contains x → (s.mem[x.toNat]?).isSome
  stackBacking : ∀ x, c.frame.Contains x → (s.mem[x.toNat]?).isSome
  partRead : ∀ t, Stable c s t → ∀ off, off+8 ≤ p.extent → off%8 = 0 →
    ReadGrant t (plus p.list off) (word t (plus (c.physical p.list) off))
  partWrite : ∀ t, Stable c s t → ∀ i, i+8 ≤ p.extent → i%8 = 0 →
    OrdinaryWordWrite t (plus p.list i) (plus (c.physical p.list) i)
  lenWrite : ∀ t, Stable c s t →
    ShellSockaddr.RISCV64.WriteGrant t (lenPtr .linuxRV p) (plus c.stack 144) 4
  childPlatform : ∀ t, Stable c s t →
    StableOrdinaryRAM t (c.snapshot t) c.childProtected c.scope
  child : Receive.Child .linuxRV p ShellAddress.RISCV64.bytes.length
  childAlign : ((image .receive .linuxRV).adapter + p.slide).toNat % 4 = 0
  childFetch : ∀ t, Stable c s t → ∀ off ∈ ShellAddress.RISCV64.offsets,
    let v := plus ((image .receive .linuxRV).adapter + p.slide) off
    Sail.BitVec.access v 0 = 0#1 ∧ c.scope v 4 (.InstructionFetch ()) ∧
    c.scope v 2 (.InstructionFetch ()) ∧ c.scope (v+2) 2 (.InstructionFetch ()) ∧
    InitialFetchGranules (c.snapshot t) t v (ShellAddress.RISCV64.halfword off)
      (ShellAddress.RISCV64.highHalf (c.snapshot t) ((image .receive .linuxRV).adapter + p.slide) off)
  childRead : ∀ t, Stable c s t → ∀ v width, HeapFree.Registered.inside (p.stack .receive .linuxRV) v width →
    (width = 2 ∨ width = 4 ∨ width = 8) → v.toNat % width = 0 →
    (plus (p.frame .receive .linuxRV) 112).toNat ≤ v.toNat →
    c.scope v width (.Load .Data) ∧ OrdinaryRead (c.snapshot t) t v width (.Load .Data) ∧
    (transform_effective_address (.Virtaddr v) (.Load .Data)).run t = .ok (.Virtaddr v) t
  childWrite : ∀ t, Stable c s t → ∀ u, ProtectedFrame c.childProtected t u →
    ∀ i n, i+n ≤ p.extent → n ∈ [4,8] → i%n = 0 →
    ShellSockaddr.RISCV64.WriteGrant u (plus p.list i) (plus (c.physical p.list) i) n
  mode : ∀ t, Stable c s t → ∃ m, (translationMode .User).run t = .ok m t
  mstatus : ∃ m, s.regs.get? .mstatus = some m ∧ _get_Mstatus_MPRV m = 0#1
  contextRead : ∀ t, Stable c s t → ∀ off, AlignedWord off →
    ReadGrant t (plus p.arg off) (mappedBytes c.mapping (plus p.arg off) 8)
  save : ∀ t, Stable c s t → ∀ i, i+8 ≤ 160 → i%8 = 0 →
    OrdinaryWordWrite t (plus (p.frame .receive .linuxRV) i) (plus c.stack i)
  restore : ∀ t, Stable c s t → ∀ i, i+8 ≤ 160 → i%8 = 0 →
    ∀ v, Holds t (plus c.stack i) v → ReadGrant t (plus (p.frame .receive .linuxRV) i) v

def ABI (s t : RAMMachine) :=
  t.regs.get? .PC = s.regs.get? .x1 ∧
  ∀ r ∉ [Register.PC,.nextPC,.x1,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x28,.x29,.x30,.x31],
    t.regs.get? r = s.regs.get? r

def args (s : RAMMachine) : Receive.Args :=
  ⟨(s.regs.get? .x17).getD 0,(s.regs.get? .x10).getD 0,(s.regs.get? .x11).getD 0,
    (s.regs.get? .x12).getD 0,(s.regs.get? .x13).getD 0,(s.regs.get? .x14).getD 0,(s.regs.get? .x15).getD 0⟩


def child (c : Layout) (p : Key) (s : RAMMachine) (off : Nat)
    (platform : StableOrdinaryRAM s (c.snapshot s) c.childProtected c.scope) : ShellAddress.RISCV64.Context where
  entry := s
  base := (image .receive .linuxRV).adapter + p.slide
  buffers := Receive.buffers .linuxRV p off
  stack := p.frame .receive .linuxRV
  target := plus p.entry (Receive.adapterRet .linuxRV)
  mapping := c.snapshot s
  footprint := c.childProtected
  scope := c.scope
  platform := platform
  physicalOutput := plus (c.physical p.list) off + 24

def Admitted (c : Layout) (p : Key) (s : RAMMachine) : Query → Prop
  | .decode off family => ∃ l platform, Receive.Binding l p ∧
      ShellAddress.RISCV64.Admitted l ⟨child c p s off platform,family⟩
  | _ => False

def ChildRun (c : Layout) (p : Key) (s : RAMMachine) (q : Query) (t : RAMMachine) :=
  match q with
  | .decode off family => ∃ l platform es, Receive.Binding l p ∧
      ShellAddress.RISCV64.registered.Complete l ⟨child c p s off platform,family⟩ es t
  | _ => False

def Ready (c : Layout) (p : Key) (s : RAMMachine) (port : Port) (q : Query) :=
  if port = .adapter then Admitted c p s q
  else
    s.regs.get? .cur_privilege = some .User ∧
    s.regs.get? .PC = some (plus p.entry (Receive.resume .linuxRV - 4)) ∧
    s.regs.get? .x2 = some (p.frame .receive .linuxRV) ∧
    (s.regs.get? .x17).isSome ∧ (s.regs.get? .x10).isSome ∧ (s.regs.get? .x11).isSome ∧
    (s.regs.get? .x12).isSome ∧ (s.regs.get? .x13).isSome ∧
    (s.regs.get? .x14).isSome ∧ (s.regs.get? .x15).isSome ∧
    NativeAccess c p ∧
    Receive.Arguments .linuxRV p port (args s)
      (fun v => (word s (c.physical v)).setWidth 32 |>.zeroExtend 64) q

def physicalWrites (c : Layout) (p : Key) (q : Query) (x : Address) :=
  ∃ v, supplied .linuxRV p q v ∧ c.physical v = x

structure Reply (c : Layout) (p : Key) (env : ShellReceive.Replies) (q : Query)
    (s t : RAMMachine) : Prop where
  registers : ∃ v pc, s.regs.get? .PC = some pc ∧
    t.regs = (put (put (put s .x10 v) .nextPC (pc+4)) .PC (pc+4)).regs ∧
    Returned .linuxRV p env v (fun x => read t (c.physical x))
      (fun x => (mappedBytes (c.snapshot t) x 2).zeroExtend 64) q
  retains : RetainsRAM s t
  outside : ∀ i, (∀ x, physicalWrites c p q x → i ≠ x.toNat) → t.mem[i]? = s.mem[i]?

def engine (c : Layout) (p : Key) (env : ShellReceive.Replies) : Engine RAMMachine where
  pc := fun s => s.regs.get? .PC
  step := advance .receive p
  ready := Ready c p
  reply := fun s port q t => if port = .adapter then ChildRun c p s q t else Reply c p env q s t

def model (c : Layout) : Receive.Model .linuxRV where
  CPU := RAMMachine
  engine := engine c
  loaded := Loaded c
  abi := ABI
  status := fun t => t.regs.get? .x10
  reader := fun t => ⟨fun v => some (word t (c.physical v)),fun v => read t (c.physical v)⟩
  frame := fun p s t => RetainsRAM s t ∧ ∀ x, ¬ c.changed p x →
    t.mem[x.toNat]? = s.mem[x.toNat]?
  plan := Receive.plan .linuxRV

def LinuxExpected := ∀ c, Equal (model c).requirements

end ReceiveProof
end Quic.ShellUDP.Receive.RISCV64
