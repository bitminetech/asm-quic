import Expected.QuicShellBindRISCV64Engine
import Expected.QuicShellBindNative
import Expected.QuicShellSockaddrRISCV64Baseline
import Expected.QuicShellAddressRISCV64Baseline

noncomputable section
namespace Quic.ShellUDP.Bind.RISCV64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.RISCV64.WordRAM
open Quic.ShellInit.RISCV64 (ReadGrant Holds savedRegs)
open Quic.ShellSockaddr.RISCV64 (read)

namespace BindProof

def bytes := (image .bind .linuxRV).code
def offsets := (image .bind .linuxRV).offsets
def halfword (off : Nat) : BitVec 16 := bytes[off+1]!.toBitVec ++ bytes[off]!.toBitVec

structure Layout where
  mapping : LinuxMapping
  physical : Address → Address
  stack : Address
  protectedRAM : Nat → Prop
  scope : Address → Nat → MemoryAccessType mem_payload → Prop
  encodeScope : Address → Nat → MemoryAccessType mem_payload → Prop

def Layout.cell (c : Layout) (p : Key) (off : Nat) : Region := ⟨c.physical (plus p.arg off),8⟩
def Layout.frame (c : Layout) : Region := ⟨c.stack,160⟩
def Layout.report (c : Layout) (p : Key) : Region := ⟨c.physical p.list,40⟩
def Layout.context (c : Layout) (p : Key) : Region := ⟨c.physical p.arg,176⟩
def Layout.changed (c : Layout) (p : Key) (x : Address) :=
  c.frame.Contains x ∨ (c.report p).Contains x ∨ (c.context p).Contains x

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
  eventsValid : (c.report p).Valid
  apart : (c.report p).Disjoint c.frame
  writable : ∀ v, (c.report p).Contains v → ¬ c.protectedRAM v.toNat
  linear : ∀ i < 40, c.physical (plus p.list i) = plus (c.physical p.list) i
  stackMap : ∀ i < 160, c.physical (plus (p.frame .bind .linuxRV) i) = plus c.stack i

structure Loaded (c : Layout) (l : Load .linuxRV) (p : Key) (s : RAMMachine) : Prop where
  geometry : Geometry .bind .linuxRV p
  linked : Linked .bind l p c.mapping.byteAt
  pc : s.regs.get? .PC = some p.entry
  arg : s.regs.get? .x10 = some p.arg
  input : s.regs.get? .x11 = some p.input
  list : s.regs.get? .x12 = some p.list
  sp : s.regs.get? .x2 = some p.sp
  ret : s.regs.get? .x1 = some p.ret
  defined : ∀ r ∈ savedRegs, ∃ v, s.regs.get? r = some v
  retAligned : Sail.BitVec.access p.ret 0 = 0#1
  misa : s.regs.get? .misa = some 0x800000000014112d#64
  supervisor : s.regs.get? .senvcfg = some 0#64
  machine : s.regs.get? .menvcfg = some 0#64
  privilege : s.regs.get? .cur_privilege = some .User
  alignedCode : ∀ off ∈ offsets, Sail.BitVec.access (plus p.entry off) 0 = 0#1
  platformRAM : ∀ t, Stable c s t → StableOrdinaryRAM t c.mapping c.protectedRAM c.encodeScope
  program : ∀ t, Stable c s t → ∀ off ∈ offsets,
    InitialFetchGranules c.mapping t (plus p.entry off) (halfword off) (highHalf c p off)
  stackValid : c.frame.Valid
  contextValid : (c.context p).Valid
  contextFrame : (c.context p).Disjoint c.frame
  contextReport : (c.context p).Disjoint (c.report p)
  contextMap : ∀ i < 176, c.physical (plus p.arg i) = plus (c.physical p.arg) i
  contextBacking : ∀ x, (c.context p).Contains x → (s.mem[x.toNat]?).isSome ∧ ¬ c.protectedRAM x.toNat
  inputBacking : ∀ v, p.request.Contains v →
    c.protectedRAM (c.physical v).toNat ∧ s.mem[(c.physical v).toNat]? = some (c.mapping.byteAt v)
  inputMap : ∀ i < 32, c.physical (plus p.input i) = plus (c.physical p.input) i
  inputRead : ∀ t, Stable c s t → ∀ i, i+8 ≤ 32 → i%8 = 0 →
    ReadGrant t (plus p.input i) (mappedBytes c.mapping (plus p.input i) 8)
  stackSafe : ∀ x, c.frame.Contains x → ¬ c.protectedRAM x.toNat
  contextWrite : ∀ t, Stable c s t → ∀ i, AlignedWord i →
    OrdinaryWordWrite t (plus p.arg i) (plus (c.physical p.arg) i)
  optWrite : ∀ t, Stable c s t →
    ShellSockaddr.RISCV64.WriteGrant t (optPtr .linuxRV p) (plus c.stack 152) 4
  native : NativeAccess c p
  partBacking : ∀ x, (c.report p).Contains x → (s.mem[x.toNat]?).isSome
  stackBacking : ∀ x, c.frame.Contains x → (s.mem[x.toNat]?).isSome
  partRead : ∀ t, Stable c s t → ∀ off, off+8 ≤ 40 → off%8 = 0 →
    ReadGrant t (plus p.list off) (word t (plus (c.physical p.list) off))
  partWrite : ∀ t, Stable c s t → ∀ i, i+8 ≤ 40 → i%8 = 0 →
    OrdinaryWordWrite t (plus p.list i) (plus (c.physical p.list) i)
  lenWrite : ∀ t, Stable c s t →
    ShellSockaddr.RISCV64.WriteGrant t (lenPtr .linuxRV p) (plus c.stack 144) 4
  childPlatform : ∀ t, Stable c s t →
    StableOrdinaryRAM t (c.snapshot t) c.childProtected c.scope
  encodeLoad : ∀ peer, ∃ l : Load .linuxRV, Binding l p (.encode peer) .encode
  decodeLoad : ∀ f i, ∃ l : Load .linuxRV, Binding l p (.decode f i) .decode
  encodeText : ChildText .linuxRV p .encode (ShellSockaddr.Registered.linkedEntry .linuxRV) ShellSockaddr.RISCV64.bytes.length
  encodeAlign : (ShellSockaddr.Registered.linkedEntry .linuxRV + p.slide).toNat % 4 = 0
  encodeFetch : ∀ t, Stable c s t → ∀ off ∈ ShellSockaddr.RISCV64.offsets,
    let v := plus (ShellSockaddr.Registered.linkedEntry .linuxRV + p.slide) off
    Sail.BitVec.access v 0 = 0#1 ∧ c.encodeScope v 4 (.InstructionFetch ()) ∧
    c.encodeScope v 2 (.InstructionFetch ()) ∧ c.encodeScope (v+2) 2 (.InstructionFetch ()) ∧
    InitialFetchGranules c.mapping t v (ShellSockaddr.RISCV64.halfword off)
      (ShellSockaddr.RISCV64.highHalf c.mapping (ShellSockaddr.Registered.linkedEntry .linuxRV + p.slide) off)
  encodeRead : ∀ t, Stable c s t → ∀ v width, HeapFree.Registered.inside p.request v width →
    (width = 4 ∨ width = 8) → v.toNat % width = 0 →
    c.encodeScope v width (.Load .Data) ∧ OrdinaryRead c.mapping t v width (.Load .Data) ∧
    (transform_effective_address (.Virtaddr v) (.Load .Data)).run t = .ok (.Virtaddr v) t
  encodeWrite : ∀ t, Stable c s t → ∀ u, ProtectedFrame c.protectedRAM t u →
    ∀ i n, 112 ≤ i → i+n ≤ 152 → n ∈ [2,4,8] → i%n = 0 →
    ShellSockaddr.RISCV64.WriteGrant u (plus (p.frame .bind .linuxRV) i) (plus c.stack i) n
  decodeText : ChildText .linuxRV p .decode (ShellAddress.Registered.linkedEntry .linuxRV) ShellAddress.RISCV64.bytes.length
  decodeAlign : (ShellAddress.Registered.linkedEntry .linuxRV + p.slide).toNat % 4 = 0
  decodeFetch : ∀ t, Stable c s t → ∀ off ∈ ShellAddress.RISCV64.offsets,
    let v := plus (ShellAddress.Registered.linkedEntry .linuxRV + p.slide) off
    Sail.BitVec.access v 0 = 0#1 ∧ c.scope v 4 (.InstructionFetch ()) ∧
    c.scope v 2 (.InstructionFetch ()) ∧ c.scope (v+2) 2 (.InstructionFetch ()) ∧
    InitialFetchGranules (c.snapshot t) t v (ShellAddress.RISCV64.halfword off)
      (ShellAddress.RISCV64.highHalf (c.snapshot t) (ShellAddress.Registered.linkedEntry .linuxRV + p.slide) off)
  decodeRead : ∀ t, Stable c s t → ∀ v width, HeapFree.Registered.inside (p.stack .bind .linuxRV) v width →
    (width = 2 ∨ width = 4 ∨ width = 8) → v.toNat % width = 0 →
    (plus (p.frame .bind .linuxRV) 112).toNat ≤ v.toNat →
    c.scope v width (.Load .Data) ∧ OrdinaryRead (c.snapshot t) t v width (.Load .Data) ∧
    (transform_effective_address (.Virtaddr v) (.Load .Data)).run t = .ok (.Virtaddr v) t
  publishWrite : ∀ t, Stable c s t → ∀ u, ProtectedFrame c.childProtected t u →
    ∀ i n, i+n ≤ 176 → n ∈ [4,8] → i%n = 0 →
    ShellSockaddr.RISCV64.WriteGrant u (plus p.arg i) (plus (c.physical p.arg) i) n
  decodeWrite : ∀ t, Stable c s t → ∀ u, ProtectedFrame c.childProtected t u →
    ∀ i n, i+n ≤ 40 → n ∈ [4,8] → i%n = 0 →
    ShellSockaddr.RISCV64.WriteGrant u (plus p.list i) (plus (c.physical p.list) i) n
  mode : ∀ t, Stable c s t → ∃ m, (translationMode .User).run t = .ok m t
  mstatus : ∃ m, s.regs.get? .mstatus = some m ∧ _get_Mstatus_MPRV m = 0#1
  contextRead : ∀ t, Stable c s t → ∀ off, AlignedWord off →
    ReadGrant t (plus p.arg off) (word t (plus (c.physical p.arg) off))
  save : ∀ t, Stable c s t → ∀ i, i+8 ≤ 160 → i%8 = 0 →
    OrdinaryWordWrite t (plus (p.frame .bind .linuxRV) i) (plus c.stack i)
  restore : ∀ t, Stable c s t → ∀ i, i+8 ≤ 160 → i%8 = 0 →
    ∀ v, Holds t (plus c.stack i) v → ReadGrant t (plus (p.frame .bind .linuxRV) i) v

def ABI (s t : RAMMachine) :=
  t.regs.get? .PC = s.regs.get? .x1 ∧
  ∀ r ∉ [Register.PC,.nextPC,.x1,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x28,.x29,.x30,.x31],
    t.regs.get? r = s.regs.get? r

def args (s : RAMMachine) : Bind.Args :=
  ⟨(s.regs.get? .x17).getD 0,(s.regs.get? .x10).getD 0,(s.regs.get? .x11).getD 0,
    (s.regs.get? .x12).getD 0,(s.regs.get? .x13).getD 0,(s.regs.get? .x14).getD 0⟩


def encoder (c : Layout) (p : Key) (s : RAMMachine) (peer : ShellSend.Peer) :
    ShellSockaddr.RISCV64.Context where
  entry := s
  base := ShellSockaddr.Registered.linkedEntry .linuxRV + p.slide
  buffers := encodeBuffers .linuxRV p
  stack := p.frame .bind .linuxRV
  target := resume .linuxRV p (.encode peer)
  mapping := c.mapping
  footprint := c.protectedRAM
  scope := c.encodeScope
  physicalOutput := plus c.stack 112
  physicalLength := plus c.stack 144

def decoder (c : Layout) (p : Key) (s : RAMMachine) (f : ShellSockaddr.Family) (i : Option Nat)
    (platform : StableOrdinaryRAM s (c.snapshot s) c.childProtected c.scope) :
    ShellAddress.RISCV64.Context where
  entry := s
  base := ShellAddress.Registered.linkedEntry .linuxRV + p.slide
  buffers := decodeBuffers .linuxRV p i
  stack := p.frame .bind .linuxRV
  target := resume .linuxRV p (.decode f i)
  mapping := c.snapshot s
  footprint := c.childProtected
  scope := c.scope
  platform := platform
  physicalOutput := match i with
    | some n => plus (c.physical p.arg) (16+40*n) + 8
    | none => c.physical p.list + 8

def Admitted (c : Layout) (p : Key) (s : RAMMachine) : Child → Query → Prop
  | .encode, .encode peer => ∃ l, Binding l p (.encode peer) .encode ∧
      ShellSockaddr.RISCV64.Admitted l ⟨encoder c p s peer,peer.family⟩
  | .decode, .decode f i => ∃ l platform, Binding l p (.decode f i) .decode ∧
      ShellAddress.RISCV64.Admitted l ⟨decoder c p s f i platform,f⟩
  | _, _ => False

def ChildRun (c : Layout) (p : Key) (s : RAMMachine) (fn : Child) (q : Query) (t : RAMMachine) :=
  match fn,q with
  | .encode, .encode peer => ∃ l es, Binding l p q .encode ∧
      ShellSockaddr.RISCV64.registered.Complete l ⟨encoder c p s peer,peer.family⟩ es t
  | .decode, .decode f i => ∃ l platform es, Binding l p q .decode ∧
      ShellAddress.RISCV64.registered.Complete l ⟨decoder c p s f i platform,f⟩ es t
  | _, _ => False

def Defined (s : RAMMachine) (q : Query) : Prop :=
  (s.regs.get? .x17).isSome ∧ (s.regs.get? .x10).isSome ∧
    match q with
    | .provider (.close _) => True
    | .provider (.option ..) =>
      (s.regs.get? .x11).isSome ∧ (s.regs.get? .x12).isSome ∧
      (s.regs.get? .x13).isSome ∧ (s.regs.get? .x14).isSome
    | _ => (s.regs.get? .x11).isSome ∧ (s.regs.get? .x12).isSome

def Ready (c : Layout) (p : Key) (s : RAMMachine) (port : Port) (q : Query) : Prop :=
  match port with
  | .child fn => Admitted c p s fn q
  | .api _ => False
  | .kernel =>
    (transfer .linuxRV q).dest = port ∧ s.regs.get? .cur_privilege = some .User ∧
    s.regs.get? .PC = some (plus p.entry (transfer .linuxRV q).off) ∧
    s.regs.get? .x2 = some (p.frame .bind .linuxRV) ∧
    Defined s q ∧ NativeAccess c p ∧
    Arguments .linuxRV p port (args s) (fun x => read s (c.physical x))
      (fun v => (mappedBytes (c.snapshot s) v 4).zeroExtend 64) q

def physicalWrites (c : Layout) (p : Key) (q : Query) (x : Address) :=
  ∃ v, supplied .linuxRV p q v ∧ c.physical v = x

structure Reply (c : Layout) (p : Key) (env : ShellBind.Replies) (q : Query)
    (s t : RAMMachine) : Prop where
  registers : ∃ v pc, s.regs.get? .PC = some pc ∧
    t.regs = (put (put (put s .x10 v) .nextPC (pc+4)) .PC (pc+4)).regs ∧
    Returned .linuxRV p env v (fun x => read t (c.physical x))
      (fun x => (mappedBytes (c.snapshot t) x 2).zeroExtend 64)
      (fun x => (mappedBytes (c.snapshot t) x 4).zeroExtend 64) q
  retains : RetainsRAM s t
  outside : ∀ i, (∀ x, physicalWrites c p q x → i ≠ x.toNat) → t.mem[i]? = s.mem[i]?

def engine (c : Layout) (p : Key) (env : ShellBind.Replies) : Engine RAMMachine where
  pc := fun s => s.regs.get? .PC
  step := advance .bind p
  ready := Ready c p
  reply := fun s port q t => match port with
    | .child fn => ChildRun c p s fn q t
    | _ => Reply c p env q s t

def model (c : Layout) : Bind.Model .linuxRV where
  CPU := RAMMachine
  engine := engine c
  loaded := Loaded c
  abi := ABI
  status := fun t => t.regs.get? .x10
  reader := fun t => ⟨fun v => some (word t (c.physical v)),fun v => read t (c.physical v)⟩
  frame := fun p s t => RetainsRAM s t ∧ ∀ x, ¬ c.changed p x →
    t.mem[x.toNat]? = s.mem[x.toNat]?
  plan := Bind.plan .linuxRV

def LinuxExpected := ∀ c, Equal (model c).requirements

end BindProof
end Quic.ShellUDP.Bind.RISCV64
