import Expected.QuicStateSizeContract
import Expected.QuicLayoutX86
import Expected.QuicStreamDropRxX86

namespace Quic.StateSize.X86_64
open X86 Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.Layout.Registered (Observation)
open Quic.Layout.X86_64 (OS byteAt nonvolatile ambient)
open Quic.StateSize.Registered hiding Operand
open Quic.StreamDropRx.Registered (readsImage)
open Quic.HeapFree.X86_64 (addr)
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

def decode : List UInt8 → Option Instr
  | 0x53 :: _ => some ⟨.push .q (.reg .rbx), 1⟩
  | 0x55 :: _ => some ⟨.push .q (.reg .rbp), 1⟩
  | 0x41 :: 0x54 :: _ => some ⟨.push .q (.reg .r12), 2⟩
  | 0x41 :: 0x55 :: _ => some ⟨.push .q (.reg .r13), 2⟩
  | 0x41 :: 0x56 :: _ => some ⟨.push .q (.reg .r14), 2⟩
  | 0x41 :: 0x57 :: _ => some ⟨.push .q (.reg .r15), 2⟩
  | 0x48 :: 0x83 :: 0xec :: 0x58 :: _ => some ⟨.bin .sub .q (.reg .rsp) (.imm 88), 4⟩
  | 0x48 :: 0x89 :: 0xf3 :: _ => some ⟨.mov .q (.reg .rbx) (.reg .rsi), 3⟩
  | 0x48 :: 0x8d :: 0x74 :: 0x24 :: 0x20 :: _ => some ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩
  | 0x48 :: 0x8d :: 0x54 :: 0x24 :: 0x30 :: _ => some ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩
  | 0x48 :: 0xc7 :: 0x06 :: 0xc0 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.mem {base := some .rsi}) (.imm 192), 7⟩
  | 0x48 :: 0xc7 :: 0x46 :: 0x08 :: 0x20 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.mem {base := some .rsi, disp := 8}) (.imm 32), 8⟩
  | 0xe8 :: a :: b :: c :: d :: _ =>
    some ⟨.call (.rel (d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec).toInt), 5⟩
  | 0x48 :: 0x85 :: 0xc0 :: _ => some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  | 0x75 :: 0x08 :: _ => some ⟨.jcc .ne 8, 2⟩
  | 0x48 :: 0x8b :: 0x4c :: 0x24 :: 0x30 :: _ => some ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 48}), 5⟩
  | 0x48 :: 0x89 :: 0x0b :: _ => some ⟨.mov .q (.mem {base := some .rbx}) (.reg .rcx), 3⟩
  | 0x48 :: 0x83 :: 0xc4 :: 0x58 :: _ => some ⟨.bin .add .q (.reg .rsp) (.imm 88), 4⟩
  | 0x41 :: 0x5f :: _ => some ⟨.pop .q (.reg .r15), 2⟩
  | 0x41 :: 0x5e :: _ => some ⟨.pop .q (.reg .r14), 2⟩
  | 0x41 :: 0x5d :: _ => some ⟨.pop .q (.reg .r13), 2⟩
  | 0x41 :: 0x5c :: _ => some ⟨.pop .q (.reg .r12), 2⟩
  | 0x5d :: _ => some ⟨.pop .q (.reg .rbp), 1⟩
  | 0x5b :: _ => some ⟨.pop .q (.reg .rbx), 1⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

def width (off : Nat) : Nat :=
  (((x86Sites ++ [x86Image.length]).find? (off < ·)).getD off) - off

def fetch (base : Address) (off : Nat) (s : Cpu) : Option Instr :=
  decode <| (List.range (width off)).map (fun i => UInt8.ofBitVec (s.mem.read (addr base (off + i))))


def observe (s : Cpu) (i : Instr) : Observation :=
  let next := s.rip + BitVec.ofNat 64 i.len
  ⟨s.rip,[⟨.fetch,s.rip,i.len⟩],
    match i.op with
    | .mov width _ (.mem ea) => [⟨.read,ea.addr s next,width.bytes⟩]
    | .pop .q _ | .ret => [⟨.read,s.regs.rsp,8⟩]
    | _ => [],
    match i.op with
    | .mov width (.mem ea) _ => [⟨.write,ea.addr s next,width.bytes⟩]
    | .push .q _ | .call _ => [⟨.write,s.regs.rsp-8,8⟩]
    | _ => []⟩

inductive Fetched (b : Address) : Cpu → List Observation → Cpu → Prop where
  | done (s : Cpu) : Fetched b s [] s
  | next {s t : Cpu} {i : Instr} {tr : List Observation}
      (live : s.ms = none) (site : (s.rip-b).toNat ∈ x86Sites)
      (loaded : fetch b (s.rip-b).toNat s = some i)
      (tail : Fetched b (step i s) tr t) : Fetched b s (observe s i :: tr) t

def Segment (b : Address) (s : Cpu) (dest : Address) (tr : List Observation) (t : Cpu) :=
  Fetched b s tr t ∧ t.rip = dest ∧ ∀ o ∈ tr, o.pc ≠ dest

structure Invocation (os : OS) where
  cpu : Cpu
  child : Load os.profile
  readable : Address → Prop
  writable : Address → Prop
  executable : Address → Prop

def work (s : Cpu) := s.regs.rsp - 144
def buffers {os : OS} (l : Load os.profile) (a : Invocation os) : Buffers :=
  let s := a.cpu
  ⟨l.actualEntry,a.child.actualEntry,s.regs.rdi,s.regs.rsi,s.regs.rsp,s.mem.readSize .q s.regs.rsp⟩

structure Entry (os : OS) (l : Load os.profile) (a : Invocation os) : Prop where
  geometry : Geometry os.profile (buffers l a)
  dispatch : Bound l a.child a.cpu.mem.read a.cpu.regs.r11
  ret : a.cpu.mem.readSize .q a.cpu.regs.rsp = resume l
  pc : a.cpu.rip = l.actualEntry
  live : a.cpu.ms = none
  df : a.cpu.flags.df = false
  image : readsImage a.cpu.mem.read l.actualEntry x86Image
  layout : readsImage a.cpu.mem.read a.child.actualEntry Quic.Layout.Registered.x86Image
  setup : Quic.Layout.Registered.LinkedCall os.profile a.child a.cpu.mem.read
    (fun address n => ∀ i, i < n → a.executable (address + BitVec.ofNat 64 i))
    ⟨work a.cpu + 56,32⟩
  callerApart : ∀ r ∈ [(buffers l a).stack os.profile,(buffers l a).output],
    r.Disjoint (callerRegion l)
  canonical : ∀ r ∈ [(buffers l a).input,(buffers l a).output,(buffers l a).stack os.profile,
      (buffers l a).code os.profile,(buffers l a).child os.profile,callerRegion l],
    ∀ v, r.Contains v → X86.canonical v = true
  executable : ∀ r ∈ [(buffers l a).code os.profile,(buffers l a).child os.profile,callerRegion l],
    ∀ v, r.Contains v → a.executable v
  read : ∀ r ∈ [(buffers l a).input,(buffers l a).stack os.profile], ∀ v, r.Contains v → a.readable v
  write : ∀ r ∈ [(buffers l a).output,(buffers l a).scratch os.profile], ∀ v, r.Contains v → a.writable v

def savedFrame (s t : Cpu) : Prop :=
  t.rip = s.mem.readSize .q s.regs.rsp ∧ t.regs.rsp = s.regs.rsp+8 ∧ t.ms = none ∧
    nonvolatile t = nonvolatile s ∧ ambient t = ambient s

def prePlan : List Site :=
  [⟨0, 1, .stack true 136 8⟩,
    ⟨1, 1, .stack true 128 8⟩,
    ⟨2, 2, .stack true 120 8⟩,
    ⟨4, 2, .stack true 112 8⟩,
    ⟨6, 2, .stack true 104 8⟩,
    ⟨8, 2, .stack true 96 8⟩,
    ⟨10, 4, .none⟩,
    ⟨14, 3, .none⟩,
    ⟨17, 5, .none⟩,
    ⟨22, 5, .none⟩,
    ⟨27, 7, .stack true 40 8⟩,
    ⟨34, 8, .stack true 48 8⟩,
    ⟨42, 5, .stack true 0 8⟩]

def postPlan (ok : Bool) : List Site :=
  [⟨47, 3, .none⟩,
    ⟨50, 2, .none⟩] ++
  (if ok then [⟨52, 5, .stack false 56 8⟩,
    ⟨57, 3, .output⟩] else []) ++
  [⟨60, 4, .none⟩,
    ⟨64, 2, .stack false 96 8⟩,
    ⟨66, 2, .stack false 104 8⟩,
    ⟨68, 2, .stack false 112 8⟩,
    ⟨70, 2, .stack false 120 8⟩,
    ⟨72, 1, .stack false 128 8⟩,
    ⟨73, 1, .stack false 136 8⟩,
    ⟨74, 1, .stack false 144 8⟩]

def registered (os : OS) : Model os.profile where
  child := Quic.Layout.X86_64.registered os
  Initial := Invocation os
  Final := Cpu
  entry := Entry os
  callee := Invocation.child
  buffers := buffers
  config := fun a => byteAt a.cpu a.cpu.regs.rdi
  before := fun a v => some (UInt8.ofBitVec (a.cpu.mem.read v))
  after := fun t v => some (UInt8.ofBitVec (t.mem.read v))
  code := prePlan
  finish := postPlan
  enter := fun l a => Segment l.actualEntry a.cpu a.child.actualEntry
  leave := fun l _ s => Segment l.actualEntry s (resume l)
  result := fun t => some t.regs.rax
  abi := fun _ a t => savedFrame a.cpu t

def LinuxExpected : Prop := Equal (registered .linux).claim
def MacosExpected : Prop := Equal (registered .macos).claim
def WindowsExpected : Prop := Equal (registered .windows).claim


end Quic.StateSize.X86_64
