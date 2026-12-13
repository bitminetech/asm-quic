import Models.QuicRecvPNX86Decode
import Models.QuicRangeInsertX86_64
import Models.QuicRangeRemoveX86_64
import Expected.QuicRecvPNBaseline

namespace Quic.RecvPN.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Profile Load)
open Linked (addr retPC)

inductive OS where
  | linux | macos | windows

def OS.profile : OS → Profile
  | .linux => .linuxX86
  | .macos => .macosX86
  | .windows => .windowsX86

def liveBytes (m : Mem) (a : Address) (n : Nat) : List UInt8 :=
  (List.range n).map (fun i => UInt8.ofBitVec (m.read (addr a i)))

def fetchReceiver (base : Address) (s : Cpu) : Option Instr :=
  match receiverEncodings.find? (fun row => row.1 == (s.rip - base).toNat) with
  | none => none
  | some (_, bytes, inst) =>
    if liveBytes s.mem s.rip inst.len == bytes then some inst else none

def fetchLeafAt (base : Address) (code : Linked.Code) (decode : List UInt8 → Option Instr)
    (s : Cpu) : Option Instr :=
  let offset := (s.rip - base).toNat
  match code.starts.dropWhile (· != offset) with
  | [] => none
  | _ :: tail =>
    let extent := tail.head?.getD code.bytes.length - offset
    decode (liveBytes s.mem s.rip extent)

def fetch {p : Profile} (l : Load p) (s : Cpu) : Option Instr :=
  (fetchReceiver l.actualEntry s).orElse fun _ =>
    (fetchLeafAt (Linked.insertEntry l) (Linked.insertCode p)
        Quic.RangeInsert.X86_64.decode s).orElse fun _ =>
      fetchLeafAt (Linked.removeEntry l) (Linked.removeCode p) Quic.RangeRemove.X86_64.decode s

def observe (inst : Instr) (s : Cpu) : Access :=
  let next := addr s.rip inst.len
  let event := Access.mk s.rip s.rip inst.len
  match inst.op with
  | .push .q _ | .call _ => event none (some (s.regs.rsp - 8, 8))
  | .pop .q _ | .ret => event (some (s.regs.rsp, 8)) none
  | .mov .q _ (.mem ea) | .bin _ .q _ (.mem ea) | .bin .cmp .q (.mem ea) _ =>
    event (some (ea.addr s next, 8)) none
  | .mov .q (.mem ea) _ => event none (some (ea.addr s next, 8))
  | .un .inc .q (.mem ea) => event (some (ea.addr s next, 8)) (some (ea.addr s next, 8))
  | _ => event none none

def callsAt {p : Profile} (l : Load p) (inst : Instr) (s t : Cpu) : List Call :=
  match inst.op with
  | .call _ =>
    let space := t.regs.rdi
    let idx := t.regs.rsi
    let insert := t.rip == Linked.insertEntry l
    let pn := if insert then t.regs.rdx else 0
    [⟨if insert then .insert else .remove, t.rip, s.rip, t.mem.readSize .q t.regs.rsp,
      t.regs.rsp, space, idx, pn, (t.mem.readSize .q (addr space countOffset)).toNat,
      (t.mem.readSize .q idx).toNat, if insert then (t.mem.readSize .q pn).toNat else 0⟩]
  | _ => []

inductive Executes {p : Profile} (l : Load p) : Cpu → List Access → List Call → Cpu → Prop where
  | done (s : Cpu) (returned : s.rip = retPC l) : Executes l s [] [] s
  | next {s t : Cpu} {inst : Instr} {es : List Access} {cs : List Call}
      (live : s.ms = none) (notReturned : s.rip ≠ retPC l)
      (loaded : fetch l s = some inst)
      (tail : Executes l (step inst s) es cs t) :
      Executes l s (observe inst s :: es) (callsAt l inst s (step inst s) ++ cs) t

def HasImage (m : Mem) (base : Address) (bytes : List UInt8) : Prop :=
  ∀ i < bytes.length, m.read (addr base i) = bytes[i]!.toBitVec

structure Guest where
  machine : Cpu
  layout : Layout
  outside : List (Region × Bool)

def entryBytes (s : Guest) (a : Nat) : UInt8 := UInt8.ofBitVec (s.machine.mem.read (BitVec.ofNat 64 a))

structure Loaded (os : OS) (l : Load os.profile) (s : Guest) : Prop where
  identity : Linked.identity l
  geom : Geometry l s.layout s.machine.regs.rsp
  borrow : Borrowed l s.layout s.machine.regs.rsp s.outside
  valid : ValidInput (entryBytes s) s.layout.space.base.toNat s.layout.packet.base.toNat
  stateArg : s.machine.regs.rdi = s.layout.space.base
  pnArg : s.machine.regs.rsi = s.layout.packet.base
  seenArg : s.machine.regs.rdx = s.layout.seen.base
  start : s.machine.rip = l.actualEntry
  link : s.machine.mem.readSize .q s.machine.regs.rsp = retPC l
  running : s.machine.ms = none
  recvText : HasImage s.machine.mem l.actualEntry (Linked.recvCode os.profile).bytes
  insertText : HasImage s.machine.mem (Linked.insertEntry l) (Linked.insertCode os.profile).bytes
  removeText : HasImage s.machine.mem (Linked.removeEntry l) (Linked.removeCode os.profile).bytes
  callerText : HasImage s.machine.mem (Linked.callerStart l) (Linked.callerCode os.profile)
  canonicalMemory : ∀ r ∈ [s.layout.spaceRegion, s.layout.packetRegion, s.layout.seenRegion,
      stackRegion os.profile s.machine.regs.rsp, callerRegion l] ++ codeRegions l,
      ∀ a, r.Contains a → canonical a = true
  canonicalReturn : canonical (retPC l) = true

def preserved (s t : Cpu) : Prop :=
  (∀ r ∈ [GPR.rbx, .rbp, .r12, .r13, .r14, .r15], t.regs.get r = s.regs.get r) ∧
  t.flags.df = s.flags.df ∧
  { t with regs := s.regs, rip := s.rip, flags := s.flags, mem := s.mem, oracle := s.oracle } = s

def model (os : OS) : Model os.profile where
  State := Guest
  layout := Guest.layout
  outside := Guest.outside
  stack := fun s => s.machine.regs.rsp
  byte := fun s => s.machine.mem.read
  status := fun s => s.machine.regs.rax
  entry := Loaded os
  run := fun l s es cs t => t.layout = s.layout ∧ t.outside = s.outside ∧
    Executes l s.machine es cs t.machine
  abi := fun l s t => t.machine.rip = retPC l ∧ t.machine.ms = none ∧
    t.machine.regs.rsp = s.machine.regs.rsp + 8 ∧ preserved s.machine t.machine
  stable := fun s t => t.machine.oracle.bits = s.machine.oracle.bits

end Quic.RecvPN.X86_64
