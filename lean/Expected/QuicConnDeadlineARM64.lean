import Expected.QuicWakeAtARM64
import Expected.QuicConnDeadlineBaseline
import Expected.QuicLookupARM64
import Models.QuicConnDeadlineARM64

namespace Quic.ConnDeadline.ARM64
open Arm64
open Quic.Slot.Registered (Obs)
open Quic.Baseline (Region Address)
open Quic.HeapAlloc.Registered (inside)
open Quic.Lookup (atByte)
open Quic.Lookup.ARM64 (reg)
abbrev OS := WakeAt.ARM64.OS
abbrev wake (os : OS) := WakeAt.ARM64.registered os

structure Call (os : OS) where
  d : Data os.profile
  s : State
  loans : Loans d
  loaded : Loaded d s.mem.read8
  code : HasImage d.entry s.mem
  child : WakeAt.ARM64.HasImage d.target s.mem
  exec : ∀ v n, inside d.code v n → s.mem.canExec v n = true
  pc : s.pc = d.entry
  live : s.status = .Running
  sp : s.sp = d.base + 64
  conn : reg s 0 = d.conn
  node : reg s 1 = d.node
  wakePtr : reg s 2 = d.wake
  link : reg s 30 = d.ret
  timers : d.t = d.project s.mem.read64
  prior : s.mem.read64 d.wake = d.prior
  read : ∀ a w, d.readable a w ∨ inside d.output a w → s.mem.canRead a w = true
  write : ∀ a w, inside d.frame a w ∨ inside d.output a w → s.mem.canWrite a w = true

def observe (s : State) (i : Instr) : Obs := (s.pc,
    match i with
    | .ldr _ .X64 _ _ (.Offset r off) => some (s.readReg64 r+off,8)
    | .ldp .W64 _ _ _ (.Offset r off) => some (s.readReg64 r+off,16)
    | .ldp .W64 _ _ _ (.PostIndex .sp _) => some (s.sp,16)
    | _ => none,
    match i with
    | .str .X64 _ (.Offset r off) => some (s.readReg64 r+off,8)
    | .stp .W64 _ _ (.Offset r off) => some (s.readReg64 r+off,16)
    | .stp .W64 _ _ (.PreIndex .sp off) => some (s.sp+off,16)
    | _ => none)

abbrev advance := Lookup.ARM64.advance

variable {os : OS}

inductive Route (c : Call os) : State → List Obs → State → Prop where
  | done (s) : Route c s [] s
  | one {s : State} {i : Instr}
      (pc : c.d.code.Contains s.pc)
      (live : s.status = .Running)
      (loaded : (program c.d.entry).fetchMem s.mem s.pc = some i)
      (rd : ∀ a w, (observe s i).2.1 = some (a,w) → c.d.readable a w)
      (wr : ∀ a w, (observe s i).2.2 = some (a,w) → inside c.d.frame a w) :
      Route c s [observe s i] ((program c.d.entry).evalInst i s)
  | child {j : Fin 8} {time prior : Address} {s t : State}
      (run : Invocation (wake os) c.d j time prior s t) :
      Route c s (c.d.events os.profile j time prior) t
  | append {s t u xs ys} (left : Route c s xs t) (right : Route c t ys u) :
      Route c s (xs++ys) u

def ABI (c : Call os) (t : State) :=
  t.status = .Running ∧ t.pc = c.d.ret ∧ t.sp = c.s.sp ∧ t.vregs = c.s.vregs ∧
  ∀ i : BitVec 5, 18 ≤ i.toNat → t.regs.read i = c.s.regs.read i

def Frame (c : Call os) (t : State) :=
  (∀ x, ¬ c.d.writable x →
    t.mem.read8 x = c.s.mem.read8 x) ∧ ∀ x, t.mem.perm x = c.s.mem.perm x

def block (a : Args) : Nat → List Obs
  | 0 => [(a.entry+40,none,none),
          (a.entry+44,none,none),
          (a.entry+48,none,none)]
  | 1 => [(a.entry+56,none,none),
          (a.entry+60,none,none),
          (a.entry+64,none,none)]
  | 2 => [(a.entry+68,none,none),
          (a.entry+72,none,none),
          (a.entry+76,none,none)]
  | 3 => [(a.entry+80,none,none),
          (a.entry+84,none,none),
          (a.entry+88,none,none)]
  | 4 => [(a.entry+92,none,none),
          (a.entry+96,none,none),
          (a.entry+100,none,none)]
  | 5 => [(a.entry+104,none,none),
          (a.entry+108,none,none),
          (a.entry+112,none,none)]
  | 6 => [(a.entry+116,none,none),
          (a.entry+120,none,none),
          (a.entry+124,none,none)]
  | 7 => [(a.entry+140,some (a.node+104,8),none),
          (a.entry+144,none,none),
          (a.entry+148,none,none),
          (a.entry+152,some (a.conn+2328,8),none),
          (a.entry+156,none,none),
          (a.entry+160,none,some (a.base+48,8)),
          (a.entry+164,none,none),
          (a.entry+168,none,none),
          (a.entry+172,none,none)]
  | 8 => [(a.entry+0,none,some (a.base,16)),
          (a.entry+4,none,none),
          (a.entry+8,none,some (a.base+16,16)),
          (a.entry+12,none,some (a.base+32,16)),
          (a.entry+16,none,none),
          (a.entry+20,none,none),
          (a.entry+24,none,none),
          (a.entry+28,some (a.conn+8,8),none),
          (a.entry+32,none,none),
          (a.entry+36,none,none)]
  | 9 => [(a.entry+52,none,none)]
  | 10 => [(a.entry+128,some (a.conn+72,8),none),
          (a.entry+132,none,none),
          (a.entry+136,none,none)]
  | 11 => [(a.entry+176,some (a.base+32,16),none),
          (a.entry+180,some (a.base+16,16),none),
          (a.entry+184,some (a.base,16),none),
          (a.entry+188,none,none)]
  | _ => []

def trace (os : OS) (a : Args) (times : List Word) : List Obs :=
  let call := fun (i : Fin 8) time prior =>
    block a i.val ++ a.events os.profile i time prior
  block a 8 ++ (match times with
    | [now] => call 0 now a.prior ++ block a 9
    | loss::idle::close::ping::prev::ack::rest =>
      let b := WakeAt.deadline loss a.prior
      let c := WakeAt.deadline idle b
      let d := WakeAt.deadline close c
      let e := WakeAt.deadline ping d
      let f := WakeAt.deadline prev e
      call 1 loss a.prior ++ call 2 idle b ++ call 3 close c ++ call 4 ping d ++
        call 5 prev e ++ call 6 ack f ++ block a 10 ++
        (match rest with
         | [hs] => call 7 hs (WakeAt.deadline ack f)
         | _ => [])
    | _ => []) ++ block a 11

def model (os : OS) : Model os.profile where
  State := State
  Call := Call os
  data := Call.d
  initial := Call.s
  advance := fun _ => advance
  stop := fun c t => t.pc = c.d.ret
  status := fun t => some (reg t 0)
  read := fun c t => t.mem.read64 c.d.wake
  abi := ABI
  frame := Frame
  child := wake os
  trace := trace os
  checked := fun c t es => Route c c.s es t

end Quic.ConnDeadline.ARM64
