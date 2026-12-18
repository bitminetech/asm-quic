import Expected.QuicV3Baseline
import Expected.QuicLookupARM64
import Models.QuicV3ARM64

namespace Quic.V3.ARM64
open Arm64
open Quic.Slot.Registered (Obs)
open Quic.Baseline (Region Address)
open Quic.HeapAlloc.Registered (inside)
open Quic.Lookup (atByte)
open Quic.Lookup.ARM64 (header reg)
abbrev OS := Lookup.ARM64.OS

structure Call (os : OS) where
  d : Data os.profile
  s : State
  loaded : Loaded d s.mem.read8 s.mem.read64
  code : HasImage d.a.entry s.mem
  pc : s.pc = d.a.entry
  live : s.status = .Running
  sp : s.sp = d.a.sp
  packet : reg s 0 = d.a.packet
  bounds : reg s 1 = d.a.bounds
  output : reg s 2 = d.a.output
  link : reg s 30 = d.a.ret
  read : ∀ v n, CanRead os.profile d.a v n → s.mem.canRead v n = true
  write : ∀ v n, CanWrite d.a v n → s.mem.canWrite v n = true

def observe (s : State) (i : Instr) : Obs := (s.pc,
    match i with
    | .ldr _ .X64 _ _ (.Offset r off) => some (s.readReg64 r+off,8)
    | .ldr _ .B8 _ _ (.RegOffset r j .UXTX 0) => some (s.readReg64 r + s.readReg64 j,1)
    | _ => none,
    match i with
    | .str .X64 _ (.Offset r off) => some (s.readReg64 r+off,8)
    | _ => none)

def advance (base : Address) (s : State) : Option State :=
  if s.status = .Running then
    ((program base).fetchMem s.mem s.pc).map ((program base).evalInst · s)
  else none

variable {os : OS}

inductive Route (c : Call os) : State → List Obs → State → Prop where
  | done (s) : Route c s [] s
  | one {s : State} {i : Instr}
      (pc : (c.d.a.code os.profile).Contains s.pc)
      (live : s.status = .Running)
      (loaded : (program c.d.a.entry).fetchMem s.mem s.pc = some i)
      (rd : ∀ a w, (observe s i).2.1 = some (a,w) → CanRead os.profile c.d.a a w)
      (wr : ∀ a w, (observe s i).2.2 = some (a,w) → CanWrite c.d.a a w) :
      Route c s [observe s i] ((program c.d.a.entry).evalInst i s)
  | append {s t u xs ys} (left : Route c s xs t) (right : Route c t ys u) :
      Route c s (xs++ys) u

/-- Include the thread register and floating-point status for nested callers. -/
def ambient (s : State) := (s.vregs, s.tpidrEl0, s.fpsr, s.regs.read 31)

def ABI (c : Call os) (t : State) :=
  t.status = .Running ∧ t.pc = c.d.a.ret ∧ t.sp = c.s.sp ∧ ambient t = ambient c.s ∧
  ∀ i : BitVec 5, 18 ≤ i.toNat → i.toNat < 31 → t.regs.read i = c.s.regs.read i

def Frame (c : Call os) (t : State) :=
  (∀ x, ¬ c.d.a.result.Contains x →
    t.mem.read8 x = c.s.mem.read8 x) ∧ (∀ x, t.mem.perm x = c.s.mem.perm x) ∧
  ∀ x n, c.s.mem.canRead x n = true → t.mem.canRead x n = true

def model (os : OS) : Model os.profile where
  State := State
  Call := Call os
  data := fun c => c.d
  initial := fun c => c.s
  advance := fun c => advance c.d.a.entry
  stop := fun c t => t.pc = c.d.a.ret
  status := fun t => some (reg t 0)
  read := fun _ t => t.mem.read8
  word := fun _ t => t.mem.read64
  abi := ABI
  frame := Frame
  route := Route

end Quic.V3.ARM64
