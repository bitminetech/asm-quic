import Models.RISCV64Resident
import Expected.QuicWakeAtRV
import Expected.QuicLookupRISCV64
import Expected.QuicConnDeadlineBaseline
import Models.QuicConnDeadlineRISCV64

noncomputable section
namespace Quic.ConnDeadline.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Slot.Registered (Obs)
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (inside)
open Quic.HeapFree.RISCV64 (reg mappedRead)
open Quic.StreamLoss.RVBody (executeBody)
open Quic.Lookup (atByte)

abbrev wake := WakeAt.RISCV64.registered

def scratch (r : Register) : Prop := ScratchRegister r ∨ r = .x31

structure Guest where
  d : Data .linuxRV
  s : RAMMachine
  physical : Address → Address
  footprint : Nat → Prop

def mapping (g : Guest) (s : RAMMachine) : LinuxMapping :=
  ⟨mappedRead g.physical s,g.d.w.executable,g.d.w.readable⟩

structure stable (g : Guest) (s : RAMMachine) : Prop where
  regs : ∀ r, ¬ scratch r → r ≠ .x1 → r ≠ .x2 → r ≠ .x9 → r ≠ .x18 → r ≠ .x19 →
    g.s.regs.get? r = s.regs.get? r
  ram : ∀ i, g.footprint i → g.s.mem[i]? = s.mem[i]?
  retains : RetainsRAM g.s s

def canRead (g : Guest) (v : Address) (n : Nat) :=
  n = 8 ∧ v.toNat % 8 = 0 ∧ (g.d.readable v 8 ∨ v = g.d.wake)
def canWrite (g : Guest) (v : Address) :=
  v.toNat % 8 = 0 ∧ (inside g.d.frame v 8 ∨ v = g.d.wake)

def frozen (g : Guest) (i : Nat) :=
  g.footprint i ∨ ∃ v, g.d.frame.Contains v ∧ i = (g.physical v).toNat

def scope (g : Guest) (v : Address) (n : Nat) (op : MemoryAccessType mem_payload) : Prop :=
  match op with
  | .Load .Data => n = 8 ∧ ∃ j, v = g.d.candidate .linuxRV j
  | .InstructionFetch () => ∃ i ∈ WakeAt.RISCV64.offsets,
      (v = atByte g.d.target i ∨ v = atByte g.d.target i + 2) ∧ (n = 2 ∨ n = 4)
  | _ => False

structure Platform (g : Guest) : Prop where
  loans : Loans g.d
  pc : g.s.regs.get? .PC = some g.d.entry
  link : g.s.regs.get? .x1 = some g.d.ret
  sp : g.s.regs.get? .x2 = some (g.d.base+48)
  conn : g.s.regs.get? .x10 = some g.d.conn
  node : g.s.regs.get? .x11 = some g.d.node
  wakePtr : g.s.regs.get? .x12 = some g.d.wake
  saved : ∀ r ∈ [Register.x9,.x18,.x19], ∃ v, g.s.regs.get? r = some v
  image : Loaded g.d (mapping g g.s).byteAt
  timers : g.d.t = g.d.project (fun a => mappedBytes (mapping g g.s) a 8)
  prior : mappedBytes (mapping g g.s) g.d.wake 8 = g.d.prior
  initialized : ∀ i, i < 8 → ∃ b, g.s.mem[(atByte (g.physical g.d.wake) i).toNat]? = some b
  controls : ∀ s, stable g s →
    s.regs.get? .misa = some 0x800000000014112d#64 ∧
    s.regs.get? .senvcfg = some 0#64 ∧ s.regs.get? .menvcfg = some 0#64 ∧
    s.regs.get? .cur_privilege = some .User ∧
    (currentlyEnabled .Ext_M).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zmmul).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  translation : ∀ s, stable g s →
    ∃ status mode, s.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
      (translationMode .User).run s = .ok mode s
  code : ∀ r ∈ g.d.connection :: g.d.header :: g.d.texts, ∀ v, r.Contains v → g.footprint (g.physical v).toNat
  wrapperFetch : ∀ s, stable g s → ∀ off ∈ Linked.offsets .linuxRV,
    InitialFetchGranules (mapping g s) s (atByte g.d.entry off) (halfword off) (halfword (off+2))
  childFetch : ∀ s, stable g s → ∀ off ∈ WakeAt.RISCV64.offsets,
    InitialFetchGranules (mapping g s) s (atByte g.d.target off)
      (WakeAt.RISCV64.imageHalf off) (WakeAt.RISCV64.imageHalf (off+2))
  writeInjective : ∀ v, canWrite g v → ∀ q i, i < 8 →
    g.physical (atByte v i) = g.physical q → atByte v i = q
  writeLinear : ∀ v, canWrite g v → ∀ i, i < 8 →
    g.physical (atByte v i) = atByte (g.physical v) i
  writesApart : ∀ v, canWrite g v → ∀ i, i < 8 →
    ¬ g.footprint (g.physical (atByte v i)).toNat
  loads : ∀ s, stable g s → ∀ v n, canRead g v n →
    OrdinaryRead (mapping g s) s v n (.Load .Data) ∧
    (transform_effective_address (.Virtaddr v) (.Load .Data)).run s = .ok (.Virtaddr v) s ∧
    (split_on_page_boundary v n).run s = .ok (n, 0) s
  stores : ∀ s, stable g s → ∀ v, canWrite g v → OrdinaryWordWrite s v (g.physical v)
  ordinary : ∀ s, stable g s → StableOrdinaryRAM s (mapping g s) (frozen g) (scope g)
  mutableLoad : ∀ s, stable g s → StableOrdinaryRAM s (mapping g s) (fun _ => True)
    (WakeAt.RISCV64.wakeAccess g.d.wake)
  protectedWrite : ∀ s, stable g s → StableWordRAM s (frozen g)

structure Call where
  g : Guest
  grants : Platform g

def advance (d : Data .linuxRV) (s : RAMMachine) : Option RAMMachine := do
  let pc ← s.regs.get? .PC
  let exec := if d.entry.toNat ≤ pc.toNat ∧ pc.toNat < d.entry.toNat+172 then
      executeBody else WakeAt.RISCV64.executeSite
  match (retireFetched exec).run s with
  | .ok true t => some t
  | _ => none

def observe (pc : Address) (i : Nat) (s : RAMMachine) : Obs :=
  let sp := reg s .x2
  match i with
  | 2 => (pc,none,some (sp,8))
  | 4 => (pc,none,some (sp+8,8))
  | 6 => (pc,none,some (sp+16,8))
  | 8 => (pc,none,some (sp+24,8))
  | 16 => (pc,some (reg s .x9+8,8),none)
  | 114 => (pc,some (reg s .x9+72,8),none)
  | 126 => (pc,some (reg s .x18+104,8),none)
  | 142 => (pc,some (reg s .x31+281,8),none)
  | 150 => (pc,none,some (sp+32,8))
  | 160 => (pc,some (sp,8),none)
  | 162 => (pc,some (sp+8,8),none)
  | 164 => (pc,some (sp+16,8),none)
  | 166 => (pc,some (sp+24,8),none)
  | _ => (pc,none,none)

inductive Route (c : Call) : RAMMachine → List Obs → RAMMachine → Prop where
  | done (s) : Route c s [] s
  | one {s t : RAMMachine} {i : Nat}
      (off : i ∈ Linked.offsets .linuxRV)
      (pc : s.regs.get? .PC = some (atByte c.g.d.entry i))
      (ran : (retireFetched executeBody).run s = .ok true t)
      (rd : ∀ a n, (observe (atByte c.g.d.entry i) i s).2.1 = some (a,n) → c.g.d.readable a n)
      (wr : ∀ a n, (observe (atByte c.g.d.entry i) i s).2.2 = some (a,n) → inside c.g.d.frame a n) :
      Route c s [observe (atByte c.g.d.entry i) i s] t
  | child {j : Fin 8} {time prior : Address} {s t : WakeAt.RISCV64.State}
      (run : Invocation wake c.g.d j time prior s t) :
      Route c s.machine (c.g.d.events .linuxRV j time prior) t.machine
  | append {s t u xs ys} (left : Route c s xs t) (right : Route c t ys u) :
      Route c s (xs++ys) u

def ABI (c : Call) (t : RAMMachine) :=
  t.regs.get? .PC = some c.g.d.ret ∧ ∀ r, ¬ scratch r → t.regs.get? r = c.g.s.regs.get? r

def Frame (c : Call) (t : RAMMachine) :=
  ∀ i, (∀ v, c.g.d.writable v → i ≠ (c.g.physical v).toNat) → t.mem[i]? = c.g.s.mem[i]?

def block (a : Args) : Nat → List Obs
  | 0 => [(a.entry+26,none,none),
          (a.entry+30,none,none),
          (a.entry+32,none,none)]
  | 1 => [(a.entry+38,none,none),
          (a.entry+42,none,none),
          (a.entry+46,none,none),
          (a.entry+48,none,none)]
  | 2 => [(a.entry+52,none,none),
          (a.entry+56,none,none),
          (a.entry+60,none,none),
          (a.entry+62,none,none)]
  | 3 => [(a.entry+66,none,none),
          (a.entry+70,none,none),
          (a.entry+74,none,none),
          (a.entry+76,none,none)]
  | 4 => [(a.entry+80,none,none),
          (a.entry+84,none,none),
          (a.entry+88,none,none),
          (a.entry+90,none,none)]
  | 5 => [(a.entry+94,none,none),
          (a.entry+98,none,none),
          (a.entry+100,none,none)]
  | 6 => [(a.entry+104,none,none),
          (a.entry+108,none,none),
          (a.entry+110,none,none)]
  | 7 => [(a.entry+126,some (a.node+104,8),none),
          (a.entry+130,none,none),
          (a.entry+134,none,none),
          (a.entry+138,none,none),
          (a.entry+142,some (a.conn+2328,8),none),
          (a.entry+146,none,none),
          (a.entry+150,none,some (a.base+32,8)),
          (a.entry+152,none,none),
          (a.entry+154,none,none),
          (a.entry+156,none,none)]
  | 8 => [(a.entry+0,none,none),
          (a.entry+2,none,some (a.base,8)),
          (a.entry+4,none,some (a.base+8,8)),
          (a.entry+6,none,some (a.base+16,8)),
          (a.entry+8,none,some (a.base+24,8)),
          (a.entry+10,none,none),
          (a.entry+12,none,none),
          (a.entry+14,none,none),
          (a.entry+16,some (a.conn+8,8),none),
          (a.entry+20,none,none),
          (a.entry+22,none,none)]
  | 9 => [(a.entry+36,none,none)]
  | 10 => [(a.entry+114,some (a.conn+72,8),none),
          (a.entry+118,none,none),
          (a.entry+122,none,none)]
  | 11 => [(a.entry+160,some (a.base,8),none),
          (a.entry+162,some (a.base+8,8),none),
          (a.entry+164,some (a.base+16,8),none),
          (a.entry+166,some (a.base+24,8),none),
          (a.entry+168,none,none),
          (a.entry+170,none,none)]
  | _ => []

def trace (a : Args) (times : List Word) : List Obs :=
  let call := fun (i : Fin 8) time prior =>
    block a i.val ++ a.events .linuxRV i time prior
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

def model : Model .linuxRV where
  State := RAMMachine
  Call := Call
  data := fun c => c.g.d
  initial := fun c => c.g.s
  advance := fun c => advance c.g.d
  stop := fun c t => t.regs.get? .PC = some c.g.d.ret
  status := fun t => t.regs.get? .x10
  read := fun c t => mappedBytes (mapping c.g t) c.g.d.wake 8
  abi := ABI
  frame := Frame
  child := wake
  trace := trace
  checked := fun c t es => Route c c.g.s es t

end Quic.ConnDeadline.RVBody
