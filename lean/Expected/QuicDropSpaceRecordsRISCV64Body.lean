import Expected.QuicDropSpaceRecordsRISCV64World
import Expected.QuicRecordAtRVBaseline
import Expected.QuicSpaceRV
import Expected.QuicRingTidyRVTrace

noncomputable section
namespace Quic.DropSpaceRecords.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Vget (TraceEvent relativeAddress)
open Quic.Put24.Contract (Load)
open Registered (Public Input Loan Buffers Loaded Valid Mirrors Fits)
set_option maxRecDepth 50000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

def spot (g : Guest) (i : Nat) := relativeAddress g.base i
def At (g : Guest) (m : RAMMachine) (i : Nat) := m.regs.get? .PC = some (spot g i)

def accessAt (s : RAMMachine) (off : Nat) : Option (Option (Address × Nat) × Option (Address × Nat)) := do
  match off with
  | 30 => pure (some (← s.regs.get? .x11,8),none)
  | 34 => pure (some ((← s.regs.get? .x11)+8,8),none)
  | 44 | 188 => pure (some ((← s.regs.get? .x31)+169,8),none)
  | 54 | 166 => pure (none,some ((← s.regs.get? .x2)+112,8))
  | 66 | 176 => pure (some ((← s.regs.get? .x2)+120,8),none)
  | 72 => pure (some ((← s.regs.get? .x10)+16,8),none)
  | 112 => pure (none,some ((← s.regs.get? .x10)+16,8))
  | 140 => pure (some ((← s.regs.get? .x31)+177,8),none)
  | 158 => pure (none,some ((← s.regs.get? .x31)+177,8))
  | 180 => pure (none,some ((← s.regs.get? .x10)+488,8))
  | 200 => pure (some ((← s.regs.get? .x31)+145,8),none)
  | _ => pure (none,none)

def handler (g : Guest) (pc : Address) :=
  let i := (pc-g.base).toNat
  let j := (pc-(g.base-48)).toNat
  if i < 28 then executePrologue else if i < 216 then executeBody else if i < 246 then executeRestore
  else if (pc-(g.base-672)).toNat < 42 then Quic.RecordAt.RISCV64.executeSite
  else if (pc-(g.base-2544)).toNat < 20 then Quic.Space.RISCV64.executeSite
  else if j < 6 then Quic.RingTidy.RISCV64.executePrefix
  else if j < 34 then Quic.RingTidy.RISCV64.executeScan else Quic.RingTidy.RISCV64.executeSuffix

def advance (g : Guest) (s : RAMMachine) : Option RAMMachine := do
  let pc ← s.regs.get? .PC
  match (retireFetched (handler g pc)).run s with
  | .ok true t => some t
  | _ => none

def stop (g : Guest) (s : RAMMachine) := s.regs.get? .PC = some g.resume
abbrev Until (g : Guest) := Quic.SetLossTimer.RFC9002.Prefix (advance g) (stop g)
def project (xs : List Quic.RingTidy.RISCV64.TraceEvent) : List TraceEvent :=
  xs.map (fun e => (e.1,e.2.2))

inductive Chain (g : Guest) : RAMMachine → List TraceEvent → RAMMachine → Prop where
  | done (m) : Chain g m [] m
  | next {s t u off events rw}
      (pc : At g s off) (lo : 28 ≤ off) (hi : off < 216)
      (access : accessAt s off = some rw)
      (step : (retireFetched executeBody).run s = .ok true t)
      (tail : Chain g t events u) : Chain g s ((spot g off,rw)::events) u
  | append {s t u x y} : Chain g s x t → Chain g t y u → Chain g s (x ++ y) u
  | record (c : Quic.RecordAt.RISCV64.Context)
      (entry : c.p.pc = g.base-672) (link : c.p.target = spot g 66)
      (valid : Quic.RecordAt.Registered.Position (Quic.RecordAt.RISCV64.inputWords ⟨c,c.p.entry⟩))
      (run : (Quic.RecordAt.RISCV64.retireSteps 15).run c.p.entry =
        .ok true (Quic.RecordAt.RISCV64.call15 c.p))
      (path : Until g c.p.entry (Quic.RecordAt.RISCV64.call15 c.p)) :
      Chain g c.p.entry (Quic.RecordAt.RISCV64.events ⟨c,c.p.entry⟩) (Quic.RecordAt.RISCV64.call15 c.p)
  | space (c : Quic.Space.RISCV64.Context) {t : RAMMachine}
      (entry : c.p.pc = g.base-2544) (link : c.p.target = spot g 176)
      (valid : Quic.Space.Registered.validIndex c.p.index)
      (run : (Quic.Space.RISCV64.retireSteps 7).run c.p.entry = .ok true t)
      (path : Until g c.p.entry t) : Chain g c.p.entry (Quic.Space.RISCV64.events ⟨c,c.p.entry⟩) t
  | tidy (c : Quic.RingTidy.RISCV64.Call) {u t : RAMMachine}
      (entry : c.base = g.base-48) (link : c.target = spot g 214)
      (valid : Quic.RingTidy.RISCV64.FullEntry c)
      (pre : Quic.RingTidy.RISCV64.Fetched c.base Quic.RingTidy.RISCV64.executePrefix
        (Quic.RingTidy.RISCV64.prefixEvents c) c.entry c.prefix)
      (scan : Quic.RingTidy.RISCV64.Fetched c.base Quic.RingTidy.RISCV64.executeScan c.scanEvents c.prefix u)
      (post : Quic.RingTidy.RISCV64.Fetched c.base Quic.RingTidy.RISCV64.executeSuffix
        (Quic.RingTidy.RISCV64.suffixEvents c) u t)
      (path : Until g c.entry t) : Chain g c.entry
        (project (Quic.RingTidy.RISCV64.prefixEvents c ++ c.scanEvents ++ Quic.RingTidy.RISCV64.suffixEvents c)) t

def bare (k : Public) (i : Nat) : TraceEvent := (relativeAddress k.b.base i,none,none)
def rd (k : Public) (i : Nat) (p : Address) : TraceEvent := (relativeAddress k.b.base i,some (p,8),none)
def wr (k : Public) (i : Nat) (p : Address) : TraceEvent := (relativeAddress k.b.base i,none,some (p,8))


end Quic.DropSpaceRecords.RISCV64
