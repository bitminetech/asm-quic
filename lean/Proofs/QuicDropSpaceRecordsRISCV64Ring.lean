import Proofs.QuicRingTidyRVFull
import Proofs.QuicDropSpaceRecordsScan
import Proofs.QuicDropSpaceRecordsRISCV64Config
import Proofs.QuicDropSpaceRecordsRISCV64Zero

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

open Quic.CloseTimer.RISCV64 (wordRegs)
variable {g : Guest} {m t : RAMMachine}

open Registered (w wn offset conn position)
variable {d : Bytes} {i : Nat}

open Quic.RingTidy.RISCV64 (Call PrefixLoadGrant prefixStage prefixNext ScanFrame ScanScratch scanPC)

def tidyCall (g : Guest) (m : RAMMachine) : Call :=
  ⟨g.view m,m,g.base-48,connection g.key+2200,outAt g g.a.r.records,
   g.phys (connection g.key+2208),g.phys (connection g.key+2216),spot g 214⟩

def doneData (g : Guest) := complete g.a.data g.a.q g.a.r

structure Last (g : Guest) (m : RAMMachine) : Prop extends Config g (doneData g) m where
  occupied : 0 < g.a.r.count
  entry : m.regs.get? .PC = some (g.base-48)
  arg : m.regs.get? .x10 = some (connection g.key+2200)
  recordsPtr : m.regs.get? .x11 = some (outAt g g.a.r.records)
  link : m.regs.get? .x1 = some (spot g 214)

theorem Last.dimensions (f : Last g m) (h : Grants g) :
    (tidyCall g m).capacity.toNat = g.a.r.capacity ∧
    (tidyCall g m).head.toNat = g.a.r.head ∧ (tidyCall g m).count.toNat = g.a.r.count := by
  have eq : ring (doneData g) g.a.q = g.a.r := (completeRing h.valid.layout g.a.data).trans h.valid.ring
  have a := congrArg Ring.head eq
  have b := congrArg Ring.capacity eq
  dsimp only [ring] at a b
  have cap := (f.header h (j := 2200) (by decide)).trans (congrArg w b)
  have head := (f.header h (j := 2208) (by decide)).trans (congrArg w a)
  rw [show w 2200 = 2200 by rfl] at cap
  rw [show w 2208 = 2208 by rfl] at head
  have n := f.count h eq
  change (g.word m (connection g.key+2200+0)).toNat = _ ∧
    (g.word m (connection g.key+2200+8)).toNat = _ ∧ (g.word m (connection g.key+2200+16)).toNat = _
  rw [show connection g.key+2200+0 = connection g.key+2200 by simp,
    show connection g.key+2200+8 = connection g.key+2208 by simp [BitVec.add_assoc],
    show connection g.key+2200+16 = connection g.key+2216 by simp [BitVec.add_assoc],
    cap,head,n,wn h.valid.small.1,wn h.valid.small.2.1,wn h.valid.small.2.2]
  exact ⟨rfl,rfl,rfl⟩

theorem Current.prefixNextAt (f : Current g d m) (pc : Address) (r : Register) (v : RegisterType r)
    (ok : changed r) (apart : r ≠ .x2) : Current g d (prefixNext m pc r v) :=
  ((f.set .nextPC (pc+2) (by decide) (by decide)).set r v ok apart).set .PC _ (by decide) (by decide)

theorem Last.prefix (f : Last g m) : Current g (doneData g) (tidyCall g m).prefix :=
  ((f.prefixNextAt _ .x12 _ (by decide) (by decide)).prefixNextAt _ .x13 _ (by decide)
    (by decide)).prefixNextAt _ .x14 _ (by decide) (by decide)

theorem Last.scan (f : Last g m) (scan : ScanFrame (tidyCall g m).prefix t) :
    Current g (doneData g) t := by
  apply f.prefix.transfer scan.2
  intro r k
  refine scan.1 r ?_
  rintro (rfl|rfl|rfl|rfl|rfl)
  all_goals rcases k with no|inside
  all_goals first | exact no (by decide) | revert inside;decide

theorem prefixRead (h : Platform g) (f : Frame g t) {pc off : Address} {j : Nat} {lo hi : BitVec 16}
    (eq : t.mem = m.mem) (ip : t.regs.get? .PC = some pc)
    (arg : t.regs.get? .x10 = some (connection g.key+2200))
    (whereAt : connection g.key+2200+off = connection g.key+w j)
    (room : j+8 ≤ 2520) (al : j%8 = 0)
    (fetch : InitialFetchGranules (g.view m) t pc lo hi)
    (even : Sail.BitVec.access pc 0 = 0#1) :
    PrefixLoadGrant (g.view m) t pc (connection g.key+2200) off lo hi := by
  have fs : Frame g (prefixStage t pc) := f.set _ _ (by decide)
  obtain ⟨ok,aligned⟩ := h.header room al
  rw [← whereAt] at ok aligned
  obtain ⟨ram,unmasked⟩ := h.read _ fs _ _ ⟨rfl,.inl ok⟩
  have view : g.view (prefixStage t pc) = g.view m := by
    change g.view t = g.view m
    unfold Guest.view Guest.read
    rw [eq]
  rw [view] at ram
  exact ⟨ip,fetch,even,h.zca _ f,x10 ((read_put_other _ _ _ _ (by decide)).trans arg),
    unmasked,⟨_,(fs.regs _ (by decide)).trans h.statusReg,h.mp⟩,
    (fs.regs _ (by decide)).trans h.privilege,h.mode _ fs,ram,aligned⟩

end Quic.DropSpaceRecords.RISCV64
