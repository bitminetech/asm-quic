import Proofs.QuicRingTidyRVFull
import Proofs.QuicOnAckRISCV64TidyMemory
import Expected.QuicOnAckRISCV64TidyEnv

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {origin : RAMMachine}
open Quic.DetectLoss.Registered (Ring)
variable {r : Ring} {n : Nat} {slots : List (Nat × Address)} {t : RAMMachine}

open Quic.RingTidy.RISCV64 (FullScratch ScanScratch)
variable {q : Request} {k : SpaceID} {w : Bytes} {z : Evidence}

theorem executeTidy (e : Loaded l a) (env : TidyEnv a)
    (prior : Sweep (origin := origin) l a q k m w z s 652)
    (h : TidyStart a r n w (localSlots a q k m z) (callStep l.actualEntry (callOffset .tidy) (a.b.child Call.tidy.kind) s)) :
    let es := tidyTrace a.b r n w .linuxRV
    ∃ t, tidyReturn a (resume a.b .tidy) es (callStep l.actualEntry (callOffset .tidy) (a.b.child Call.tidy.kind) s) t ∧
      es.length ≤ 13*n + 15 ∧
      Sweep (origin := t) l a q k m (trimmedState a.b r n w) z t 656 := by
  intro es
  let c := callStep l.actualEntry (callOffset .tidy) (a.b.child Call.tidy.kind) s
  have act := prior.active
  have grant := h.executionEntry e env

  obtain ⟨steps,u,t,run,_,pc,_,keep,data,pre,scan,post⟩ :=
    RingTidy.RISCV64.full_with_trace (tidyCall a c) grant
  obtain ⟨fr,bank⟩ := h.stored e keep data
  have dest := pc.trans (congrArg some h.pointers.2.2)
  have ret : t.regs.get? .PC = some (address l.actualEntry 656) := by
    rw [address,← e.located.entry];exact dest
  have fixed {i : Nat} {value : Address} (word : HasWord s i value)
      (safe : ¬ FullScratch (xreg i)) (saved : xreg i ≠ .x1) : HasWord t i value := by
    have old : HasWord c i value := word.callKeep saved
    have same := keep (xreg i) safe
    unfold HasWord at *
    split at old <;> split <;> first | assumption | contradiction | (rw [same];exact old)
  refine ⟨t,⟨⟨steps,run⟩,dest,fun v hit => tidyFirst e env v hit,(h.trace e).symm,⟨u,pre,scan,post⟩⟩,
    tidyCost _ _ _ _,⟨⟨⟨ret,fr⟩,?_,?_,?_,?_,?_,?_,?_⟩,bank,?_,?_⟩⟩
  · exact fixed act.sp (by unfold FullScratch ScanScratch;decide) (by decide)
  · exact fixed act.arena (by unfold FullScratch ScanScratch;decide) (by decide)
  · exact fixed act.ranges (by unfold FullScratch ScanScratch;decide) (by decide)
  · exact fixed act.space (by unfold FullScratch ScanScratch;decide) (by decide)
  · exact fixed act.count (by unfold FullScratch ScanScratch;decide) (by decide)
  · exact fixed act.delay (by unfold FullScratch ScanScratch;decide) (by decide)
  · exact fixed act.connection (by unfold FullScratch ScanScratch;decide) (by decide)
  · exact fixed prior.batch (by unfold FullScratch ScanScratch;decide) (by decide)
  · exact fixed prior.selected (by unfold FullScratch ScanScratch;decide) (by decide)

end Quic.OnAck.RISCV64
