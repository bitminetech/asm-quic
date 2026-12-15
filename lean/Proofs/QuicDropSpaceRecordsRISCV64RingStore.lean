import Proofs.QuicDropSpaceRecordsRISCV64Config
import Proofs.QuicDropSpaceRecordsRISCV64RingPrefix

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

open Quic.RingTidy.RISCV64 (Call ScanFrame ScanScratch prefixNext prefixStage suffixStore suffixStatus
  SuffixFetchGrant SuffixStoreGrant SuffixReturnGrant)

theorem Safe.putHeader (f : Safe g m) (h : Grants g) (pc v : Address) {j : Nat}
    (room : j+8 ≤ 2520) (al : j%8 = 0) :
    Safe g (suffixStore m pc (g.phys (connection g.key+w j)) v) := by
  have bound : g.a.q.connection + j + 8 ≤ g.extent := by
    have q : g.a.q.connection + 2520 ≤ g.extent := h.valid.room
    omega
  have q : g.a.q.connection = 1480 + 2520*g.layout.connectionIndex := h.valid.layout.connectionOffset
  have aligned : (g.a.q.connection + j)%8 = 0 := by omega
  have eq : connection g.key + w j = outAt g (g.a.q.connection+j) := Registered.add _ _ _
  rw [eq]
  exact ((f.set .nextPC (pc+2) (by decide) (by decide)).writeStateOK h bound aligned v).set
    .PC (pc+2) (by decide) (by decide)

theorem Last.suffixReady (f : Last g m) (h : Platform g) :
    let c := tidyCall g m
    ∀ s : RAMMachine, ScanFrame c.prefix s →
    s.regs.get? .PC = some c.exit →
    s.regs.get? .x13 = some c.finalHead →
    s.regs.get? .x14 = some c.finalCount →
    SuffixStoreGrant c.mapping s c.exit c.metadata 8 c.headPhysical c.finalHead (rx 13) 0xe514 0xe918 ∧
    SuffixStoreGrant c.mapping (c.headStored s) (c.exit + 2) c.metadata 16
      c.countPhysical c.finalCount (rx 14) 0xe918 0x4501 ∧
    SuffixFetchGrant c.mapping (c.countStored s) (c.exit + 2 + 2) 0x4501 0x8082 ∧
    SuffixReturnGrant c.mapping (c.statusSet s) (c.exit + 2 + 2 + 2) c.target := by
  intro c s sf ip head count
  have ptr : s.regs.get? .x10 = some c.metadata := by
    rw [sf.1 _ (by unfold ScanScratch;decide)]
    simp (disch := decide) only [Call.prefix,Quic.RingTidy.RISCV64.PrefixState,prefixNext,prefixStage,read_put_other]
    exact f.arg
  have link : s.regs.get? .x1 = some c.target := by
    rw [sf.1 _ (by unfold ScanScratch;decide)]
    simp (disch := decide) only [Call.prefix,Quic.RingTidy.RISCV64.PrefixState,prefixNext,prefixStage,read_put_other]
    exact f.link
  have fs := (f.scan sf).toSafe
  have a : Safe g (c.headStored s) := fs.putHeader h.toGrants _ _ (j := 2208) (by decide) (by decide)
  have b : Safe g (c.countStored s) := a.putHeader h.toGrants _ _ (j := 2216) (by decide) (by decide)
  have u : Safe g (c.statusSet s) :=
    ((b.set .nextPC (c.exit+2+2+2) (by decide) (by decide)).set .x10 0 (by decide)
      (by decide)).set .PC _ (by decide) (by decide)
  have v : Frame g (prefixStage (c.statusSet s) (c.exit+2+2+2)) := u.toFrame.set _ _ (by decide)
  have start : c.exit = g.base-48+34 := rfl
  have e36 : c.exit+2 = g.base-48+36 := by simp [start,BitVec.add_assoc]
  have e38 : c.exit+2+2 = g.base-48+38 := by simp [start,BitVec.add_assoc]
  have e40 : c.exit+2+2+2 = g.base-48+40 := by simp [start,BitVec.add_assoc]
  have loc : c.metadata = connection g.key+2200 := rfl
  have hd : c.metadata+8 = connection g.key+w 2208 := by simp [loc,BitVec.add_assoc]
  have ct : c.metadata+16 = connection g.key+w 2216 := by simp [loc,BitVec.add_assoc]
  obtain ⟨wh,ah⟩ := h.header (j := 2208) (by decide) (by decide)
  obtain ⟨wc,ac⟩ := h.header (j := 2216) (by decide) (by decide)
  have q : Frame g (prefixStage s c.exit) := fs.toFrame.set _ _ (by decide)
  have r : Frame g (prefixStage (c.headStored s) (c.exit+2)) := a.toFrame.set _ _ (by decide)
  refine ⟨⟨⟨ip,h.ring _ _ f.toFrame fs.toFrame ⟨15,by decide⟩,h.evenAt 48 (by decide) 34 (by decide),h.zca _ fs.toFrame⟩,
    x13 ((read_put_other _ _ _ _ (by decide)).trans head),x10 ((read_put_other _ _ _ _ (by decide)).trans ptr),
    by rw [hd];exact ah,by rw [hd];exact h.word _ q _ wh⟩,
    ⟨⟨read_put _ _ _,by rw [e36];exact h.ring _ _ f.toFrame a.toFrame ⟨16,by decide⟩,
    by rw [e36];exact h.evenAt 48 (by decide) 36 (by decide),h.zca _ a.toFrame⟩,
    x14 ?_,x10 ?_,by rw [ct];exact ac,by rw [ct];exact h.word _ r _ wc⟩,
    ⟨read_put _ _ _,by rw [e38];exact h.ring _ _ f.toFrame b.toFrame ⟨17,by decide⟩,
    by rw [e38];exact h.evenAt 48 (by decide) 38 (by decide),h.zca _ b.toFrame⟩,
    ⟨⟨read_put _ _ _,by rw [e40];exact h.ring _ _ f.toFrame u.toFrame ⟨18,by decide⟩,
    by rw [e40];exact h.evenAt 48 (by decide) 40 (by decide),h.zca _ u.toFrame⟩,
    ?_,h.even 107 (by decide),h.zca _ v,h.landing _ v⟩⟩
  all_goals simp (disch := decide) only [Call.statusSet,suffixStatus,prefixNext,Call.countStored,Call.headStored,
     suffixStore,prefixStage,read_put_other,wordRegs,count,ptr,link]

theorem Last.fullEntry (f : Last g m) (h : Platform g) :
    Quic.RingTidy.RISCV64.FullEntry (tidyCall g m) := by
  obtain ⟨a,b,c⟩ := f.loads h
  obtain ⟨cap,head,n⟩ := f.dimensions h.toGrants
  exact ⟨f.recordsPtr,by rw [cap,head];exact h.valid.layout.headLt f.occupied,
    by rw [n,cap];exact h.valid.layout.ringOccupied,a,b,c,f.scanReady h,f.suffixReady h⟩

end Quic.DropSpaceRecords.RISCV64
