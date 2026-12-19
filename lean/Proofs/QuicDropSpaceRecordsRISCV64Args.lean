import Proofs.QuicDropSpaceRecordsRISCV64Config
import Proofs.QuicDropSpaceRecordsRISCV64Permissions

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

open Quic.Baseline (Region)

theorem outputArg (h : Grants g) : (Region.mk (slot g 120) 8).Disjoint ⟨slot g 112,8⟩ := by
  intro x a b
  change (slot g 120).toNat ≤ x.toNat ∧ x.toNat < (slot g 120).toNat+8 at a
  change (slot g 112).toNat ≤ x.toNat ∧ x.toNat < (slot g 112).toNat+8 at b
  rw [h.slotNat (by decide)] at a b
  omega

theorem inputGrant (h : Grants g) (f : Frame g m) :
    OrdinaryRead (g.view m) m (slot g 112) 8 (.Load .Data) ∧
    (transform_effective_address (.Virtaddr (slot g 112)) (.Load .Data)).run m =
      .ok (.Virtaddr (slot g 112)) m :=
  h.read _ f _ _ ⟨rfl,.inl (.inl ⟨14,by decide,rfl⟩)⟩

theorem headerGrant (h : Grants g) (f : Frame g m) (j : Address)
    (hj : j = 2208 ∨ j = 2200 ∨ j = 2192) :
    OrdinaryRead (g.view m) m (connection g.key+j) 8 (.Load .Data) ∧
    (transform_effective_address (.Virtaddr (connection g.key+j)) (.Load .Data)).run m =
      .ok (.Virtaddr (connection g.key+j)) m := by
  apply h.read _ f
  refine ⟨rfl,.inl ?_⟩
  rcases hj with rfl|rfl|rfl
  · exact (h.header (j := 2208) (by decide) (by decide)).1
  · exact (h.header (j := 2200) (by decide) (by decide)).1
  · exact (h.header (j := 2192) (by decide) (by decide)).1

theorem outputText {n : Nat} {b : Address} (e : Text g b n) (h : Grants g)
    (i j : Nat) (hi : i < 8) (hj : j < n) : slot g 120 + w i ≠ b + w j :=
  Registered.separate ((h.fs (j := 120) (by decide)).valid h.vs) e.valid e.separate
    (x := slot g 120) (n := 8) (y := b) (m := n) ⟨Nat.le_refl _,Nat.le_refl _⟩
    ⟨Nat.le_refl _,Nat.le_refl _⟩ i hi j hj

theorem Grants.evenChild (h : Grants g) (off : Nat) (al : off%2 = 0) :
    Sail.BitVec.access (g.base-w off) 0 = 0#1 := by
  simpa only [show w 0 = 0#64 from rfl,BitVec.add_zero] using h.evenAt off al 0 (by decide)

structure RecordArgs (g : Guest) (i : Nat) (d : Bytes) (m : RAMMachine) : Prop extends Loop g i d m where
  inside : i < g.a.r.count
  ringEq : ring d g.a.q = g.a.r
  entry : m.regs.get? .PC = some (g.base-672)
  input : m.regs.get? .x10 = some (connection g.key)
  indexPtr : m.regs.get? .x11 = some (slot g 112)
  output : m.regs.get? .x12 = some (slot g 120)
  link : m.regs.get? .x1 = some (spot g 66)
  index : g.word m (slot g 112) = w i

theorem RecordArgs.words (f : RecordArgs g i d m) (h : Grants g) :
    g.word m (connection g.key+2208) = w g.a.r.head ∧
    g.word m (connection g.key+2200) = w g.a.r.capacity ∧
    g.word m (connection g.key+2192) = w g.a.r.records := by
  have a := congrArg Ring.head f.ringEq
  have b := congrArg Ring.capacity f.ringEq
  dsimp only [ring] at a b
  exact ⟨(f.header h (j := 2208) (by decide)).trans (congrArg w a),
    (f.header h (j := 2200) (by decide)).trans (congrArg w b),f.records h f.ringEq⟩

def recordState (g : Guest) (m : RAMMachine) (i : Nat) : Quic.RecordAt.RISCV64.CallState :=
  ⟨m,g.base-672,connection g.key,slot g 112,slot g 120,w g.a.r.records,w g.a.r.head,
    w g.a.r.capacity,w i,savePhys g 15,spot g 66⟩

def RecordArgs.context (f : RecordArgs g i d m) (h : Platform g) : Quic.RecordAt.RISCV64.Context :=
  let grant := inputGrant h.toGrants f.toFrame
  let head := headerGrant h.toGrants f.toFrame
  let words := f.words h.toGrants
  let text := h.recordText
  ⟨recordState g m i,g.view m,protect g,leafScope g,h.leafRAM _ f.toFrame,h.leafWord _ f.toFrame,
   fun j hj no => no j hj rfl,f.entry,f.input,f.indexPtr,f.output,f.link,g.fp,f.sp,h.aligned,
   h.even 33 (by decide),(f.regs _ (by decide)).trans h.misa,(f.regs _ (by decide)).trans h.supervisor,
   (f.regs _ (by decide)).trans h.machine,(f.regs _ (by decide)).trans h.privilege,
   ⟨_,(f.regs _ (by decide)).trans h.statusReg,h.mp⟩,h.mode _ f.toFrame,
   h.align (i := 14) (by decide),h.valid.connAligned,h.align (i := 15) (by decide),
   h.inputFit.valid h.valid.ext,(h.fs (j := 112) (by decide)).valid h.vs,
   (h.fs (j := 120) (by decide)).valid h.vs,text.valid,h.baseRead,h.stackRead,text.executable,
   h.outputBase,h.differentSlots,outputText text h.toGrants,
   fun j hj => h.evenAt 672 (by decide) j
     ((show ∀ u ∈ Quic.RecordAt.RISCV64.offsets, u%2 = 0 by decide +kernel) j hj),
   fun j hj =>
    ⟨.inl ⟨rfl,.inl ⟨j,hj,.inl ⟨rfl,.inr rfl⟩⟩⟩,
     .inl ⟨rfl,.inl ⟨j,hj,.inl ⟨rfl,.inl rfl⟩⟩⟩,
     .inl ⟨rfl,.inl ⟨j,hj,.inr ⟨rfl,rfl⟩⟩⟩⟩,
   h.record _ f.toFrame,fun j hj => .inr ⟨rfl,rfl,.inr ⟨j,hj,rfl⟩⟩,
   fun j hj => (head j hj).1,fun j hj => (head j hj).2,
   .inr ⟨rfl,rfl,.inl rfl⟩,grant.1,grant.2,f.index.symm,words.1.symm,words.2.2.symm,
   (h.valid.lookup f.inside).1,words.2.1.symm,h.word _ f.toFrame _ (.inl ⟨15,by decide,rfl⟩)⟩


end Quic.DropSpaceRecords.RISCV64
