import Proofs.QuicStreamAdvanceRISCV64Grants
import Expected.QuicStreamAdvanceRISCV64Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveRISCV64Baseline


noncomputable section
namespace Quic.StreamAdvance.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAdvance.Registered

open Quic.RISCV64.WordRAM

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000


variable {a : Invocation} {l d : Load .linuxRV} {s : RAMMachine}


def Scratch (s : RAMMachine) : Prop :=
  ∀ r ∈ [.x12, .x13, .x14, .x15, .x16, .x17], (s.regs.get? r).isSome

def inputs (a : Invocation) (d : Load .linuxRV) (s : RAMMachine) : R.ScalarInputs :=
  ⟨Remove.returnPC d, listAddress a, reg s .x13, reg s .x12, reg s .x14,
    reg s .x15, reg s .x16, reg s .x17⟩

theorem admit (e : Loaded l a) (srv : Services a d) (ctl : Control a s)
    (pc : s.regs.get? .PC = some d.actualEntry)
    (ret : s.regs.get? .x1 = some (Remove.returnPC d))
    (arg : s.regs.get? .x10 = some (listAddress a))
    (req : s.regs.get? .x11 = some (slot (buffers a) 16))
    (avail : Scratch s) (cap : (R.capacity (removeContext a d s)).toNat = 6) :
    R.LoadedEntry d ⟨removeContext a d s, inputs a d s⟩ := by
  have size : Quic.RangesRemove.listSize (R.capacity (removeContext a d s)).toNat = 104 := by
    rw [cap];rfl
  have linear : Quic.RangesRemove.RISCV64.LinearState (removeContext a d s) := by
    constructor <;> rw [size]
    · exact list_valid e.geometry (tableFit a)
    · exact srv.physicalFits
    · exact srv.linear
  refine ⟨⟨removePlatform e srv ctl cap,?_,?_,?_,rfl,?_⟩,?_,rfl,rfl,linear,?_,?_,?_,?_,?_⟩
  · change s.regs.get? .PC = some (d.actualEntry + 0)
    simpa using pc
  · exact ⟨ret,arg,mapReg s .x13 (avail _ (by simp)),
      mapReg s .x12 (avail _ (by simp)),
      mapReg s .x14 (avail _ (by simp)),
      mapReg s .x15 (avail _ (by simp)),
      mapReg s .x16 (avail _ (by simp)),
      mapReg s .x17 (avail _ (by simp))⟩
  · change Sail.BitVec.access (Remove.returnPC d) 0 = _
    rw [(remove_pos e srv).2.2]
    exact address_aligned e 66 (by decide)
  · change s.regs.get? .x11 = some ((buffers a).sp - 32)
    rwa [request_addr]
  · dsimp only
    rw [size]
    exact removeLink e srv ctl
  · change (Region.mk ((buffers a).sp - 32) 16).Valid
    rw [request_addr]
    exact Nat.le_trans (request_fit e).2 e.geometry.stackValid
  · dsimp only
    rw [size]
    change (listBlock (buffers a) (streamKey a)).Disjoint ⟨(buffers a).sp - 32,16⟩
    rw [request_addr]
    exact remove_separate e
  · intro k hk
    refine Or.inr ⟨_,?_,rfl⟩
    change ((buffers a).stackRead .linuxRV).Contains ((buffers a).sp - 32 + BitVec.ofNat 64 k)
    rw [request_addr]
    exact offset_in e.geometry.stackValid (request_fit e) hk
  · intro caller _ k hk
    have bound : k < 6 := by cases caller <;> exact hk
    exact Or.inl (e.codeProtected _ (Or.inl (offset_in e.geometry.codeValid (remove_window_fit e srv) bound)))
  · have sp : s.regs.get? .x2 = some (frame (buffers a)) := ctl.sp
    change ((s.regs.get? .x2).getD 0).toNat % 16 = 0
    rw [sp,Option.getD_some,frameNat e.geometry]
    have ha : (buffers a).sp.toNat % 16 = 0 := e.stackAligned
    have hn : 48 ≤ (buffers a).sp.toNat := e.geometry.stackNonWrapping
    omega

end Quic.StreamAdvance.RISCV64
