import Expected.QuicStreamTellRISCV64StreamImage
import Proofs.QuicStreamTellRISCV64StreamPair
import Proofs.QuicStreamTellRISCV64Step
import Proofs.QuicStreamTellStreamSpan
import Proofs.QuicStreamTellRISCV64ConnReady
import Proofs.QuicStreamTellRISCV64RoomAdmit

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (offset_in inside_offset offset_nat)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (subvalid submem)
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered

set_option maxRecDepth 50000
set_option maxHeartbeats 12000000

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {out : Address}
    {q : Request} {i : Fin 5} {inner : Load .linuxRV}

open Quic.StreamHandle.RISCV64 (stage site beforeEffect finishStage beforeFinishEffect snapshot)
open Quic.TPRead.Registered (readsImage)

structure AtStream (a : Invocation) (i : Fin 5) (s : RAMMachine) (out : Address) : Prop where
  frame : PlatformFrame a s
  pc : s.regs.get? .PC = some (a.b.child .streamHandle)
  base : s.regs.get? .x10 = some a.b.arena
  slot : s.regs.get? .x11 = some a.b.stream
  output : s.regs.get? .x12 = some out
  sp : s.regs.get? .x2 = some (childSP .linuxRV a.b)
  link : s.regs.get? .x1 = some (continuation (a.calls (streamSite .linuxRV i)))
  dst : inside a.b.list out 8
  aligned : out.toNat % 8 = 0

theorem AtStream.writable (k : AtStream a i s out) : canWrite a.b out 8 :=
  ⟨by decide,k.aligned,.inr (.inl k.dst)⟩

theorem PlatformFrame.update (f : PlatformFrame a s) (r : Register) (v : RegisterType r)
    (ok : platformReg r) : PlatformFrame a (put s r v) := by
  refine ⟨?_,f.ram,f.retains⟩
  intro q hq
  rw [read_put_other _ _ _ _ (show q ≠ r by intro h;subst q;exact hq ok)]
  exact f.regs q hq

theorem PlatformFrame.patch (f : PlatformFrame a s) (e : Loaded l a) (v w : Address)
    (wr : canWrite a.b v 8) : PlatformFrame a (patchWord s (a.physical v) w) := by
  have eq := patch_frame e s v 8 w wr
  refine ⟨fun r hr => (f.regs r hr).trans (eq.regs r (fun h => hr (.inl (.inl h)))),
    fun n h => (f.ram n h).trans (eq.ram n h),fun n h => eq.retains n (f.retains n h)⟩

theorem handleAccess (g : Geometry .linuxRV a.b) (d : Nat) (fit : d+8 ≤ 32) (al : d%8 = 0) :
    canWrite a.b (handleStack a.b + BitVec.ofNat 64 d) 8 ∧
    canRead a.b (handleStack a.b + BitVec.ofNat 64 d) 8 := by
  have hit := (g.handleWord fit).1
  have aligned : (handleFrame .linuxRV a.b + BitVec.ofNat 64 d).toNat % 8 = 0 := by
    have ad : (handleFrame .linuxRV a.b + BitVec.ofNat 64 d).toNat =
        (handleFrame .linuxRV a.b).toNat + d :=
      offset_nat (subvalid g.scratch g.handleScratch) (d := d) (w := 8) fit (by decide)
    have base : (childSP .linuxRV a.b).toNat % 16 = 0 := g.nested_aligned
    rw [ad,g.handleNat]
    omega
  exact ⟨⟨by decide,aligned,.inr (.inr (.inr hit))⟩,
    ⟨by decide,aligned,.inr (.inr (.inr (StreamFree.Registered.subinside
      (Geometry.scratchStack _ _) hit)))⟩⟩

theorem AtStream.stageFrame (k : AtStream a i s out) (e : Loaded l a) (n : Nat) :
    PlatformFrame a (StreamHandle.RISCV64.stage (streamCall a i out s) n) := by
  have link := (handleAccess e.geometry 24 (by decide) (by decide)).1
  have slot : canWrite a.b (handleStack a.b) 8 := by
    simpa using (handleAccess e.geometry 0 (by decide) (by decide)).1
  have stride := (handleAccess e.geometry 8 (by decide) (by decide)).1
  induction n with
  | zero => exact k.frame
  | succ n ih =>
    let c := streamCall a i out s
    have atPC : PlatformFrame a (beforeEffect c n) :=
      ih.update .nextPC _ (by simp [platformReg,volatileReg,ScratchRegister])
    rw [StreamHandle.RISCV64.stage]
    apply PlatformFrame.update _ _ _ (by simp [platformReg,volatileReg,ScratchRegister])
    change PlatformFrame a (StreamHandle.RISCV64.effect c n (beforeEffect c n))
    cases n
    · exact atPC.update .x2 _ (by simp [platformReg,volatileReg,ScratchRegister])
    rename_i n
    cases n
    · exact atPC.patch e _ _ link
    rename_i n
    cases n
    · exact atPC.update .x5 _ (by simp [platformReg,volatileReg,ScratchRegister])
    rename_i n
    cases n
    · exact atPC.patch e _ _ slot
    rename_i n
    cases n
    · exact atPC.update .x5 _ (by simp [platformReg,volatileReg,ScratchRegister])
    rename_i n
    cases n
    · exact atPC.patch e _ _ stride
    rename_i n
    cases n
    · exact atPC.update .x14 _ (by simp [platformReg,volatileReg,ScratchRegister])
    rename_i n
    cases n
    · exact atPC.update .x11 _ (by simp [platformReg,volatileReg,ScratchRegister])
    rename_i n
    cases n
    · exact atPC.update .x12 _ (by simp [platformReg,volatileReg,ScratchRegister])
    rename_i n
    cases n
    · exact atPC.update .x13 _ (by simp [platformReg,volatileReg,ScratchRegister])
    rename_i n
    exact (atPC.update .nextPC _ (by simp [platformReg,volatileReg,ScratchRegister])).update
      .x1 _ (by simp [platformReg,volatileReg,ScratchRegister])

end Quic.StreamTell.RISCV64
