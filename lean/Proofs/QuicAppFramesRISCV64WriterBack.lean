import Proofs.QuicAppFramesRISCV64WriterLaunch
noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.AppFrames.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {q : Quic.AppFrames.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Stream} {next : Address} {layout : WriterMap .linuxRV} {t : RAMMachine}

theorem BeforeWriter.back (e : Loaded l a) (pre : BeforeWriter l a m q job next s)
    (hx : StreamSlot job ∈ a.b.slots) (room : q.wire.length ≤ a.b.q.room) :
    let u := callStep l.actualEntry (callOffset .stream) (a.b.child .stream) s
    AtWriter a m q job (dataSlots a) u →
    WriterReturn a layout q job u t →
    Active l a t 726 q.wire.length ∧
    Installed .linuxRV a.b (bytes a t) (bytes a t) (dataSlots a) ∧
    wordAt (bytes a t) (cell .linuxRV a.b 152) =
      BitVec.ofNat 64 (runStream a.b.q q job).wire.length ∧
    HasWord t 22 next := by
  intro u h post
  have act := pre.active
  have g := e.geometry
  have f := post.framed h.frame g hx room
  have bank : Installed .linuxRV a.b (bytes a t) (bytes a t) (dataSlots a) := by
    refine ⟨fun _ _ => rfl,?_,fun d w mem => h.bank.aligned _ _ (List.mem_append_right _ mem)⟩
    intro d w mem
    apply h.bank.afterWriter g room hx post.effect (List.mem_append_right _ mem)
    have ds : d ∈ (dataSlots a).map Prod.fst := List.mem_map.mpr ⟨(d,w),mem,rfl⟩
    simp [dataSlots,saved] at ds
    rw [show writerStart .linuxRV = 112 by rfl]
    omega
  have report : wordAt (bytes a t) (cell .linuxRV a.b 152) =
      BitVec.ofNat 64 (runStream a.b.q q job).wire.length := by
    have eq : (wordAt (bytes a t) (localPtr .linuxRV a.b (writerOffset .linuxRV + 40))).toNat =
        (runStream a.b.q q job).wire.length := post.effect.delivered.report
    rw [← eq,BitVec.ofNat_toNat]
    rfl
  have pc : t.regs.get? .PC = some (resume a.b .stream) :=
    post.abi.1.trans (congrArg some (resume_eq e .stream).symm)
  have restore {j : Nat} {v : Address} (val : HasWord s j v) (nonzero : j ≠ 0)
      (one : xreg j ≠ .x1) (safe : ¬ StreamOut.RISCV64.volatileReg (xreg j)) :
      HasWord t j v := by
    have saved : HasWord u j v := val.callKeep one
    unfold HasWord at saved ⊢
    rw [if_neg nonzero,← post.abi.2.1 (xreg j) safe]
    rw [if_neg nonzero] at saved
    exact saved
  refine ⟨?_,bank,report,?_⟩
  · rw [resume,e.located.entry] at pc
    exact ⟨⟨pc,f⟩,
      restore act.sp (by decide) (by decide) (by simp [xreg,StreamOut.RISCV64.volatileReg,ScratchRegister]),
      restore act.arena (by decide) (by decide) (by simp [xreg,StreamOut.RISCV64.volatileReg,ScratchRegister]),
      restore act.packet (by decide) (by decide) (by simp [xreg,StreamOut.RISCV64.volatileReg,ScratchRegister]),

      restore act.connection (by decide) (by decide) (by simp [xreg,StreamOut.RISCV64.volatileReg,ScratchRegister]),
      restore act.cursor (by decide) (by decide) (by simp [xreg,StreamOut.RISCV64.volatileReg,ScratchRegister]),
      restore act.limit (by decide) (by decide) (by simp [xreg,StreamOut.RISCV64.volatileReg,ScratchRegister]),
      restore act.report (by decide) (by decide) (by simp [xreg,StreamOut.RISCV64.volatileReg,ScratchRegister]),
      restore act.space (by decide) (by decide) (by simp [xreg,StreamOut.RISCV64.volatileReg,ScratchRegister]),
      restore act.start (by decide) (by decide) (by simp [xreg,StreamOut.RISCV64.volatileReg,ScratchRegister])⟩
  · exact restore pre.link (by decide) (by decide) (by simp [xreg,StreamOut.RISCV64.volatileReg,ScratchRegister])

end Quic.AppFrames.RISCV64
