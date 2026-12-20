import Proofs.QuicAppFramesARM64WriterLaunch
namespace Quic.AppFrames.ARM64
open Quic.Baseline Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {q : Quic.AppFrames.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Stream} {next : Address} {layout : WriterMap os.profile} {t : Arm64.State}

theorem BeforeWriter.back (e : Loaded l a) (pre : BeforeWriter a m q job next s)
    (hx : StreamSlot job ∈ a.b.slots) (room : q.wire.length ≤ a.b.q.room) :
    let u := invoke a.b .stream s
    AtWriter a m q job (dataSlots a) u →
    WriterReturn a layout q job u t →
    Active a t 880 q.wire.length ∧
    Installed os.profile a.b (bytes t.mem) (bytes t.mem) (dataSlots a) ∧
    wordAt (bytes t.mem) (cell os.profile a.b 40) =
      BitVec.ofNat 64 (runStream a.b.q q job).wire.length ∧
    reg t 24 = next := by
  intro u h post
  have act := pre.active
  have g := e.geometry
  have f := post.framed h.frame g hx room
  have bank : Installed os.profile a.b (bytes t.mem) (bytes t.mem) (dataSlots a) := by
    refine ⟨fun _ _ => rfl,?_,fun d w mem => h.bank.aligned _ _ (List.mem_append_right _ mem)⟩
    intro d w mem
    apply h.bank.afterWriter g room hx post.effect (List.mem_append_right _ mem)
    have ds : d ∈ (dataSlots a).map Prod.fst := List.mem_map.mpr ⟨(d,w),mem,rfl⟩
    simp [dataSlots,saved] at ds
    rw [show writerStart os.profile = 0 by cases os <;> rfl]
    omega
  have report : wordAt (bytes t.mem) (cell os.profile a.b 40) =
      BitVec.ofNat 64 (runStream a.b.q q job).wire.length := by
    have eq : (wordAt (bytes t.mem) (localPtr os.profile a.b (writerOffset os.profile + 40))).toNat =
        (runStream a.b.q q job).wire.length := post.effect.delivered.report
    rw [← eq,BitVec.ofNat_toNat]
    cases os <;> rfl
  have pc : t.pc = resume a.b .stream :=
    post.abi.1.trans ((resume_eq e .stream).symm)
  refine ⟨?_,bank,report,?_⟩
  · obtain ⟨_,sp,live,vec,regs,_⟩ := post.abi
    exact ⟨f,pc,sp.trans act.sp,
      (regs 27 (by decide)).trans act.arena,
      (regs 23 (by decide)).trans act.packet,
      (regs 19 (by decide)).trans act.connection,
      (regs 21 (by decide)).trans act.cursor,
      (regs 22 (by decide)).trans act.limit,
      (regs 25 (by decide)).trans act.start,
      (regs 28 (by decide)).trans act.report,
      (regs 26 (by decide)).trans act.space,
      live,vec.trans act.vectors,(regs 18 (by decide)).trans act.platform⟩
  · exact (post.abi.2.2.2.2.1 24 (by decide)).trans pre.link

end Quic.AppFrames.ARM64
