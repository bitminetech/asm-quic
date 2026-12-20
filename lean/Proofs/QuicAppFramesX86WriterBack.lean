import Proofs.QuicAppFramesX86WriterLaunch
namespace Quic.AppFrames.X86_64
open X86
open Quic.Baseline Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {q : Quic.AppFrames.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Stream} {next : Address} {layout : WriterMap os.profile} {t : Cpu}

theorem BeforeWriter.back (e : Loaded l a) (pre : BeforeWriter a m q job next s)
    (hx : StreamSlot job ∈ a.b.slots) (room : q.wire.length ≤ a.b.q.room) :
    let u := invoke a.b .stream s
    AtWriter a m q job ((64,next)::dataSlots a) u →
    WriterReturn a layout q job u t →
    Active a t 1013 q.wire.length ∧
    Installed os.profile a.b (bytes t.mem) (bytes t.mem) ((64,next)::dataSlots a) ∧
    wordAt (bytes t.mem) (cell os.profile a.b 48) =
      BitVec.ofNat 64 (runStream a.b.q q job).wire.length := by
  intro u h post
  have act := pre.active
  have g := e.geometry
  have f := post.framed h.frame g hx room
  have bank : Installed os.profile a.b (bytes t.mem) (bytes t.mem) ((64,next)::dataSlots a) := by
    refine ⟨fun _ _ => rfl,?_,fun d w mem => h.bank.aligned _ _ (List.mem_append_right _ mem)⟩
    intro d w mem
    apply h.bank.afterWriter g room hx post.effect (List.mem_append_right _ mem)
    have ds : d ∈ ((64,next)::dataSlots a).map Prod.fst := List.mem_map.mpr ⟨(d,w),mem,rfl⟩
    simp [dataSlots,saved] at ds
    rw [show writerStart os.profile = 8 by cases os <;> rfl]
    omega
  have report : wordAt (bytes t.mem) (cell os.profile a.b 48) =
      BitVec.ofNat 64 (runStream a.b.q q job).wire.length := by
    have eq : (wordAt (bytes t.mem) (localPtr os.profile a.b (writerOffset os.profile + 40))).toNat =
        (runStream a.b.q q job).wire.length := post.effect.delivered.report
    rw [← eq,BitVec.ofNat_toNat]
    cases os <;> rfl
  have pc : t.rip = resume a.b .stream :=
    post.abi.1.trans ((resume_eq e .stream).symm)
  refine ⟨?_,bank,report⟩
  obtain ⟨_,sp,live,regs,ambient⟩ := post.abi
  have top : t.regs.rsp = a.b.fp os.profile := by
    change t.regs.rsp = u.regs.rsp + 8 at sp
    rw [sp,h.sp,childSP,show os.profile.stack = 8 by cases os <;> rfl]
    bv_omega
  have df := congrArg Prod.fst ambient
  exact ⟨f,pc,top,
    (regs .r15 (by simp [Quic.HeapFree.X86_64.preserved])).trans act.arena,
    (regs .r14 (by simp [Quic.HeapFree.X86_64.preserved])).trans act.packet,

    (regs .rbx (by simp [Quic.HeapFree.X86_64.preserved])).trans act.connection,
    (regs .r12 (by simp [Quic.HeapFree.X86_64.preserved])).trans act.cursor,
    (regs .r13 (by simp [Quic.HeapFree.X86_64.preserved])).trans act.limit,
    live,df.trans act.direction,ambient.trans act.ambient⟩

end Quic.AppFrames.X86_64
