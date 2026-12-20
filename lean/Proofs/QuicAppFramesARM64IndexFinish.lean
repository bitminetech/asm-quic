import Proofs.QuicAppFramesARM64IndexRun
import Proofs.QuicAppFramesARM64IndexSetup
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

variable {x : Slot} {m : Bytes} {n : Nat} {t : Arm64.State}

theorem BeforeLookup.back (pre : BeforeLookup a m n x s) (e : Loaded l a) :
    let u := invoke a.b Call.lookup s
    AtLookup a m x u → IndexResult x a u t → Active a t 800 n ∧
      Installed os.profile a.b m (bytes t.mem) ((168,BitVec.ofNat 64 (a.b.streamOffset x.index)) :: dataSlots a) := by
  intro u h done
  have act := pre.active
  have g := e.geometry
  have addr : indexOutput os.profile a.b = cell os.profile a.b 168 := by
    cases os <;> rfl
  have wr := show writes os.profile a.b (indexOutput os.profile a.b) 8 from .inr (.inr (.inr (.inr (indexOut g))))
  obtain ⟨frame,mem⟩ := store_at e h.frame (t := t) (w := BitVec.ofNat 64 (a.b.streamOffset x.index))
    wr done.memory
  have pc : t.pc = a.b.entry + 800 := done.pc
  rw [addr] at mem
  have bank := h.bank.tail.push (i := 168) (w := BitVec.ofNat 64 (a.b.streamOffset x.index)) g
      (by cases os <;> decide) (by decide) (by simp [dataSlots,saved]) mem
  have top : t.sp = a.b.fp os.profile := by
    rw [done.sp,h.sp,childSP,show os.profile.stack = 0 by cases os <;> rfl]
    simp
  have vec := congrArg Arm64.State.vregs done.ambient
  change t.vregs = u.vregs at vec
  refine ⟨⟨frame,pc,top,
    (done.kept 27 (by decide) (by decide) (by decide) (by decide)).trans act.arena,
    (done.kept 23 (by decide) (by decide) (by decide) (by decide)).trans act.packet,
    (done.kept 19 (by decide) (by decide) (by decide) (by decide)).trans act.connection,
    (done.kept 21 (by decide) (by decide) (by decide) (by decide)).trans act.cursor,
    (done.kept 22 (by decide) (by decide) (by decide) (by decide)).trans act.limit,
    (done.kept 25 (by decide) (by decide) (by decide) (by decide)).trans act.start,
    (done.kept 28 (by decide) (by decide) (by decide) (by decide)).trans act.report,
    (done.kept 26 (by decide) (by decide) (by decide) (by decide)).trans act.space,
    done.live,vec.trans act.vectors,
    (done.kept 18 (by decide) (by decide) (by decide) (by decide)).trans act.platform⟩,bank⟩

end Quic.AppFrames.ARM64
